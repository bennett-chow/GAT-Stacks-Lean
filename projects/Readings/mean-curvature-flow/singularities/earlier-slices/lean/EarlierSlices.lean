/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Earlier slices and upper bounds for nearby flows

The main deductions are spatial multiplicity from backward Gaussian
bounds, propagation of the bound by a first-time argument, and comparison
at moving poles. The geometric support and convergence statements are
hypotheses in these deductions.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace RicciFlow.MeanCurvature


open Real

/-- A number strictly between cylinder density and multiplicity two
also lies above the sphere density. -/
-- BEGIN READER earlier_models
theorem earlier_models :
    1 < 4 / exp 1 ∧ 4 / exp 1 < √(2 * π / exp 1) ∧
      √(2 * π / exp 1) < 2 := by
  have he := exp_pos 1
  have he' : 8 / 3 < exp 1 := by linarith [exp_one_gt_d9]
  refine ⟨(lt_div_iff₀ he).mpr (by linarith [exp_one_lt_three]), ?_, ?_⟩
  · apply (Real.lt_sqrt (by positivity)).mpr
    rw [div_pow]
    apply (div_lt_div_iff₀ (by positivity) he).mpr
    have h : 8 < π * exp 1 := by
      nlinarith [mul_pos (sub_pos.mpr pi_gt_three) (sub_pos.mpr he'), pi_gt_three]
    nlinarith only [mul_lt_mul_of_pos_right h he]
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ he]
    linarith [pi_lt_four]
-- END READER earlier_models

/-- A small Gaussian tail. Substitute a = d²/(4r²) and divide by r²
to obtain an upper bound proportional to r² at fixed d > 0. -/
-- BEGIN READER earlier_tail
theorem earlier_tail {a : ℝ} (ha : 0 < a) :
    exp (-a) * a ^ 2 ≤ 4 := by
  have h : a / 2 ≤ exp (a / 2) := by linarith [add_one_le_exp (a / 2)]
  have hs : (a / 2) ^ 2 ≤ exp a := by
    have hm := pow_le_pow_left₀ (by positivity) h 2
    rw [sq (exp _), ← exp_add, add_halves] at hm
    exact hm
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos a)]
  linarith
-- END READER earlier_tail

/-- The spatial density compares with every fixed earlier reading,
even if the time under examination is a loss of mass. -/
-- BEGIN READER earlier_spatial
theorem earlier_spatial (v : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (k : ℕ) (d : ℝ) (hv : Tendsto v atTop (𝓝 (k : ℝ)))
    (hc : ∀ j, ∀ᶠ n in atTop, v n ≤ f j n)
    (hf : ∀ j, Tendsto (f j) atTop (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 d)) (hd : d < 2) : k ≤ 1 := by
  have h : (k : ℝ) ≤ d := ge_of_tendsto hb (Eventually.of_forall fun j ↦
    le_of_tendsto_of_tendsto hv (hf j) (hc j))
  have hl : k < 2 := by exact_mod_cast h.trans_lt hd
  exact Nat.le_of_lt_succ hl
-- END READER earlier_spatial

/-- With multiplicity at most one on a subset, the weighted measure
cannot exceed the area of the whole surface. -/
-- BEGIN READER earlier_area
theorem earlier_area {Y : Type*} [MeasurableSpace Y] (m : Measure Y)
    (A B : Set Y) (k : Y → ℕ) (hAB : A ⊆ B)
    (hk : ∀ᵐ x ∂(m.restrict A), k x ≤ 1) :
    (m.restrict A).withDensity (fun x ↦ ↑(k x)) ≤ m.restrict B := by
  have hw : (fun x ↦ (k x : ENNReal)) ≤ᵐ[m.restrict A] 1 := by
    filter_upwards [hk] with x hx
    change (k x : ENNReal) ≤ 1
    exact_mod_cast hx
  refine (withDensity_mono hw).trans ?_
  rw [withDensity_one]
  exact Measure.restrict_mono hAB le_rfl
-- END READER earlier_area

/-- A small graph over a region of a plane contributes at most one
plus the prescribed area error. The planar Gaussian has unit integral. -/
-- BEGIN READER earlier_graph
theorem earlier_graph {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f g : Y → ℝ) (e : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hu : (∫ x, g x ∂μ) = 1)
    (h : ∀ᵐ x ∂μ, f x ≤ (1 + e) * g x) :
    (∫ x, f x ∂μ) ≤ 1 + e := by
  have hh := integral_mono_ae hf (hg.const_mul (1 + e)) h
  rwa [integral_const_mul, hu, mul_one] at hh
-- END READER earlier_graph

/-- The error from changing the kernel is controlled by the uniform
error and total mass, even on a different measure at each step. -/
-- BEGIN READER earlier_kernel
theorem earlier_kernel {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] (g f : Y → ℝ) (e M : ℝ) (he : 0 ≤ e)
    (hm : μ.real univ ≤ M) (hg : Integrable g μ) (hf : Integrable f μ)
    (hk : ∀ᵐ x ∂μ, |g x - f x| ≤ e) :
    |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| ≤ M * e := by
  rw [← integral_sub hg hf, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖g x - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Y, e ∂μ := integral_mono_ae (hg.sub hf).norm (integrable_const e)
      (hk.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx)
    _ = μ.real univ * e := by rw [integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm he
-- END READER earlier_kernel

/-- A test at a moving pole is continuous along weak convergence
when the fixed test converges and the uniform errors vanish. -/
-- BEGIN READER earlier_moving
theorem earlier_moving (f g e : ℕ → ℝ) (v M : ℝ)
    (hf : Tendsto f atTop (𝓝 v)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, |g n - f n| ≤ M * e n) : Tendsto g atTop (𝓝 v) := by
  have hM : Tendsto (fun n ↦ M * e n) atTop (𝓝 0) := by simpa using he.const_mul M
  have hl := hf.sub hM
  have hu := hf.add hM
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro n
    change f n - M * e n ≤ g n
    linarith [(abs_le.mp (h n)).1]
  · intro n
    change g n ≤ f n + M * e n
    linarith [(abs_le.mp (h n)).2]
-- END READER earlier_moving

/-- A pole at time T, tested at time T − r², can be compared with
the slice T − h exactly when h is at least r². -/
-- BEGIN READER earlier_clocks
theorem earlier_clocks (T h r : ℝ) :
    T - h ≤ T - r ^ 2 ↔ r ^ 2 ≤ h := by
  constructor <;> intro hle <;> linarith
-- END READER earlier_clocks

/-- Propagate domination by taking the earliest excess. The comparison
is required only on the chosen earlier slices, where the approximating
limit has no point at or above the threshold. -/
-- BEGIN READER earlier_propagate
theorem earlier_propagate {Y : Type*} [TopologicalSpace Y]
    (t d D : Y → ℝ) (u v w : Y → ℕ → ℝ) (c : ℝ)
    (ct : Continuous t) (comp : IsCompact {x | c ≤ D x})
    (gap : ∀ x, d x < c) (past : ∀ x n, u x n < t x)
    (small : ∀ x, Tendsto (v x) atTop (𝓝 (D x)))
    (base : ∀ x, Tendsto (w x) atTop (𝓝 (d x)))
    (compare : ∀ x n, (∀ y, t y = u x n → D y < c) → v x n ≤ w x n) :
    ∀ x, D x ≤ d x := by
  have step (x : Y) (h : ∀ y, t y < t x → D y < c) : D x ≤ d x := by
    apply le_of_tendsto_of_tendsto (small x) (base x)
    exact Eventually.of_forall fun n ↦
      compare x n fun y hy ↦ h y (hy.trans_lt (past x n))
  have strict (x : Y) : D x < c := by
    by_contra! h
    obtain ⟨z, hz, hm⟩ := comp.exists_isMinOn ⟨x, h⟩ ct.continuousOn
    have hp (y : Y) (hy : t y < t z) : D y < c := by
      by_contra! hle
      exact hy.not_ge (hm (show y ∈ {a | c ≤ D a} from hle))
    exact (not_lt.mpr (show c ≤ D z from hz)) ((step z hp).trans_lt (gap z))
  exact fun x ↦ step x fun y _ ↦ strict y
-- END READER earlier_propagate

/-- The normalized pole time and the tested time have the same limit.
Any fixed earlier time is eventually before the tested slice. -/
-- BEGIN READER earlier_pole
theorem earlier_pole (t r : ℕ → ℝ) (T u s q : ℝ)
    (ht : Tendsto t atTop (𝓝 T)) (hr : Tendsto r atTop (𝓝 0)) (hu : u < T) :
    Tendsto (fun i ↦ t i + r i ^ 2 * (s + q ^ 2)) atTop (𝓝 T) ∧
    ∀ᶠ i in atTop, u < t i + r i ^ 2 * s := by
  have h (b : ℝ) : Tendsto (fun i ↦ t i + r i ^ 2 * b) atTop (𝓝 T) := by
    have H := ht.add ((hr.pow 2).mul_const b)
    simp only [zero_pow (show (2 : ℕ) ≠ 0 by decide), zero_mul, add_zero] at H
    exact H
  exact ⟨h _, (h s).eventually (lt_mem_nhds hu)⟩
-- END READER earlier_pole

/-- Moving poles may live in different flows. At each fixed earlier time
the limiting reading need only be dominated by the base flow reading. -/
-- BEGIN READER earlier_envelope
theorem earlier_envelope (near : ℕ → ℝ) (far : ℕ → ℕ → ℝ)
    (bound ref : ℕ → ℝ) (a d : ℝ)
    (hs : Tendsto near atTop (𝓝 a))
    (step : ∀ j, ∀ᶠ i in atTop, near i ≤ far j i)
    (pass : ∀ j, Tendsto (far j) atTop (𝓝 (bound j)))
    (dom : ∀ j, bound j ≤ ref j)
    (lim : Tendsto ref atTop (𝓝 d)) : a ≤ d := by
  exact ge_of_tendsto lim (Eventually.of_forall fun j ↦
    (le_of_tendsto_of_tendsto hs (pass j) (step j)).trans (dom j))
-- END READER earlier_envelope

/-- For t below the squared scale, pick a positive extra lag that
keeps the squared initial width in the range of the uniform estimate. -/
-- BEGIN READER earlier_start
theorem earlier_start (r t q e M c : ℝ) (F : ℝ → ℝ)
    (ht : t < r ^ 2) (hm : 0 ≤ M)
    (monotone : ∀ l : ℝ, 0 < l → q ≤ F l)
    (initial : ∀ l : ℝ, 0 < l → t + l < r ^ 2 → F l ≤ 1 + e + M * (t + l))
    (hgap : 1 + e + M * r ^ 2 < c) : q < c := by
  let l := (r ^ 2 - t) / 2
  have hp : 0 < l := by unfold l; linarith
  have hl : t + l < r ^ 2 := by unfold l; linarith
  have h := (monotone l hp).trans (initial l hp hl)
  linarith [mul_le_mul_of_nonneg_left hl.le hm]
-- END READER earlier_start

/-- The spacetime variable lies in a compact set, such as a closed ball
times a closed time interval. If bad data have a witness, but no sequence
of witnesses limits to good data, then good data are open. -/
-- BEGIN READER earlier_open
theorem earlier_open {S Y : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    [TopologicalSpace Y] [FirstCountableTopology Y] [CompactSpace Y]
    (good : Set S) (marks : Set (S × Y))
    (witness : ∀ s ∉ good, ∃ y, (s, y) ∈ marks)
    (stable : ∀ s ∈ good, ∀ y : Y, ∀ u : ℕ → S × Y,
      (∀ n, u n ∈ marks) → Tendsto u atTop (𝓝 (s, y)) → False) :
    IsOpen good := by
  have closed : IsClosed (Prod.fst '' closure marks) :=
    isClosedMap_fst_of_compactSpace _ isClosed_closure
  have h : good = (Prod.fst '' closure marks)ᶜ := by
    ext s
    constructor
    · rintro hs ⟨⟨a, y⟩, hy, rfl⟩
      obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hy
      exact stable a hs y u hu ht
    · intro hs
      by_contra hn
      obtain ⟨y, hy⟩ := witness s hn
      exact hs ⟨(s, y), subset_closure hy, rfl⟩
  rw [h]
  exact closed.isOpen_compl
-- END READER earlier_open

end RicciFlow.MeanCurvature
