/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean curvature flow starting at an embedded two-sphere

The geometry supplies the smooth graphical embeddings on compact witnesses,
the classification of shrinkers, and transport through singular times.
The statements below isolate the choices of slices, the counting of crossings,
the model calculations, and the comparison of finite measures.
-/

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace RicciFlow.MeanCurvature


-- BEGIN READER sphere_window
theorem sphere_window (T r e : ℝ) (hr : 0 < r) (he : 0 < e) (he' : e ≤ 1)
    (margin : 2 * r ^ 2 < T) (good : Set ℝ)
    (dense : ∀ a b, 0 < a → a < b → b < T → ∃ t ∈ good, a < t ∧ t < b) :
    ∃ t ∈ good, 0 < t ∧ t < T ∧ -1 - e < (t - T) / r ^ 2 ∧ (t - T) / r ^ 2 < -1 := by
  have p : 0 < r ^ 2 := by positivity
  have a : 0 < T - r ^ 2 * (1 + e) := by nlinarith
  have b : T - r ^ 2 * (1 + e) < T - r ^ 2 := by nlinarith
  have c : T - r ^ 2 < T := by linarith
  obtain ⟨t, ht, l, u⟩ := dense _ _ a b c
  refine ⟨t, ht, a.trans l, u.trans c, (lt_div_iff₀ p).mpr ?_, (div_lt_iff₀ p).mpr ?_⟩
  · linarith
  · linarith
-- END READER sphere_window

-- BEGIN READER sphere_slice
theorem sphere_slice (T : ℝ) (hT : 0 < T) (r : ℕ → ℝ)
    (positive : ∀ n, 0 < r n) (small : Tendsto r atTop (𝓝 0)) (good : Set ℝ)
    (dense : ∀ a b, 0 < a → a < b → b < T → ∃ t ∈ good, a < t ∧ t < b) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ good ∧ 0 < t n ∧ t n < T) ∧
      Tendsto (fun n => (t n - T) / (r n) ^ 2) atTop (𝓝 (-1)) := by
  have shrink : Tendsto (fun n => 2 * (r n) ^ 2) atTop (𝓝 0) := by
    simpa using (small.pow 2).const_mul (2 : ℝ)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ep : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
  have cap : ∀ n, e n ≤ 1 := by
    intro n
    exact div_le_self (by norm_num) (by simp)
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have select : ∀ n, ∃ t ∈ good, 0 < t ∧ t < T ∧
      (2 * (r n) ^ 2 < T → -1 - e n < (t - T) / (r n) ^ 2 ∧ (t - T) / (r n) ^ 2 < -1) := by
    intro n
    by_cases h : 2 * (r n) ^ 2 < T
    · obtain ⟨t, g, l, u, w⟩ := sphere_window T _ _ (positive n) (ep n) (cap n) h good dense
      exact ⟨t, g, l, u, fun _ => w⟩
    · obtain ⟨t, g, l, u⟩ := dense (T / 3) (T / 2) (by linarith) (by linarith) (by linarith)
      exact ⟨t, g, by linarith, by linarith, fun p => (h p).elim⟩
  choose t g l u w using select
  have low : Tendsto (fun n => -1 - e n) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub lim
  refine ⟨t, fun n => ⟨g n, l n, u n⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    low tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [shrink.eventually (gt_mem_nhds hT)] with n h using (w n h).1.le
  · filter_upwards [shrink.eventually (gt_mem_nhds hT)] with n h using (w n h).2.le
-- END READER sphere_slice

-- BEGIN READER sphere_crossings
theorem sphere_crossings {A B X Y : Type*} (a : A → X) (b : B → X) (f : X → Y)
    (inj : Function.Injective f)
    [Fintype {p : A × B // a p.1 = b p.2}]
    [Fintype {p : A × B // f (a p.1) = f (b p.2)}] :
    Fintype.card {p : A × B // a p.1 = b p.2} =
    Fintype.card {p : A × B // f (a p.1) = f (b p.2)} := by
  apply Fintype.card_congr
  exact
    { toFun := fun p => ⟨p.val, congrArg f p.property⟩
      invFun := fun p => ⟨p.val, inj p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
-- END READER sphere_crossings

-- BEGIN READER sphere_flips
theorem sphere_flips (side : ℕ → Bool) (n : ℕ)
    (step : ∀ j < n, side (j + 1) = !(side j)) (closed : side n = side 0) :
    Even n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, rfl⟩
  | one =>
    have h := step 0 (by decide)
    rw [closed] at h
    cases e : side 0 <;> simp [e] at h
  | more n ih _ =>
    have h : side n = side 0 := by
      rw [step (n + 1) (by omega), step n (by omega), Bool.not_not] at closed
      exact closed
    exact (ih (fun j hj => step j (by omega)) h).add (by decide : Even 2)
-- END READER sphere_flips

-- BEGIN READER sphere_transfer
theorem sphere_transfer {A B X Y : Type*} (a : A → X) (b : B → X) (f : X → Y)
    (inj : Function.Injective f)
    [Fintype {p : A × B // a p.1 = b p.2}]
    [Fintype {p : A × B // f (a p.1) = f (b p.2)}]
    (side : ℕ → Bool)
    (step : ∀ j < Fintype.card {p : A × B // f (a p.1) = f (b p.2)},
      side (j + 1) = !(side j))
    (closed : side (Fintype.card {p : A × B // f (a p.1) = f (b p.2)}) = side 0) :
    Even (Fintype.card {p : A × B // a p.1 = b p.2}) := by
  rw [sphere_crossings a b f inj]
  exact sphere_flips side _ step closed
-- END READER sphere_transfer


-- BEGIN READER sphere_torus
theorem sphere_torus {A B : Type*} (u : A) (v : B) :
    ∃! p : A × B, (p.1, v) = (u, p.2) := by
  refine ⟨(u, v), rfl, ?_⟩
  intro p hp
  simp only [Prod.mk.injEq] at hp
  exact Prod.ext hp.1 hp.2.symm
-- END READER sphere_torus

-- BEGIN READER sphere_zoom
theorem sphere_zoom {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : E) (r : ℝ) (hr : 0 < r) : r⁻¹ • ((p + r • q) - p) = q := by
  rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
-- END READER sphere_zoom

-- BEGIN READER sphere_rate
theorem sphere_rate (k R : ℝ) (hR : 0 < R) :
    (k / R = R / 2) ↔ R ^ 2 = 2 * k := by
  rw [div_eq_iff (by positivity : R ≠ 0)]
  constructor <;> intro h <;> linarith
-- END READER sphere_rate

-- BEGIN READER sphere_axis
theorem sphere_axis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p u : E) (hu : ‖u‖ = 1) (R k : ℝ) (hR : 0 < R)
    (pos : k / R = ⟪p + R • u, u⟫ / 2)
    (neg : k / R = ⟪p + R • (-u), -u⟫ / 2) :
    ⟪p, u⟫ = 0 ∧ R ^ 2 = 2 * k := by
  simp only [inner_add_left, real_inner_smul_left, inner_neg_left, inner_neg_right,
    real_inner_self_eq_norm_sq, hu] at pos neg
  constructor
  · linarith
  · exact (sphere_rate k R hR).mp (by linarith)
-- END READER sphere_axis

-- BEGIN READER sphere_dilations
theorem sphere_dilations (a T r s : ℝ) (hr : 0 < r) :
    a * Real.sqrt (T - (T + r ^ 2 * s)) / r = a * Real.sqrt (-s) := by
  rw [show T - (T + r ^ 2 * s) = r ^ 2 * (-s) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr.le]
  field_simp
-- END READER sphere_dilations

-- BEGIN READER sphere_parity_forbidden
theorem sphere_parity_forbidden (n : ℕ) (one : n = 1) (side : ℕ → Bool)
    (step : ∀ j < n, side (j + 1) = !(side j)) (closed : side n = side 0) : False := by
  have h := sphere_flips side n step closed
  rw [one] at h
  exact (by decide : ¬Even (1 : ℕ)) h
-- END READER sphere_parity_forbidden

-- BEGIN READER sphere_area_order
theorem sphere_area_order {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] (incl : ν ≤ μ) :
    (ν univ).toReal ≤ (μ univ).toReal := by
  exact ENNReal.toReal_mono (measure_ne_top μ _) (incl univ)
-- END READER sphere_area_order

-- BEGIN READER sphere_loss_order
theorem sphere_loss_order {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (incl : ν ≤ μ) (H : X → ℝ) (energy : Integrable (fun x => H x ^ 2) μ) :
    (∫ x, H x ^ 2 ∂ν) ≤ ∫ x, H x ^ 2 ∂μ := by
  exact integral_mono_measure incl (Eventually.of_forall fun x => sq_nonneg (H x)) energy
-- END READER sphere_loss_order

-- BEGIN READER sphere_equal_mass
theorem sphere_equal_mass (m n a : ℝ) {I : Type*} [MeasurableSpace I] (dt : Measure I)
    (e f : I → ℝ) (he : Integrable e dt) (hf : Integrable f dt)
    (full : m + (∫ t, e t ∂dt) = a)
    (part : n + (∫ t, f t ∂dt) = a)
    (mass : n ≤ m) (loss : f ≤ᵐ[dt] e) : n = m := by
  have h := integral_mono_ae hf he loss
  linarith
-- END READER sphere_equal_mass

-- BEGIN READER sphere_equal_measure
theorem sphere_equal_measure {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    (μ ν : Measure X) [IsFiniteMeasure μ] (incl : ν ≤ μ)
    (dt : Measure I) (e f : I → ℝ) (he : Integrable e dt) (hf : Integrable f dt)
    (a : ℝ) (full : (μ univ).toReal + (∫ t, e t ∂dt) = a)
    (part : (ν univ).toReal + (∫ t, f t ∂dt) = a)
    (loss : f ≤ᵐ[dt] e) : ν = μ := by
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (incl univ) (measure_lt_top μ _)⟩
  have eq := sphere_equal_mass _ _ _ dt e f he hf full part (sphere_area_order μ ν incl) loss
  exact Measure.eq_of_le_of_measure_univ_eq incl
    ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top μ _)).mp eq)
-- END READER sphere_equal_measure

-- BEGIN READER sphere_track
theorem sphere_track {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ ν : I → Measure X) (good : Set I) (A B : Set X) (sub : B ⊆ A)
    (dense : ∀ x ∈ A, ∀ U, IsOpen U → x ∈ U → ∃ t ∈ good, 0 < μ t U)
    (support : ∀ t ∈ good, ν t Bᶜ = 0)
    (closed : IsClosed B) (same : ∀ t ∈ good, ν t = μ t) : B = A := by
  refine Set.Subset.antisymm sub ?_
  intro x hx
  by_contra out
  obtain ⟨t, ht, pos⟩ := dense x hx _ closed.isOpen_compl out
  rw [← same t ht, support t ht] at pos
  exact (lt_irrefl _) pos
-- END READER sphere_track

end RicciFlow.MeanCurvature
