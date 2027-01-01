/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftMaximum
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The exterior exponential barrier for the weighted Laplacian

Law, *On steady and expanding Ricci solitons with asymptotic symmetries*,
Lemma 3.6. For a normalized steady soliton the barrier has weighted
Laplacian `-R exp(-f)`. Positivity of the scalar curvature therefore
excludes an interior positive maximum by the weak pointwise maximum test.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

/-- Comparison above a potential level. Only bands starting at the inner boundary
must be compact, so the result applies on an open smooth end. -/
theorem exterior_le_barrier_of_compact_bands {X : Type*} [TopologicalSpace X]
    {f u b : X → ℝ} {S : ℝ}
    (hf : Continuous f) (hu : Continuous u) (hb : Continuous b)
    (hc : ∀ t : ℝ, IsCompact {x | S ≤ f x ∧ f x ≤ t})
    (hlim : Tendsto u (comap f atTop) (𝓝 0))
    (hpos : ∀ x, 0 ≤ b x) (hbd : ∀ x, f x = S → u x ≤ b x)
    (hmax : ∀ x, S < f x → ¬ IsLocalMax (fun y => u y - b y) x) :
    ∀ x, S ≤ f x → u x ≤ b x := by
  intro x hx
  by_contra! h
  let D := u x - b x
  have hD : 0 < D := sub_pos.mpr h
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp (hlim.eventually_lt_const hD))
  let R := max T (f x + 1)
  let K := {y : X | S ≤ f y ∧ f y ≤ R}
  have hK : IsCompact K := hc R
  have hxK : x ∈ K := ⟨hx, (by linarith : f x ≤ f x + 1).trans (le_max_right ..)⟩
  obtain ⟨y, hy, hm⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ (hu.sub hb).continuousOn
  have hle : D ≤ u y - b y := hm hxK
  have hleft : S < f y := lt_of_le_of_ne hy.1 (fun heq =>
    (sub_nonpos.mpr (hbd y heq.symm)).not_gt (hD.trans_le hle))
  have hright : f y < R := lt_of_le_of_ne hy.2 (fun heq => by
    have hfar : u y < D := hT (f y) (heq.symm ▸ le_max_left T (f x + 1)) y rfl
    linarith [hpos y])
  have hN : K ∈ 𝓝 y := by
    filter_upwards [hf.continuousAt.eventually_const_lt hleft,
      hf.continuousAt.eventually_lt_const hright] with z hz₁ hz₂
    exact ⟨hz₁.le, hz₂.le⟩
  exact hmax y hleft (hm.isLocalMax hN)

/-- Comparison on the exterior of a compact sublevel. A strictly superharmonic
positive barrier together with a limit at infinity forces the comparison from
the inner boundary; the maximum test is local, also on orbifold uniformizers. -/
theorem exterior_le_barrier {X : Type*} [TopologicalSpace X] {f u b : X → ℝ} {S : ℝ}
    (hf : Continuous f) (hu : Continuous u) (hb : Continuous b)
    (hc : ∀ t : ℝ, IsCompact {x | f x ≤ t})
    (hlim : Tendsto u (comap f atTop) (𝓝 0))
    (hpos : ∀ x, 0 ≤ b x) (hbd : ∀ x, f x = S → u x ≤ b x)
    (hmax : ∀ x, S < f x → ¬ IsLocalMax (fun y => u y - b y) x) :
    ∀ x, S ≤ f x → u x ≤ b x := by
  apply exterior_le_barrier_of_compact_bands hf hu hb _ hlim hpos hbd hmax
  intro t
  exact (hc t).of_isClosed_subset
    ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)) (fun _ hy => hy.2)

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The smooth exponential supersolution, in the convention of increasing potential. -/
def negativePotentialExp (f : C^∞⟮I₄, M; ℝ⟯) : C^∞⟮I₄, M; ℝ⟯ :=
  ⟨fun x => Real.exp (-f x), Real.contDiff_exp.contMDiff.comp f.contMDiff.neg⟩

/-- The drift terms in the chain rule cancel by Hamilton normalization. -/
theorem SteadySolitonEquations.weightedLaplacian_negativePotentialExp
    (h : SteadySolitonEquations g f) (x : M) :
    weightedLaplacian g (-f) (negativePotentialExp f) x =
      -(metricScalarAt g x * Real.exp (-f x)) := by
  let φ := fun s : ℝ => Real.exp (-s)
  have hd (s : ℝ) : HasDerivAt φ (-φ s) s := by
    simpa [φ] using (hasDerivAt_id s).neg.exp
  have hd₁ : deriv φ = fun s => -φ s := funext fun s => (hd s).deriv
  have hd₂ : deriv (deriv φ) = φ := by
    funext s
    rw [hd₁]
    change deriv (-φ) s = φ s
    exact (hd s).neg.deriv.trans (neg_neg _)
  have H := h.weightedLaplacian_profile (φ := φ) (Real.contDiff_exp.comp contDiff_id.neg) x
  rw [hd₂, hd₁] at H
  change weightedLaplacian g (-f) (negativePotentialExp f) x = _ at H
  rw [H]
  dsimp [φ]
  ring

/-- Exponential comparison on a tail with compact closed bands. -/
theorem exists_exp_neg_bound_on_bands {X : Type*} [TopologicalSpace X] {f u : X → ℝ}
    (hf : Continuous f) (hu : Continuous u) (S : ℝ)
    (hc : ∀ t : ℝ, IsCompact {x : X | S ≤ f x ∧ f x ≤ t})
    (hlim : Tendsto u (comap f atTop) (𝓝 0))
    (hm : ∀ C > 0, ∀ x, S < f x → ¬ IsLocalMax (fun y => u y - C * Real.exp (-f y)) x) :
    ∃ C > 0, ∀ x, S ≤ f x → u x ≤ C * Real.exp (-f x) := by
  obtain ⟨L, hL⟩ := (hc S).bddAbove_image hu.continuousOn
  let C := (max 0 L + 1) * Real.exp S
  have hC : 0 < C := mul_pos (by linarith [le_max_left (0 : ℝ) L]) (Real.exp_pos _)
  have hcmp := exterior_le_barrier_of_compact_bands (S := S) (u := u)
    (b := fun x => C * Real.exp (-f x))
    hf hu (continuous_const.mul hf.neg.rexp)
    hc hlim (fun x => mul_nonneg hC.le (Real.exp_pos _).le)
  refine ⟨C, hC, hcmp ?_ (hm C hC)⟩
  · intro x hx
    have hv : u x ≤ L := hL ⟨x, ⟨hx.ge, hx.le⟩, rfl⟩
    change u x ≤ ((max 0 L + 1) * Real.exp S) * Real.exp (-f x)
    rw [hx, mul_assoc, ← Real.exp_add]
    simpa only [add_neg_cancel, Real.exp_zero, mul_one] using
      hv.trans (show L ≤ max 0 L + 1 by linarith [le_max_right (0 : ℝ) L])

/-- Compact sublevels supply a finite boundary comparison constant for the
exponential supersolution whenever the local maximum test holds. -/
theorem exists_exp_neg_bound {X : Type*} [TopologicalSpace X] {f u : X → ℝ}
    (hf : Continuous f) (hu : Continuous u) (S : ℝ)
    (hc : ∀ t : ℝ, IsCompact {x : X | f x ≤ t}) (hlim : Tendsto u (comap f atTop) (𝓝 0))
    (hm : ∀ C > 0, ∀ x, S < f x → ¬ IsLocalMax (fun y => u y - C * Real.exp (-f y)) x) :
    ∃ C > 0, ∀ x, S ≤ f x → u x ≤ C * Real.exp (-f x) := by
  apply exists_exp_neg_bound_on_bands hf hu S _ hlim hm
  intro t
  exact (hc t).of_isClosed_subset
    ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)) (fun _ hy => hy.2)

/-- The strict exponential supersolution excludes a local maximum on a
uniformizing ball. Neither completeness nor properness of the ball is required. -/
theorem PositiveSolitonChart.not_isLocalMax_sub_exp_neg (h : PositiveSolitonChart g f)
    (u : C^∞⟮I₄, M; ℝ⟯) {C : ℝ} (hC : 0 < C) (x : M)
    (hu : 0 ≤ weightedLaplacian g (-f) u x) :
    ¬ IsLocalMax (fun z => u z - C * Real.exp (-f z)) x := by
  intro hmax
  let E := negativePotentialExp f
  let v := u + (-C) • E
  have hm : IsLocalMax (v : M → ℝ) x := by
    change IsLocalMax (fun z => u z + -C * Real.exp (-f z)) x
    simpa only [neg_mul, sub_eq_add_neg] using hmax
  have hbad := weightedLaplacian_nonpos_of_localMax g (-f) v hm
  dsimp only [v] at hbad
  rw [weightedLaplacian_add, weightedLaplacian_const_smul,
    h.weightedLaplacian_negativePotentialExp] at hbad
  have hp := mul_pos hC (mul_pos (h.scalar_pos x) (Real.exp_pos (-f x)))
  linarith

/-- Law's exterior exponential comparison for a smooth subharmonic scalar on a
normalized steady soliton. The original scalar may change sign on the compact core. -/
theorem PositiveSolitonChart.le_exp_neg_of_drift_subharmonic (h : PositiveSolitonChart g f)
    (u : C^∞⟮I₄, M; ℝ⟯) (S : ℝ) (hc : ∀ t : ℝ, IsCompact {x : M | f x ≤ t})
    (hu : ∀ x, S < f x → 0 ≤ weightedLaplacian g (-f) u x)
    (hlim : Tendsto u (comap (f : M → ℝ) atTop) (𝓝 0)) :
    ∃ C > 0, ∀ x, S ≤ f x → u x ≤ C * Real.exp (-f x) := by
  exact exists_exp_neg_bound f.contMDiff.continuous u.contMDiff.continuous S hc hlim
    (fun _ hC x hx => h.not_isLocalMax_sub_exp_neg u hC x (hu x hx))

end BryantBlueprint
