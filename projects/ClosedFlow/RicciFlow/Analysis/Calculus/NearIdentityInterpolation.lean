/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Near-identity interpolation: a uniform pushforward bound

Generic Euclidean input (Tu-4) for the frame-to-frame step of Bamler III, Theorem 2.18 (route
J457, `RegularFrameStepSplit.lean`).

Let `ψ : E → E` have strict derivative `A` at `0`, with `A` invertible. The interpolations
`F_θ(v) = (1 - θ) ψ(v) + θ (x + A v)`, `θ ∈ [0, 1]`, `x ∈ E`, all approximate `A` on a common
small ball `B(0, r)` with the constant of `ψ`, so (Mathlib's `mul_le_addHaar_image_of_lt_det`,
which needs no measurability) `μ{v ∈ B(0, r) : F_θ(v) ∈ B} ≤ C μ(B)` uniformly in `θ`, `x` and
`B`, with `C = (|det A| / 2)⁻¹`.

* `approximatesLinearOn_interpolate`: the interpolation keeps the approximation constant.
* `nearIdentityInterpolation_volume`: the uniform pushforward bound (Tu-4).
* `eVariationOn_Icc_le_of_dist_le_mul`: an `L`-Lipschitz curve on `[0, 1]` has variation `≤ L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped NNReal ENNReal

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Interpolation keeps the approximation.** If `ψ` approximates `A` on `S` with constant `c`,
so does `v ↦ (1 - θ) ψ(v) + θ (x + A v)` for `θ ∈ [0, 1]`: its defect is `(1 - θ)` times that
of `ψ`. -/
theorem approximatesLinearOn_interpolate {ψ : E → E} {A : E →L[ℝ] E} {S : Set E} {c : ℝ≥0}
    (h : ApproximatesLinearOn ψ A S c) (x : E) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ApproximatesLinearOn (fun v => (1 - θ) • ψ v + θ • (x + A v)) A S c := by
  intro a ha b hb
  have key : (1 - θ) • ψ a + θ • (x + A a) - ((1 - θ) • ψ b + θ • (x + A b)) - A (a - b)
      = (1 - θ) • (ψ a - ψ b - A (a - b)) := by
    rw [map_sub]; module
  rw [key, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ.2)]
  calc (1 - θ) * ‖ψ a - ψ b - A (a - b)‖ ≤ 1 * ‖ψ a - ψ b - A (a - b)‖ := by
        gcongr; linarith [hθ.1]
    _ ≤ c * ‖a - b‖ := by rw [one_mul]; exact h a ha b hb

/-- **(Tu-4) proved: near-identity interpolation.** If `ψ` has strict derivative `A` at `0` and
`A` is invertible, there are `r > 0` and `C < ∞` with
`μ{v ∈ B(0, r) : (1 - θ) ψ(v) + θ (x + A v) ∈ B} ≤ C μ(B)` for all `θ ∈ [0, 1]`, `x` and `B`. -/
theorem nearIdentityInterpolation_volume [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {ψ : E → E} {A : E →L[ℝ] E}
    (hψ : HasStrictFDerivAt ψ A 0) (hA : A.IsInvertible) :
    ∃ r > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : E, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ B : Set E,
      μ {v | v ∈ ball (0 : E) r ∧ (1 - θ) • ψ v + θ • (x + A v) ∈ B} ≤ C * μ B := by
  have hdet : A.det ≠ 0 := by
    obtain ⟨L, rfl⟩ := hA
    exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hpos : 0 < |A.det| := abs_pos.2 hdet
  let m : ℝ≥0 := ⟨|A.det| / 2, by positivity⟩
  have hmr : (m : ℝ) = |A.det| / 2 := rfl
  have hm0 : m ≠ 0 := by
    intro h
    have h' : (m : ℝ) = 0 := by rw [h, NNReal.coe_zero]
    rw [hmr] at h'
    linarith
  have hm : (m : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hpos, hmr]
    linarith
  obtain ⟨c, hc, hc0⟩ :=
    ((mul_le_addHaar_image_of_lt_det μ A hm).and self_mem_nhdsWithin).exists
  obtain ⟨S, hS, hψS⟩ := hψ.approximates_deriv_on_nhds (Or.inr hc0)
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hS
  have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hm0' : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm0
  refine ⟨r, hr, (m : ℝ≥0∞)⁻¹, ENNReal.inv_ne_top.2 hm0', fun x θ hθ B => ?_⟩
  set T := {v | v ∈ ball (0 : E) r ∧ (1 - θ) • ψ v + θ • (x + A v) ∈ B} with hT
  have happ : ApproximatesLinearOn (fun v => (1 - θ) • ψ v + θ • (x + A v)) A T c :=
    ApproximatesLinearOn.mono_set (fun v hv => hv.1)
      (approximatesLinearOn_interpolate (ApproximatesLinearOn.mono_set hrS hψS) x hθ)
  have h1 := hc T _ happ
  have h2 : (fun v => (1 - θ) • ψ v + θ • (x + A v)) '' T ⊆ B :=
    image_subset_iff.2 fun v hv => hv.2
  calc μ T = ((m : ℝ≥0∞)⁻¹ * m) * μ T := by rw [ENNReal.inv_mul_cancel hm0' hmt, one_mul]
    _ = (m : ℝ≥0∞)⁻¹ * (m * μ T) := mul_assoc _ _ _
    _ ≤ (m : ℝ≥0∞)⁻¹ * μ B := by gcongr; exact h1.trans (measure_mono h2)

/-- **Lipschitz curves on `[0, 1]`.** If `d(f s₁, f s₂) ≤ L |s₁ - s₂|` on `[0, 1]` and `L ≥ 0`,
then `Var(f, [0, 1]) ≤ L`. -/
theorem eVariationOn_Icc_le_of_dist_le_mul {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → Y}
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, dist (f s₁) (f s₂) ≤ L * |s₁ - s₂|) :
    eVariationOn f (Icc 0 1) ≤ ENNReal.ofReal L := by
  have hlip : LipschitzOnWith (Real.toNNReal L) f (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.coe_toNNReal _ hL, Real.dist_eq]; exact h a ha b hb
  have h1 := hlip.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_id _)
  have h2 : eVariationOn (id : ℝ → ℝ) (Icc 0 1) ≤ ENNReal.ofReal (1 - 0) := by
    have := (monotone_id.monotoneOn (Icc (0 : ℝ) 1)).eVariationOn_eq (a := 0) (b := 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [inter_self] at this
    exact this.le
  calc eVariationOn f (Icc 0 1) = eVariationOn (f ∘ id) (Icc 0 1) := rfl
    _ ≤ (Real.toNNReal L : ℝ≥0∞) * eVariationOn id (Icc 0 1) := h1
    _ ≤ (Real.toNNReal L : ℝ≥0∞) * ENNReal.ofReal (1 - 0) := by gcongr
    _ = ENNReal.ofReal L := by rw [sub_zero, ENNReal.ofReal_one, mul_one]; rfl

end RicciFlow.Analysis
