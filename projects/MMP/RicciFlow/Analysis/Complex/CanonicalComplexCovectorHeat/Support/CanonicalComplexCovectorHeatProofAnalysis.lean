/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofMaps
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Uncompiled whole-proof SOURCE. Exact initial/right derivatives, full Euler limits,
Bochner Laplace transforms and genuine nonstationarity under the same normalized map. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Derivatives on arbitrary original time sets are transported in both directions. -/
theorem isometry_hasDerivWithinAt_iff (T : X ≃ₗᵢ[ℝ] Y)
    (f : ℝ → X) (f' : X) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun r => T (f r)) (T f') s t ↔ HasDerivWithinAt f f' s t := by
  constructor
  · intro h
    have hh := T.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivWithinAt t h
    simpa only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply] using hh
  · intro h
    exact T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h

/-- Point derivatives, likewise without any completeness or extension premise. -/
theorem isometry_hasDerivAt_iff (T : X ≃ₗᵢ[ℝ] Y)
    (f : ℝ → X) (f' : X) (t : ℝ) :
    HasDerivAt (fun r => T (f r)) (T f') t ↔ HasDerivAt f f' t := by
  simpa only [hasDerivWithinAt_univ] using isometry_hasDerivWithinAt_iff T f f' univ t

/-- Equality only at nonnegative times suffices for the original right-zero generator. -/
theorem right_derivative_transport (T : X ≃ₗᵢ[ℝ] Y)
    (f : ℝ → X) (g : ℝ → Y) (h : X)
    (heq : ∀ t, 0 ≤ t → g t = T (f t)) :
    HasDerivWithinAt g (-(T h)) (Ici 0) 0 ↔
      HasDerivWithinAt f (-h) (Ici 0) 0 := by
  rw [← map_neg, ← isometry_hasDerivWithinAt_iff T f (-h) (Ici 0) 0]
  constructor
  · intro hd
    exact hd.congr (fun t ht => (heq t ht).symm) ((heq 0 le_rfl).symm)
  · intro hd
    exact hd.congr (fun t ht => heq t ht) (heq 0 le_rfl)

/-- The whole sequence limit is transported; no extracted subsequence appears. -/
theorem entire_sequence_transport (T : X ≃ₗᵢ[ℝ] Y) (a : ℕ → X) (b : ℕ → Y)
    (x : X) (heq : ∀ n, b n = T (a n)) (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto b atTop (𝓝 (T x)) := by
  have h := T.continuous.continuousAt.tendsto.comp ha
  exact h.congr (fun n => (heq n).symm)

omit [NormedSpace ℝ X] in
/-- Strong initial continuity gives a genuinely nonzero initial-time interval. -/
theorem near_zero_nonvanishing (f : ℝ → X) (x : X)
    (hcont : Tendsto f (𝓝[Ici 0] 0) (𝓝 x)) (hx : x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → f t ≠ 0 := by
  have he : ∀ᶠ t in 𝓝[Ici 0] 0, f t ≠ 0 := hcont.eventually_ne hx
  obtain ⟨δ, hδ, hh⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro t ht htδ
  apply hh
  exact ⟨by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg ht] using htδ, ht⟩

/-- A nonzero right derivative produces change at EVERY sufficiently small positive time. -/
theorem near_zero_nonstationary (f : ℝ → X) (x h : X)
    (hh : h ≠ 0)
    (hd : HasDerivWithinAt f h (Ici 0) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → f t ≠ 0 ∧ f t ≠ x := by
  have hn : ∀ᶠ t in 𝓝[Ici 0 \ {(0 : ℝ)}] 0, f t ≠ 0 := hd.eventually_ne hh
  have hm : ∀ᶠ t in 𝓝[Ici 0 \ {(0 : ℝ)}] 0, f t ≠ x := hd.eventually_ne hh
  obtain ⟨δ, hδ, he⟩ := Metric.mem_nhdsWithin_iff.mp (hn.and hm)
  refine ⟨δ, hδ, ?_⟩
  intro t ht htδ
  apply he
  refine ⟨?_, le_of_lt ht, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos ht] using htδ
  · simpa only [mem_singleton_iff] using ne_of_gt ht

/-- The actual Bochner integral commutes with the produced continuous physical isometry. -/
theorem isometry_integral (T : X ≃ₗᵢ[ℝ] Y) (f : ℝ → X) (μ : Measure ℝ) :
    (∫ t, T (f t) ∂μ) = T (∫ t, f t ∂μ) :=
  T.toContinuousLinearEquiv.integral_comp_comm f

/-- Literal positive-ray Laplace integrability and equality transport together. -/
theorem laplace_transport
    (T : X ≃ₗᵢ[ℝ] Y) (S : ℝ → X →L[ℝ] X) (Sc : ℝ → Y →L[ℝ] Y)
    (hS : ∀ t x, 0 ≤ t → Sc t (T x) = T (S t x)) (r : ℝ) (x y : X)
    (hi : IntegrableOn (fun t => Real.exp (-r * t) • S t x) (Ici 0) volume)
    (he : (∫ t in Ici 0, Real.exp (-r * t) • S t x) = y) :
    IntegrableOn (fun t => Real.exp (-r * t) • Sc t (T x)) (Ici 0) volume ∧
      (∫ t in Ici 0, Real.exp (-r * t) • Sc t (T x)) = T y := by
  have hae : (fun t => T (Real.exp (-r * t) • S t x)) =ᵐ[volume.restrict (Ici 0)]
      (fun t => Real.exp (-r * t) • Sc t (T x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [map_smul, hS t x ht]
  have hint := T.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi
  refine ⟨hint.congr hae, ?_⟩
  rw [← integral_congr_ae hae, isometry_integral, he]
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
