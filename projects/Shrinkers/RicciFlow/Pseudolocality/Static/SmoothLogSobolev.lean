/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.PolyaSzego
import RicciFlow.Analysis.Euclidean.SharpLogSobolev

/-! # Local logarithmic Sobolev for nonnegative smooth compact tests -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Pseudolocality.Static
open RicciFlow.Analysis.Rearrangement RicciFlow.Analysis.Integration.Measure
open RicciFlow.Geometry.Comparison.Isoperimetry RicciFlow.Geometry.Manifold

/-- Scaling the Euclidean time by the squared isoperimetric factor adds exactly
the logarithm of the relative source isoperimetric constant. -/
theorem logSobolev_coefficient_isoperimetricScale {d : ℕ} (hd : 0 < d)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    (d : ℝ) + (d : ℝ) / 2 * Real.log
      (4 * Real.pi * (τ * isoperimetricFactor d K ^ 2)) =
      (d : ℝ) + (d : ℝ) / 2 * Real.log (4 * Real.pi * τ) +
        Real.log (K / (euclideanConstant d).toReal) := by
  have hβ := isoperimetricFactor_pos hd hK
  have hr : 0 < K / (euclideanConstant d).toReal :=
    div_pos hK (euclideanConstant_toReal_pos hd)
  have ht : 4 * Real.pi * τ ≠ 0 := ne_of_gt (by positivity)
  rw [show 4 * Real.pi * (τ * isoperimetricFactor d K ^ 2) =
      (4 * Real.pi * τ) * (isoperimetricFactor d K ^ 2) by ring,
    Real.log_mul ht (pow_ne_zero 2 hβ.ne'), Real.log_pow,
    isoperimetricFactor, Real.log_rpow hr]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp
  ring

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact local logarithmic Sobolev for nonnegative smooth compactly supported
tests, with arbitrary positive source isoperimetric constant and no positive
mass or ambient completeness hypothesis. -/
theorem local_logSobolev_of_nonneg_contMDiff (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) {U : Set M}
    (hiso : ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
      IsCompact (closure Ω) → closure Ω ⊆ U →
      ENNReal.ofReal K * (riemannianVolumeMeasure (I := I) (M := M) g Ω) ^ n ≤
        boundaryArea g Ω ^ (n + 1))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) (hlo : ∀ x, 0 ≤ f x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    4 * τ * (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ) -
      (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ) +
      (∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ) ≥
      (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 * Real.log (4 * Real.pi * τ) +
        Real.log (K / (euclideanConstant (n + 1)).toReal)) * (∫ x, f x ^ 2 ∂μ) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let β := isoperimetricFactor (n + 1) K
  have hβ : 0 < β := isoperimetricFactor_pos (Nat.succ_pos n) hK
  obtain ⟨A, _, _, _, hcStar, ⟨C, hlip⟩, _, _, hmass, hent, _, _, he⟩ :=
    exists_canonical_polyaSzego g hn hK hiso hf hc hU hlo
  have hE := mul_le_mul_of_nonneg_left he (sq_nonneg β)
  rw [← isoperimetricFactor_inv_sq hK.le, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hβ.ne'), one_mul] at hE
  have h := RicciFlow.Analysis.Euclidean.sharp_logSobolev_of_locallyLipschitz
    (mul_pos hτ (pow_pos hβ 2)) hlip.locallyLipschitz hcStar
  rw [hmass, hent, logSobolev_coefficient_isoperimetricScale (Nat.succ_pos n) hK hτ] at h
  have hEτ := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4 * τ by positivity)
  nlinarith

end RicciFlow.Pseudolocality.Static
