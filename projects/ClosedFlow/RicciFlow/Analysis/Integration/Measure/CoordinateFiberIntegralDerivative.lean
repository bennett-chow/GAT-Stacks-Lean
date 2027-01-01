/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.CoordinateFiberAreaContinuous
import RicciFlow.Geometry.Operator.Gradient.CoordinateFiberDerivative

/-! # Integrated derivative of the actual weighted coordinate fiber sum

The intrinsic gradient norm is continuous, including at its zeros. Continuous
weighted area and the pointwise fiber derivative bound give the integral estimate
with the actual gradient-Gram Jacobian retained.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
  MeasureTheory Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The derivative integral of the actual full-fiber sum is bounded by the
Jacobian-weighted intrinsic gradient integral on the full preimage. All required
integrability is derived from the original smooth compactly supported weight. -/
theorem integral_norm_fderiv_finsum_coordinate_fiber_le
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hwc : HasCompactSupport w)
    (hgram : ∀ q ∈ tsupport w, (∑ i, ∑ j,
      |g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
        (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ))
    {B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hB : MeasurableSet B) :
    let Y := fun q => WithLp.toLp 2 (fun i => y i q)
    let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
    (∫ z in B, ‖fderiv ℝ (fun a => ∑ᶠ q : Y ⁻¹' {a}, w q) z‖ ∂volume) ≤
      Real.sqrt 2 * ∫ q in Y ⁻¹' B,
        Real.sqrt (normGradSqFun g w q) * Real.sqrt (G q).det
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let Y := fun q => WithLp.toLp 2 (fun i => y i q)
  let F := fun q => Real.sqrt (normGradSqFun g w q)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)
  have hY : Continuous Y := L.symm.continuous.comp (continuous_pi fun i => (hy i).continuous)
  have hloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      Y (tsupport w) := fun q =>
    coordinateMap_isLocalDiffeomorphAt_of_gram_error_le_half g y hy q (hgram q q.property)
  have hF : Continuous F := (normGradSqFun_continuous g hw).sqrt
  have hFs : Function.support F ⊆ tsupport w := by
    intro q hq
    have hv : gradFun g w q ≠ 0 := by
      intro hv
      apply hq
      simp only [F, normGradSqFun, hv, map_zero, Real.sqrt_zero]
    exact support_gradFun_subset g w hv
  have hts : tsupport F ⊆ tsupport w := closure_minimal hFs (isClosed_tsupport w)
  have hFc : HasCompactSupport F := hwc.of_isClosed_subset (isClosed_tsupport F) hts
  have hFloc : IsLocalDiffeomorphOn I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ Y (tsupport F) :=
    fun q => hloc ⟨q, hts q.property⟩
  let u := fun z => ∑ᶠ q : Y ⁻¹' {z}, w q
  let v := fun z => ∑ᶠ q : Y ⁻¹' {z}, F q
  have hu : ContDiff ℝ (⊤ : ℕ∞) u :=
    contMDiff_iff_contDiff.mp (hw.finsum_fiber_of_isLocalDiffeomorphOn hwc hY hloc)
  have huc : HasCompactSupport u := hwc.finsum_fiber hY
  have hdu : Integrable (fun z => ‖fderiv ℝ u z‖) volume :=
    (hu.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport (huc.fderiv ℝ).norm
  have hv : Integrable v volume :=
    (hF.finsum_fiber_of_isLocalDiffeomorphOn hFc hY hFloc).integrable_of_hasCompactSupport
      (hFc.finsum_fiber hY)
  have hbound : (∫ z in B, ‖fderiv ℝ u z‖ ∂volume) ≤
      Real.sqrt 2 * ∫ z in B, v z ∂volume := by
    rw [← integral_const_mul]
    exact integral_mono hdu.integrableOn (hv.const_mul _).integrableOn
      (fun z => norm_fderiv_finsum_coordinate_fiber_le g y hy hw hwc hgram z)
  exact hbound.trans_eq (congrArg (fun t => Real.sqrt 2 * t)
    (integral_finsum_coordinate_fiber_eq_of_continuous g y hy F hF hFc hFloc hB))

end DifferentialGeometry.Integral.Measure
