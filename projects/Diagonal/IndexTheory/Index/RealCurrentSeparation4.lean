import IndexTheory.Index.RealCurrentVanishing4
import Mathlib.Tactic.Linter
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256


namespace IndexTheory.Index.Spin4.RealCurrentSeparation4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionLocalL2 HermitianScalarMultiplier
open VariationCompact4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : MeasurableSpace E4 := borel E4
private local instance : BorelSpace E4 := ⟨rfl⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open MetricComplexCotangent MetricRealCovectorTest4
variable {ιQ : Type*} (Q : MetricCoframeCover g ιQ)

open HermitianComplexChartPairing HermitianSectionChartL2 HermitianSectionChartAE
open MixedFrameCutoffVariation4 ChartCoefficients4 DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))

open LocalCurrentIntegrand4
open RealTestCurrentIntegral4 RealCurrentTestTools
open RealCurrentVanishing4
section Finite
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]

/-- The genuine metric frame change, on the unchanged Euclidean real model. -/
def frameChangeIsometry (x : M) (p r : MetricTangentCoframe g x) : E4 ≃ₗᵢ[ℝ] E4 :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  p.symm.trans r

/-- Exact tangent/coframe formula, not an assumed transition isometry. -/
theorem frameChangeIsometry_apply (x : M) (p r : MetricTangentCoframe g x) (w : E4) :
    frameChangeIsometry g x p r w =
      (r.toContinuousLinearEquiv g) ((p.toContinuousLinearEquiv g).symm w) := rfl

/-- Real orthogonality identifies the covector basis with the image of the
Euclidean basis under the actual opposite-direction frame change. -/
theorem basisCovectorComponents_eq_frameChange (b p x : M) (k : Fin 4) :
    basisCovectorComponents (C := C) g q Q b p k x =
      frameChangeIsometry g x (Q.coframe (Q.indexAt p) x) (q (C.indexAt b) x)
        (EuclideanSpace.single k 1) := by
  let A := frameChangeIsometry g x (Q.coframe (Q.indexAt p) x) (q (C.indexAt b) x)
  ext j
  have h := A.inner_map_map (EuclideanSpace.single k 1) (A.symm (EuclideanSpace.single j 1))
  rw [A.apply_symm_apply] at h
  have he : (A.symm (EuclideanSpace.single j 1)) k =
      (A (EuclideanSpace.single k 1)) j := by
    simpa only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      conj_trivial,map_one,one_mul,mul_one] using h.symm
  exact he

private theorem zero_of_real_pairing_basis
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (A : E4 ≃ₗᵢ[ℝ] E4) (L : E4 →ₗ[ℝ] F) (hL : Function.Surjective L)
    (v : F)
    (h : ∀ r : Fin 4, (inner ℂ (L (A (EuclideanSpace.single r 1))) v).re = 0) : v = 0 := by
  have hall : ∀ w : E4, (inner ℂ (L w) v).re = 0 := by
    intro w
    have hw : (∑ r : Fin 4, (A.symm w) r • A (EuclideanSpace.single r 1)) = w := by
      have hs := congrArg A ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (A.symm w))
      simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply,A.apply_symm_apply] using hs
    rw [← hw,map_sum]
    simp only [map_smul,sum_inner,Complex.re_sum]
    apply Finset.sum_eq_zero
    intro r _
    rw [← IsScalarTower.algebraMap_smul ℂ ((A.symm w) r),inner_smul_left]
    change ((starRingEnd ℂ) ((A.symm w) r : ℂ) * inner ℂ (L (A (EuclideanSpace.single r 1))) v).re = 0
    simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,h r,mul_zero]
  obtain ⟨w,hw⟩ := hL v
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).trans (hw ▸ hall w)

/-- Actual positive normalized Clifford separation in an independent Q basis. -/
theorem positive_zero_of_basis_current (b p x : M)
    (u : positiveSpinors) (v : negativeSpinors) (hu : u ≠ 0)
    (h : ∀ r : Fin 4, (inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolPlus
      (basisCovectorComponents (C := C) g q Q b p r x) u) v).re = 0) : v = 0 := by
  apply zero_of_real_pairing_basis
    (frameChangeIsometry g x (Q.coframe (Q.indexAt p) x) (q (C.indexAt b) x))
    (determinantVariationEvaluation u) (determinantVariationEvaluation_bijective hu).surjective v
  intro r
  have hr := h r
  rw [basisCovectorComponents_eq_frameChange] at hr
  exact hr

/-- Actual negative normalized Clifford separation, with the same i/2 convention. -/
theorem negative_zero_of_basis_current (b p x : M)
    (u : negativeSpinors) (v : positiveSpinors) (hu : u ≠ 0)
    (h : ∀ r : Fin 4, (inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolMinus
      (basisCovectorComponents (C := C) g q Q b p r x) u) v).re = 0) : v = 0 := by
  let L : E4 →ₗ[ℝ] positiveSpinors := (Complex.I / 2 : ℂ) • negativeSpinorEvaluation u
  have hz : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  have hL : Function.Surjective L :=
    (LinearEquiv.smulOfNeZero ℂ positiveSpinors (Complex.I / 2 : ℂ) hz).surjective.comp
      (negativeSpinorEvaluation_bijective hu).surjective
  apply zero_of_real_pairing_basis
    (frameChangeIsometry g x (Q.coframe (Q.indexAt p) x) (q (C.indexAt b) x)) L hL v
  intro r
  have hr := h r
  rw [basisCovectorComponents_eq_frameChange] at hr
  exact hr

end Finite

/-- The opposite actual local L2 representative vanishes on the nonzero-input
subset of the same overlap. No continuity or unique continuation is asserted. -/
theorem positive_opposite_zero_on_nonzero_input
    (a b p : M) (u : PositiveL2Space C g) (v : NegativeL2Space C g)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      tsupport (fun x => ‖γ x‖) ⊆ baseOverlap (C := C) g Q a b p →
        (inner ℂ (positiveVariationL2 g q hm hq γ u) v).re = 0) :
    ∀ᵐ z ∂modelHaar (E := E4), z ∈ modelOverlap (C := C) g Q a b p →
      localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z) ≠ 0 →
        localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm z) = 0 := by
  filter_upwards [positive_normalized_current_ae_zero g q hm hq Q a b p u v hann] with z hz hzm hu
  exact positive_zero_of_basis_current g q Q b p ((extChartAt I a).symm z) _ _ hu (hz hzm)

/-- The opposite actual local L2 representative vanishes on the nonzero-input
subset of the same overlap. No continuity or unique continuation is asserted. -/
theorem negative_opposite_zero_on_nonzero_input
    (a b p : M) (u : NegativeL2Space C g) (v : PositiveL2Space C g)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      tsupport (fun x => ‖γ x‖) ⊆ baseOverlap (C := C) g Q a b p →
        (inner ℂ (negativeVariationL2 g q hm hq γ u) v).re = 0) :
    ∀ᵐ z ∂modelHaar (E := E4), z ∈ modelOverlap (C := C) g Q a b p →
      localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z) ≠ 0 →
        localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm z) = 0 := by
  filter_upwards [negative_normalized_current_ae_zero g q hm hq Q a b p u v hann] with z hz hzm hu
  exact negative_zero_of_basis_current g q Q b p ((extChartAt I a).symm z) _ _ hu (hz hzm)

end IndexTheory.Index.Spin4.RealCurrentSeparation4
