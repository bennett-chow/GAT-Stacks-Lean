import IndexTheory.Index.FullExteriorH1StokesClosure4
import IndexTheory.Index.FullExteriorFrame4
import IndexTheory.Index.ActualPhysicalNativeL24
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualPhysicalNativeChart4
open FullExteriorFrame4 ActualTwoFormNativeEvaluation4
open ActualPhysicalNativeCoefficient4 ActualPhysicalNativeL24 HermitianSectionChartL2
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Whole-function conversion of actual cutoff physical C6 coefficients into
native real exterior values. Both common-patch support conditions are explicit. -/
theorem actual_physical_native_chart
    (a b : M) (ρ : C^∞⟮I,M;ℝ⟯) {χ : EuStd → ℝ}
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hχb : ∀ y ∈ tsupport χ,
      (extChartAt I a).symm (toEuclidean.symm y) ∈ C.baseSet (C.indexAt b))
    (α : SmoothRealOneForm (I := I) (M := M)) (U V : R4) :
    (fun y => physicalNativeCoefficient g (q (C.indexAt b)) a χ U V y
      (chartCoordinatesLinear I a b ρ (fullExterior C g q hm hq α) y)) =
    (fun y => χ y * ρ ((extChartAt I a).symm (toEuclidean.symm y)) *
      realExterior α ((extChartAt I a).symm (toEuclidean.symm y))
        ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ
            ((extChartAt I a).symm (toEuclidean.symm y)) U,
          (trivializationAt R4 (TangentSpace I) a).symmL ℝ
            ((extChartAt I a).symm (toEuclidean.symm y)) V]) := by
  funext y
  by_cases hy : y ∈ tsupport χ
  · let x := (extChartAt I a).symm (toEuclidean.symm y)
    have hxb : x ∈ (trivializationAt C6 (complexCore C).Fiber b).baseSet := hχb y hy
    change (χ y • nativeTwoEvaluation g (q (C.indexAt b)) a U V x)
      (pushed I a (cutoffCoordinates I b ρ (fullExterior C g q hm hq α)) y) = _
    rw [pushed_apply_of_mem I a _ (hχa hy)]
    change χ y * nativeTwoEvaluation g (q (C.indexAt b)) a U V x
      (ρ x • (trivializationAt C6 (complexCore C).Fiber b).linearMapAt ℂ x
        (fullExterior C g q hm hq α x)) = _
    rw [map_smul]
    rw [(trivializationAt C6 (complexCore C).Fiber b).coe_linearMapAt_of_mem (R := ℂ) hxb]
    change χ y * (ρ x • nativeTwoEvaluation g (q (C.indexAt b)) a U V x
      (((complexCore C).localTriv (C.indexAt b)
        ⟨x,fiberEquiv C g q x (imaginaryExterior α x)⟩).2)) = _
    rw [localTriv_fiberEquiv C g q hm _ x (hχb y hy),nativeTwoEvaluation_coordinates]
    simp only [imaginaryExterior_apply,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,smul_eq_mul]
    exact (mul_assoc _ _ _).symm
  · have hz := image_eq_zero_of_notMem_tsupport hy
    simp only [physicalNativeCoefficient,hz,zero_smul,_root_.zero_apply,zero_mul]

end IndexTheory.Index.ActualPhysicalNativeChart4
#print axioms IndexTheory.Index.ActualPhysicalNativeChart4.actual_physical_native_chart
#lint- only unusedArguments simpNF synTaut
