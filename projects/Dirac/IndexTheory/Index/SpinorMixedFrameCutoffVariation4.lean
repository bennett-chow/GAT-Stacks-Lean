import IndexTheory.Index.MixedFrameCotangent
import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.HermitianSectionNestedCutoff
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.MixedFrameCutoffVariation4
open Bundle Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2
open MetricComplexCotangent MixedFrameCotangent
open VariationCompact4 VariationWeitzenbock4 ZeroOrderH1Four ChartCoefficients4
open scoped Manifold ContDiff Topology

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι κ : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (Q : MetricCoframeCover g κ)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (β : SmoothRealOneForm (I := I) (M := M))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At each chart point convert the independent metric cotangent frame to the given
spin coframe. This is a real continuous linear map on the genuine metric C4 model. -/
def chartMixedCovector (c b d : M) (y : EuStd) : C4 →L[ℝ] E4 :=
  mixedCovectorMap (Q.coframe (Q.indexAt d) (chartInverse (I := I) c y))
    (q (C.indexAt b) (chartInverse (I := I) c y))

private theorem symbolPlus_sum (v : E4) (ψ : positiveSpinors) :
    (∑ j : Fin 4, v j • chiralSymbolPlus (EuclideanSpace.single j 1) ψ) =
      chiralSymbolPlus v ψ := by
  have h := congrArg (positiveSpinorEvaluation ψ) ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  simpa [positiveSpinorEvaluation, chiralSymbolPlus, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h
private theorem symbolMinus_sum (v : E4) (ψ : negativeSpinors) :
    (∑ j : Fin 4, v j • chiralSymbolMinus (EuclideanSpace.single j 1) ψ) =
      chiralSymbolMinus v ψ := by
  have h := congrArg (negativeSpinorEvaluation ψ) ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  simpa [negativeSpinorEvaluation, chiralSymbolMinus, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- On the smaller support the outer coefficient cutoff is exactly absent; no
coincidence of the cotangent and spin frames is required. -/
theorem chartMixedCovector_fromRealForm (c b d : M) (χ η : M → ℝ)
    (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
    (hη : ∀ x ∈ tsupport χ, η x = 1) {y : EuStd}
    (hy : y ∈ chartTargetEuclid (I := I) c)
    (hx : chartInverse (I := I) c y ∈ tsupport χ) :
    chartMixedCovector (C := C) g Q q c b d y
      (chartCoordinatesLinear I c d η (Q.fromRealForm β) y) =
        WithLp.toLp 2 (fun j : Fin 4 => β (chartInverse (I := I) c y)
          (((q (C.indexAt b) (chartInverse (I := I) c y)).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single j 1))) := by
  change chartMixedCovector (C := C) g Q q c b d y (pushed I c _ y) = _
  rw [pushed_apply_of_mem I c _ hy]
  change chartMixedCovector (C := C) g Q q c b d y
    (η (chartInverse (I := I) c y) •
      (trivializationAt C4 Q.complexCore.Fiber d).linearMapAt ℂ
        (chartInverse (I := I) c y) (Q.fromRealForm β (chartInverse (I := I) c y))) = _
  rw [hη _ hx, one_smul,
    (trivializationAt C4 Q.complexCore.Fiber d).coe_linearMapAt_of_mem (R := ℂ) (hχQ hx)]
  ext j
  exact mixedCovectorMap_localTriv_fromRealForm Q β (Q.indexAt d)
    (chartInverse (I := I) c y) (q (C.indexAt b) (chartInverse (I := I) c y)) j

/-- Whole-function positive variation identity, including zero outside the actual
base target and outside the smaller cutoff. The half determinant factor is i/2. -/
theorem positive_nested_cutoff_identity (c b d : M) (χ η : M → ℝ)
    (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
    (hη : ∀ x ∈ tsupport χ, η x = 1) (s : PositiveSmoothL2 C g) :
    chartCoordinatesLinear I c b χ
      (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
      fun y => (Complex.I / 2 : ℂ) • chiralSymbolPlus
        (chartMixedCovector (C := C) g Q q c b d y
          (chartCoordinatesLinear I c d η (Q.fromRealForm β) y))
        (chartCoordinatesLinear I c b χ (toSection I _ s) y) := by
  rw [positiveVariationMatrix_chartCoordinates g q hm hq β c b χ hχC s]
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · by_cases hx : chartInverse (I := I) c y ∈ tsupport χ
    · rw [chartMixedCovector_fromRealForm g Q q β c b d χ η hχQ hη hy hx]
      simp only [positiveVariationMatrix, smul_apply, sum_apply]
      congr 1
      exact symbolPlus_sum
        (WithLp.toLp 2 (fun j : Fin 4 => β (chartInverse (I := I) c y)
          (((q (C.indexAt b) (chartInverse (I := I) c y)).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single j 1))))
        (chartCoordinatesLinear I c b χ (toSection I _ s) y)
    · have hz : chartCoordinatesLinear I c b χ (toSection I _ s) y = 0 := by
        change pushed I c _ y = 0
        rw [pushed_apply_of_mem I c _ hy]
        change χ (chartInverse (I := I) c y) • _ = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
      rw [hz, map_zero, map_zero, smul_zero]
  · have hz : chartCoordinatesLinear I c b χ (toSection I _ s) y = 0 :=
      pushed_apply_of_notMem I c _ hy
    rw [hz, map_zero, map_zero, smul_zero]

/-- The negative whole-function identity uses the same independent coefficient
frame, same two cutoffs, same i/2 factor and the opposite genuine chiral symbol. -/
theorem negative_nested_cutoff_identity (c b d : M) (χ η : M → ℝ)
    (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
    (hη : ∀ x ∈ tsupport χ, η x = 1) (s : NegativeSmoothL2 C g) :
    chartCoordinatesLinear I c b χ
      (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
      fun y => (Complex.I / 2 : ℂ) • chiralSymbolMinus
        (chartMixedCovector (C := C) g Q q c b d y
          (chartCoordinatesLinear I c d η (Q.fromRealForm β) y))
        (chartCoordinatesLinear I c b χ (toSection I _ s) y) := by
  rw [negativeVariationMatrix_chartCoordinates g q hm hq β c b χ hχC s]
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · by_cases hx : chartInverse (I := I) c y ∈ tsupport χ
    · rw [chartMixedCovector_fromRealForm g Q q β c b d χ η hχQ hη hy hx]
      simp only [negativeVariationMatrix, smul_apply, sum_apply]
      congr 1
      exact symbolMinus_sum
        (WithLp.toLp 2 (fun j : Fin 4 => β (chartInverse (I := I) c y)
          (((q (C.indexAt b) (chartInverse (I := I) c y)).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single j 1))))
        (chartCoordinatesLinear I c b χ (toSection I _ s) y)
    · have hz : chartCoordinatesLinear I c b χ (toSection I _ s) y = 0 := by
        change pushed I c _ y = 0
        rw [pushed_apply_of_mem I c _ hy]
        change χ (chartInverse (I := I) c y) • _ = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
      rw [hz, map_zero, map_zero, smul_zero]
  · have hz : chartCoordinatesLinear I c b χ (toSection I _ s) y = 0 :=
      pushed_apply_of_notMem I c _ hy
    rw [hz, map_zero, map_zero, smul_zero]

/-- Construct ONE outer coefficient cutoff before every real form and both smooth
spinor families. It is supported in the actual common base/Q/spin domains and equals
one on a neighborhood of the whole smaller support. -/
theorem exists_nested_cutoff_identities (c b d : M) (χ : M → ℝ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d)) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ (chartAt H c).source ∧
      tsupport η ⊆ C.baseSet (C.indexAt b) ∧
      tsupport η ⊆ Q.baseSet (Q.indexAt d) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport χ), η x = 1) ∧ (∀ x, η x ∈ Icc 0 1) ∧
      ∀ β : SmoothRealOneForm (I := I) (M := M),
      (∀ s : PositiveSmoothL2 C g,
        chartCoordinatesLinear I c b χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
          fun y => (Complex.I / 2 : ℂ) • chiralSymbolPlus
            (chartMixedCovector (C := C) g Q q c b d y
              (chartCoordinatesLinear I c d η (Q.fromRealForm β) y))
            (chartCoordinatesLinear I c b χ (toSection I _ s) y)) ∧
      (∀ s : NegativeSmoothL2 C g,
        chartCoordinatesLinear I c b χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
          fun y => (Complex.I / 2 : ℂ) • chiralSymbolMinus
            (chartMixedCovector (C := C) g Q q c b d y
              (chartCoordinatesLinear I c d η (Q.fromRealForm β) y))
            (chartCoordinatesLinear I c b χ (toSection I _ s) y)) := by
  have hΩ : IsOpen ((chartAt H c).source ∩ C.baseSet (C.indexAt b) ∩ Q.baseSet (Q.indexAt d)) :=
    ((chartAt H c).open_source.inter (C.isOpen_baseSet _)).inter (Q.isOpen_baseSet _)
  have hsub : tsupport χ ⊆ (chartAt H c).source ∩ C.baseSet (C.indexAt b) ∩ Q.baseSet (Q.indexAt d) :=
    fun x hx => ⟨⟨hχc hx,hχC hx⟩,hχQ hx⟩
  obtain ⟨η,hη,hηK,hηΩ,he,hr⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I
    (isClosed_tsupport χ).isCompact hΩ hsub
  refine ⟨η,hη,hηK,(fun x hx => (hηΩ hx).1.1),(fun x hx => (hηΩ hx).1.2),
    (fun x hx => (hηΩ hx).2),he,hr,?_⟩
  intro β
  have hηone : ∀ x ∈ tsupport χ, η x = 1 := fun x hx => he.self_of_nhdsSet x hx
  exact ⟨positive_nested_cutoff_identity g Q q hm hq β c b d χ η hχC hχQ hηone,
    negative_nested_cutoff_identity g Q q hm hq β c b d χ η hχC hχQ hηone⟩

end IndexTheory.Index.Spin4.MixedFrameCutoffVariation4
#lint- only unusedArguments simpNF synTaut
