import IndexTheory.Index.SpinorMixedFrameCommonCover4
import IndexTheory.Index.SpinorMixedFrameSmoothness4
import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.HermitianSectionNestedCutoff
import Mathlib.Tactic.Linter

universe uM
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.FiniteMixedFrameFields4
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
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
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

open MixedFrameCommonCover4 MixedFrameSmoothness4

/-- One actual finite auxiliary partition, its nested coefficient cutoffs and
both fixed compact smooth bilinear fields are chosen before every coefficient
and spinor. The original defining Sobolev partitions are not arguments here
and are not changed. Equal centers do not identify the independent coframes. -/
theorem exists_finite_mixed_fields :
    ∃ (J : Type uM) (_ : Fintype J) (χ : SmoothPartitionOfUnity J I M Set.univ)
      (c : J → M) (η : J → M → ℝ)
      (Zp : J → EuStd → C4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors))
      (Zm : J → EuStd → C4 →L[ℝ] (negativeSpinors →L[ℝ] positiveSpinors)),
      (∀ j, tsupport (χ j) ⊆ (chartAt H (c j)).source) ∧
      (∀ j, tsupport (χ j) ⊆ C.baseSet (C.indexAt (c j))) ∧
      (∀ j, tsupport (χ j) ⊆ Q.baseSet (Q.indexAt (c j))) ∧
      (∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (η j)) ∧ (∀ j, HasCompactSupport (η j)) ∧
      (∀ j, tsupport (η j) ⊆ (chartAt H (c j)).source) ∧
      (∀ j, tsupport (η j) ⊆ C.baseSet (C.indexAt (c j))) ∧
      (∀ j, tsupport (η j) ⊆ Q.baseSet (Q.indexAt (c j))) ∧
      (∀ j, ∀ᶠ x in 𝓝ˢ (tsupport (χ j)), η j x = 1) ∧
      (∀ j x, η j x ∈ Icc 0 1) ∧
      (∀ j, ContDiff ℝ ∞ (Zp j)) ∧ (∀ j, HasCompactSupport (Zp j)) ∧
      (∀ j, ContDiff ℝ ∞ (Zm j)) ∧ (∀ j, HasCompactSupport (Zm j)) ∧
      ∀ j (β : SmoothRealOneForm (I := I) (M := M)),
      (∀ s : PositiveSmoothL2 C g,
        chartCoordinatesLinear I (c j) (c j) (χ j)
          (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
          fun y => Zp j y (chartCoordinatesLinear I (c j) (c j) (η j) (Q.fromRealForm β) y)
            (chartCoordinatesLinear I (c j) (c j) (χ j) (toSection I _ s) y)) ∧
      (∀ s : NegativeSmoothL2 C g,
        chartCoordinatesLinear I (c j) (c j) (χ j)
          (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
          fun y => Zm j y (chartCoordinatesLinear I (c j) (c j) (η j) (Q.fromRealForm β) y)
            (chartCoordinatesLinear I (c j) (c j) (χ j) (toSection I _ s) y)) := by
  obtain ⟨J,hJ,χ,c,η,hc,hC,hQ,hη,hηK,hηc,hηC,hηQ,hone,hrange,_hlaws⟩ :=
    exists_finite_common_cutoff_identities g Q q hm hq
  have hex (j : J) := exists_compact_nested_variation_fields g Q q hq hm
    (c j) (c j) (c j) (χ j) (η j) (hc j) (hC j) (hQ j)
    (fun x hx => (hone j).self_of_nhdsSet x hx)
  choose Zp Zm hp hpK hn hnK hlaw using hex
  exact ⟨J,hJ,χ,c,η,Zp,Zm,hc,hC,hQ,hη,hηK,hηc,hηC,hηQ,hone,hrange,hp,hpK,hn,hnK,hlaw⟩

end IndexTheory.Index.Spin4.FiniteMixedFrameFields4
#lint- only unusedArguments simpNF synTaut

