import IndexTheory.Index.SpinorMixedFrameCutoffVariation4
import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.HermitianSectionNestedCutoff
import Mathlib.Tactic.Linter

universe uM
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.MixedFrameCommonCover4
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


open MixedFrameCutoffVariation4
omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- An actual finite auxiliary partition subordinate simultaneously to the base,
metric cotangent and spin-c chart domains. No defining Sobolev partition is changed. -/
theorem exists_common_chart_partition :
    ∃ (J : Type uM) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I M Set.univ) (c : J → M),
      (∀ j, tsupport (ρ j) ⊆ (chartAt H (c j)).source) ∧
      (∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (c j))) ∧
      (∀ j, tsupport (ρ j) ⊆ Q.baseSet (Q.indexAt (c j))) := by
  have hn (x : M) : C.baseSet (C.indexAt x) ∩ Q.baseSet (Q.indexAt x) ∈ 𝓝 x :=
    inter_mem ((C.isOpen_baseSet _).mem_nhds (C.mem_baseSet_at x))
      ((Q.isOpen_baseSet _).mem_nhds (Q.mem_baseSet_at x))
  obtain ⟨J,hJ,ρ,c,hc,hs⟩ := HermitianSectionChartCover.exists_finite_chart_partition_of_nhds I
    (fun x => C.baseSet (C.indexAt x) ∩ Q.baseSet (Q.indexAt x)) hn
  exact ⟨J,hJ,ρ,c,hc,(fun j x hx => (hs j hx).1),(fun j x hx => (hs j hx).2)⟩

/-- One auxiliary partition and its actual nested coefficient cutoffs work for
EVERY original smooth real coefficient and BOTH smooth spinor families. Although the
three chart centers are packaged equally, Q and C indices/coframes stay independent. -/
theorem exists_finite_common_cutoff_identities :
    ∃ (J : Type uM) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I M Set.univ)
      (c : J → M) (η : J → M → ℝ),
      (∀ j, tsupport (ρ j) ⊆ (chartAt H (c j)).source) ∧
      (∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (c j))) ∧
      (∀ j, tsupport (ρ j) ⊆ Q.baseSet (Q.indexAt (c j))) ∧
      (∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (η j)) ∧ (∀ j, HasCompactSupport (η j)) ∧
      (∀ j, tsupport (η j) ⊆ (chartAt H (c j)).source) ∧
      (∀ j, tsupport (η j) ⊆ C.baseSet (C.indexAt (c j))) ∧
      (∀ j, tsupport (η j) ⊆ Q.baseSet (Q.indexAt (c j))) ∧
      (∀ j, ∀ᶠ x in 𝓝ˢ (tsupport (ρ j)), η j x = 1) ∧
      (∀ j x, η j x ∈ Icc 0 1) ∧
      ∀ j (β : SmoothRealOneForm (I := I) (M := M)),
      (∀ s : PositiveSmoothL2 C g,
        chartCoordinatesLinear I (c j) (c j) (ρ j)
            (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
          fun y => (Complex.I / 2 : ℂ) • chiralSymbolPlus
            (chartMixedCovector (C := C) g Q q (c j) (c j) (c j) y
              (chartCoordinatesLinear I (c j) (c j) (η j) (Q.fromRealForm β) y))
            (chartCoordinatesLinear I (c j) (c j) (ρ j) (toSection I _ s) y)) ∧
      (∀ s : NegativeSmoothL2 C g,
        chartCoordinatesLinear I (c j) (c j) (ρ j)
            (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
          fun y => (Complex.I / 2 : ℂ) • chiralSymbolMinus
            (chartMixedCovector (C := C) g Q q (c j) (c j) (c j) y
              (chartCoordinatesLinear I (c j) (c j) (η j) (Q.fromRealForm β) y))
            (chartCoordinatesLinear I (c j) (c j) (ρ j) (toSection I _ s) y)) := by
  obtain ⟨J,hJ,ρ,c,hc,hC,hQ⟩ := exists_common_chart_partition (C := C) g Q
  have hex (j : J) := exists_nested_cutoff_identities g Q q hm hq (c j) (c j) (c j) (ρ j)
    (hc j) (hC j) (hQ j)
  choose η hη hηK hηc hηC hηQ hone hrange hlaws using hex
  exact ⟨J,hJ,ρ,c,η,hc,hC,hQ,hη,hηK,hηc,hηC,hηQ,hone,hrange,hlaws⟩

end IndexTheory.Index.Spin4.MixedFrameCommonCover4
#lint- only unusedArguments simpNF synTaut
