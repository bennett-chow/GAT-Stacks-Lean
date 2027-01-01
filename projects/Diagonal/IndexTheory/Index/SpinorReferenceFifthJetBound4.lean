import IndexTheory.Index.FirstJetFifthCoordinateIdentity
import IndexTheory.Index.SpinorReferenceFirstJetH4LiftBound4
import Mathlib.Tactic.Linter
import IndexTheory.Index.SpinorH4ChartDerivatives4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceFifthJetBound4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionH3 HermitianSectionH4
open FirstJetLift FirstJetBounds4 FirstJetH2Image4 BundleDiracComposition4 WeakDirac4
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
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) (C.baseSet i))
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)

/-- Every actual ordered fifth coordinate has a common graph bound. The first
jet H4 lift estimate already consumes the independent actual H3 image bound. -/
theorem exists_reference_fifthJet_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w z t r : EuStd) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖HermitianSectionH5.fifthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t r (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
              (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖HermitianSectionH5.fifthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t r (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
              (negativeTestOperator A g q hm R s)‖)) := by
  intro A R
  let pN : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pJ : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH5.fifthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t r (toSection I _ s)‖
  let nJ : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH5.fifthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t r (toSection I _ s)‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pJ s ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nJ s ≤ B*(nN s+pN (negativeTestOperator A g q hm R s)))
  have liftBound := ReferenceFirstJetH4Bound4.exists_reference_firstJet_H4_bound
    (C := C) g q hm hq ρ a b ha hb c d χ hc hd v
  let L := liftBound.choose
  have hL := liftBound.choose_spec.1
  have hlp := liftBound.choose_spec.2.1
  have hln := liftBound.choose_spec.2.2
  obtain ⟨η,hη,hηc,hηd,he,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have fourthBound := H4ChartDerivatives4.exists_arbitrary_cutoff_fourthDerivative_le_H4
    (C := C) g q hm hq ρ a b ha hb c d ηm hηc hηd w z t r
  let K := fourthBound.choose
  have hK := fourthBound.choose_spec.1
  have hkp := fourthBound.choose_spec.2.1
  have hkn := fourthBound.choose_spec.2.2
  refine ⟨K*L, mul_nonneg hK hL, ?_, ?_⟩
  · intro s
    have heq := FifthJetLiftIdentity.firstJetLift_fourthDerivativeL2
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
        hη hηc hηd he.self_of_nhdsSet s v w z t r
    have hj := (congrArg norm heq).symm.trans_le
      (hkp (firstJetLift I g c d χ.contMDiff hc hd s v))
    exact hj.trans ((mul_le_mul_of_nonneg_left (hlp s) hK).trans_eq (mul_assoc _ _ _).symm)
  · intro s
    have heq := FifthJetLiftIdentity.firstJetLift_fourthDerivativeL2
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
        hη hηc hηd he.self_of_nhdsSet s v w z t r
    have hj := (congrArg norm heq).symm.trans_le
      (hkn (firstJetLift I g c d χ.contMDiff hc hd s v))
    exact hj.trans ((mul_le_mul_of_nonneg_left (hln s) hK).trans_eq (mul_assoc _ _ _).symm)

end IndexTheory.Index.Spin4.ReferenceFifthJetBound4
#lint- only unusedArguments simpNF synTaut
