import IndexTheory.Index.ActualCoulombFrameFormula4
import IndexTheory.Index.MetricCovectorFiniteFrame4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombCutoffFormula4
open ActualCoulombFrameFormula4 MetricCovectorFiniteFrame4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)


variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
/-- Every genuine defining cutoff admits an actual four-frame first-order
formula for the original codifferential and d-plus. The outer frame cutoff and
the exact smooth reconstruction are constructed internally. -/
theorem exists_actual_cutoff_formula (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ η : C^∞⟮I,M;ℝ⟯, ∃ hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b),
      ∀ α : SmoothRealOneForm (I := I) (M := M), ∀ x : M,
      coulombValue C g q hm hq Q (ρ • α) x =
        ∑ j : Fin 4, ((cutoffCoefficient Q b ρ hb α j) x •
          coulombValue C g q hm hq Q (cutoffFrameForm Q b η hη j) x +
          coulombSymbol (covectorCoordinates g x (q (C.indexAt x) x)
            (cutoffDifferential (cutoffCoefficient Q b ρ hb α j).contMDiff x))
            (covectorCoordinates g x (q (C.indexAt x) x)
              (cutoffFrameForm Q b η hη j x))) := by
  obtain ⟨η,hη,hηone⟩ := exists_outer_cutoff Q b ρ hb
  refine ⟨η,hη,?_⟩
  intro α x
  rw [cutoff_reconstruction Q b ρ η hb hη hηone α]
  exact coulombValue_finite_frame C g q hm hq Q
    (cutoffCoefficient Q b ρ hb α) (cutoffFrameForm Q b η hη) x

end IndexTheory.Index.ActualCoulombCutoffFormula4
#print axioms IndexTheory.Index.ActualCoulombCutoffFormula4.exists_actual_cutoff_formula
#lint- only unusedArguments simpNF synTaut
