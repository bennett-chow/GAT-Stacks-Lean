import IndexTheory.Index.CovectorChartZeroExtension4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CovectorCoordinateNorm4
open DifferentialGeometry.Analysis.Sobolev.Chart
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  MetricCovectorFiniteFrame4 CoulombPrincipalSymbol4 ScalarFrameVector4
  ActualCoulombChartFormula4 Spin4.ChartCoefficients4
  Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4 HermitianSectionChartL2
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

open CovectorChartZeroExtension4
/-- The constructed coefficient vector is exactly the original metric
covector coordinates of the genuine cutoff form. -/
theorem coefficientVector_eq_coordinates (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    coefficientVector Q b ρ hb α x =
      covectorCoordinates g x (Q.coframe (Q.indexAt b) x) ((ρ • α) x) := by
  ext j
  rw [coefficientVector,scalarVector_apply,covectorCoordinates_apply]
  by_cases hx : ρ x=0
  · have hz := coefficientVector_eq_zero Q b ρ hb α x hx
    have hj := congrArg (fun v : R4 => v j) hz
    rw [coefficientVector,scalarVector_apply] at hj
    change cutoffCoefficient Q b ρ hb α j x = ρ x * _
    rw [hj,hx,zero_mul]
    rfl
  · rw [cutoffCoefficient_apply Q b ρ hb α j (hb (subset_tsupport (ρ : M → ℝ) hx))]
    rfl

/-- The squared norm is the physical cometric energy of the same cutoff
covector, independent of the auxiliary metric cover used to express it. -/
theorem coefficientVector_norm_sq (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    ‖coefficientVector Q b ρ hb α x‖^2 =
      (ρ • α) x (metricCovectorSharp g x ((ρ • α) x)) := by
  rw [coefficientVector_eq_coordinates]
  exact metricCovectorSharp_norm_sq g x (Q.coframe (Q.indexAt b) x) ((ρ • α) x)

end IndexTheory.Index.CovectorCoordinateNorm4
#print axioms IndexTheory.Index.CovectorCoordinateNorm4.coefficientVector_norm_sq
#lint- only unusedArguments simpNF synTaut
