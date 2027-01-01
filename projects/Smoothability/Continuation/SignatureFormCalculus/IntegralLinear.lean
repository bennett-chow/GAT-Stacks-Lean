import Continuation.DiracOriginalIntegral.IntegralComparison

/-! Linearity of the original oriented metric-density integral. -/
noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section
variable [SigmaCompactSpace M]

/-- Additivity of the original integral for integrable smooth top forms. -/
theorem integralTopForm_add (α β : DifferentialForm I M n)
    (hα : Integrable (topFormDensity g o α) (riemannianVolumeMeasure I M g))
    (hβ : Integrable (topFormDensity g o β) (riemannianVolumeMeasure I M g)) :
    integralTopForm g o (α + β) = integralTopForm g o α + integralTopForm g o β := by
  exact integral_add hα hβ

@[simp] theorem integralTopForm_smul (r : ℝ) (α : DifferentialForm I M n) :
    integralTopForm g o (r • α) = r * integralTopForm g o α := by
  exact integral_const_mul r (fun x => topFormDensity g o α x)

@[simp] theorem integralTopForm_neg (α : DifferentialForm I M n) :
    integralTopForm g o (-α) = -integralTopForm g o α := by
  exact integral_neg (fun x => topFormDensity g o α x)
end

theorem integralTopForm_add_of_compactSpace [CompactSpace M] (α β : DifferentialForm I M n) :
    integralTopForm g o (α + β) = integralTopForm g o α + integralTopForm g o β :=
  integralTopForm_add g o α β (integrable_topFormDensity_of_compactSpace g o α)
    (integrable_topFormDensity_of_compactSpace g o β)

end IndexTheory
