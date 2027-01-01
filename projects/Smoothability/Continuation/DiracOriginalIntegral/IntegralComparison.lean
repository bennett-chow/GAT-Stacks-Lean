import Continuation.DiracOriginalIntegral.TopFormIntegral
import Continuation.DiracOriginalIntegral.OrientationComparison
import Continuation.DiracCurvatureIntegral.MetricIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-! Equality of the original metric-density and intrinsic top-form integrals. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] in
private theorem density_volume_eq (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (α : DifferentialForm I M n) (x : M) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let _ : Fact (Module.finrank ℝ (TangentSpace I x) = n) :=
      ⟨(show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl).trans
        o.dimension_eq⟩
    (α x).toAlternatingMap = topFormDensity g o α x •
      ((ManifoldOrientation.equivOrientation o).orientationAt x).volumeForm := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : Fact (Module.finrank ℝ (TangentSpace I x) = n) :=
      ⟨(show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl).trans
        o.dimension_eq⟩
  dsimp only
  rw [ManifoldOrientation.equivOrientation_apply_orientationAt]
  have h := congrArg ContinuousAlternatingMap.toAlternatingMap (eq_topFormDensity_smul g o α x)
  rw [ContinuousAlternatingMap.toAlternatingMap_smul, metricVolumeFormAt_toAlternatingMap] at h
  exact h

/-- The original scalar density is integrable against the original metric measure
on a compact manifold, with no supplied integrability or coordinate formula. -/
theorem integrable_topFormDensity_of_compactSpace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (α : DifferentialForm I M n) :
    Integrable (topFormDensity g o α)
      (Integral.Measure.riemannianVolumeMeasure I M g) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let φ := differentialFormEquivSmoothForm I M n α
  have hi := φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact
    (Module.finBasisOfFinrankEq ℝ E o.dimension_eq)
  rw [Smoothability.SpinSpinCCompatibility.donorVolume_eq_accepted g]
  exact hi.integrable_of_eq_smul_volumeForm (ManifoldOrientation.equivOrientation o)
    (topFormDensity g o α) (density_volume_eq g o α)

/-- The literal original integral equals the intrinsic integral of the same
pointwise form with the same orientation. The original measure is unchanged. -/
theorem integralTopForm_eq_intrinsic (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (α : DifferentialForm I M n) :
    integralTopForm g o α = TauCeti.integralTopForm
      (ManifoldOrientation.equivOrientation o) (differentialFormEquivSmoothForm I M n α).1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let φ := differentialFormEquivSmoothForm I M n α
  have hi := φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact
    (Module.finBasisOfFinrankEq ℝ E o.dimension_eq)
  unfold integralTopForm
  rw [Smoothability.SpinSpinCCompatibility.donorVolume_eq_accepted g]
  exact (TauCeti.integralTopForm_eq_integral_of_eq_smul_volumeForm
    (ManifoldOrientation.equivOrientation o) φ.1 hi (topFormDensity g o α)
      (density_volume_eq g o α)).symm

/-- The inverse carrier comparisons also preserve the integral. -/
theorem integralTopForm_equiv_symm (g : SmoothRiemannianMetric I M)
    (o : TauCeti.Manifold.Orientation I M (Fin n)) (α : TauCeti.SmoothForm I M ℝ n) :
    integralTopForm g (ManifoldOrientation.equivOrientation.symm o)
      ((differentialFormEquivSmoothForm I M n).symm α) = TauCeti.integralTopForm o α.1 := by
  rw [integralTopForm_eq_intrinsic, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Metric independence follows from equality with intrinsic integration. -/
theorem integralTopForm_changeMetric_of_compactSpace (g h : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (α : DifferentialForm I M n) :
    integralTopForm h o α = integralTopForm g o α := by
  rw [integralTopForm_eq_intrinsic, integralTopForm_eq_intrinsic]

/-- Reversing the original orientation reverses the original integral. -/
theorem integralTopForm_opposite_of_compactSpace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (α : DifferentialForm I M n) :
    integralTopForm g o.opposite α = -integralTopForm g o α := by
  rw [integralTopForm_eq_intrinsic, integralTopForm_eq_intrinsic,
    ManifoldOrientation.equivOrientation_opposite, TauCeti.integralTopForm_neg]

end IndexTheory
