import IndexTheory.Integration.TopFormIntegral
import IndexTheory.Integration.VolumeFormNaturality
import DifferentialGeometry.Tensor.Exterior.Pullback
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! # Restriction of top-form integrals to an open submanifold -/

noncomputable section
open Bundle Manifold Set Module MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure

namespace IndexTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {n : ℕ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem metricVolumeFormAt_restrictOpen
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (U : TopologicalSpace.Opens M) (x : U) :
    metricVolumeFormAt (g.restrictOpen U) (o.restrictOpen U) x =
      metricVolumeFormAt g o x.val := by
  exact (metricVolumeFormAt_map (g.restrictOpen U) g (o.restrictOpen U) o x x.val
    (ContinuousLinearEquiv.refl ℝ E) (fun _ _ => rfl) (by
      change Orientation.map (Fin n) (LinearEquiv.refl ℝ E) (o.orientation x.val) = _
      rw [Orientation.map_refl]
      rfl)).symm

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The scalar top-form coefficient restricts by the actual open inclusion. -/
theorem topFormDensity_restrictOpen
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (U : TopologicalSpace.Opens M) (α : DifferentialForm I M n) (x : U) :
    topFormDensity (g.restrictOpen U) (o.restrictOpen U)
      (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val α) x =
      topFormDensity g o α x.val := by
  apply topFormDensity_eq_of_eq_smul
  rw [DifferentialForm.pullback_apply, metricVolumeFormAt_restrictOpen,
    DifferentialGeometry.mfderiv_subtype_val]
  change α x.val = topFormDensity g o α x.val • metricVolumeFormAt g o x.val
  exact eq_topFormDensity_smul g o α x.val

/-- The intrinsic integral on an open submanifold is the restricted ambient
integral, with no compactness assumption on the open set. -/
theorem integralTopForm_restrictOpen
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (U : TopologicalSpace.Opens M) (α : DifferentialForm I M n) :
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    integralTopForm (g.restrictOpen U) (o.restrictOpen U)
      (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val α) =
      integralTopFormOn g o α U := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  unfold integralTopForm integralTopFormOn
  rw [← map_riemannianVolumeMeasure_restrictOpen g U]
  have he : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  rw [he.integral_map]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (topFormDensity_restrictOpen g o U α)

end IndexTheory
