import IndexTheory.Integration.TopFormOpenRestriction

/-! # Top-form integrals over subsets of open submanifolds -/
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

/-- Integrating the actual restricted top form over the preimage of a
set agrees with the ambient integral over its intersection with the open set. -/
theorem integralTopFormOn_restrictOpen
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (U : TopologicalSpace.Opens M) (α : DifferentialForm I M n)
    (s : Set M) :
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    integralTopFormOn (g.restrictOpen U) (o.restrictOpen U)
      (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val α)
      ((Subtype.val : U → M) ⁻¹' s) = integralTopFormOn g o α (s ∩ U) := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  have he : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  unfold integralTopFormOn
  rw [← Measure.restrict_restrict' U.isOpen.measurableSet, ← map_riemannianVolumeMeasure_restrictOpen g U,
    he.setIntegral_map]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (topFormDensity_restrictOpen g o U α)

end IndexTheory
