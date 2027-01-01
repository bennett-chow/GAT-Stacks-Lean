/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldRegularVolume

/-! # Four-dimensional volume vanishes on the isolated isotropy points -/
noncomputable section
open Set Function MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal
attribute [local instance 2] borelOf borelSpace_borelOf

namespace BryantBlueprint

/-- Smooth Riemannian volume in positive dimension gives zero mass to a point. -/
theorem riemannianVolume_noAtoms {n : ℕ} (hn : n ≠ 0) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (G : SmoothRiemannianMetric (𝓡 n) M) :
    NullSingletonClass (riemannianVolumeMeasure (𝓡 n) M G) := by
  have : NeZero n := ⟨hn⟩
  constructor
  intro x
  rw [riemannianVolumeMeasure_chart_set_euclidean G x (measurableSet_singleton _)
    (singleton_subset_iff.mpr (mem_extChartAt_source x))]
  simp

end BryantBlueprint
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X]
  {A : Atlas X} (g : RiemannianMetric A)

/-- Even a singular center has zero volume. Its inverse image in its own
uniformizer is the single fixed origin. -/
theorem volume_noAtoms : NullSingletonClass g.volume := by
  constructor
  intro x
  let c := A.chart x
  let : MeasurableSpace c.Domain := borel _
  let : BorelSpace c.Domain := ⟨rfl⟩
  have hzero : NullSingletonClass (riemannianVolumeMeasure model c.Domain (g.lift x)) :=
    BryantBlueprint.riemannianVolume_noAtoms (by decide : 4 ≠ 0) _
  have hf : c.project ⁻¹' {x} = {c.origin} := by
    ext z
    change c.project z = x ↔ z = c.origin
    constructor
    · intro h
      obtain ⟨γ,_,hγ⟩ := (c.fibers c.origin z).mp ((A.center x).trans h.symm)
      exact Subtype.ext (hγ.symm.trans (map_zero γ))
    · rintro rfl
      exact A.center x
  rw [g.hasVolume_volume x _ (measurableSet_singleton _) (singleton_subset_iff.mpr ⟨_,A.center x⟩)]
  change riemannianVolumeMeasure model _ (g.lift x) (c.project ⁻¹' {x}) / _ = 0
  rw [hf,hzero.measure_singleton,ENNReal.zero_div]

/-- Isolated isotropy removes no orbifold volume, even on a noncompact model. -/
theorem volume_singular : g.volume {x : X | ¬ A.Regular x} = 0 := by
  let : NullSingletonClass g.volume := g.volume_noAtoms
  exact ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    A.isDiscrete_singular).measure_zero _

end BryantOrbifold.RiemannianMetric
