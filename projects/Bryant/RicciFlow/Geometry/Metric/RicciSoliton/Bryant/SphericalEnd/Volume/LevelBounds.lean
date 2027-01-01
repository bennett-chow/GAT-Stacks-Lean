/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.Sublevel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.CanonicalVolume

/-! # The zeroth-order spherical-end contract from the two geometric limits -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

private theorem finite_sublevel_of_exhaustion {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] {f : X → ℝ}
    (hf : Tendsto f (cocompact X) atTop) (s : ℝ) : μ {x | f x ≤ s} ≠ ⊤ := by
  obtain ⟨K, hK, hc⟩ := mem_cocompact.mp (hf.eventually (eventually_gt_atTop s))
  have hsub : {x | f x ≤ s} ⊆ K := by
    intro x hx
    by_contra h
    exact (not_lt.mpr (show f x ≤ s from hx)) (hc h)
  exact ((measure_mono hsub).trans_lt hK.measure_lt_top).ne

namespace BryantBlueprint.SphericalLevelBounds
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "∞₄" => comap (norm : V → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In the smooth case exhaustion gives the finite-volume core required to recover
the entire spherical level-bound contract from the angular and scalar limits. -/
theorem of_limits (C : NormalEndChart g f) (hf : Tendsto f (cocompact M) atTop)
    (hr : C.UniformRoundLimit)
    (hR : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) ∞₄ (𝓝 (3 / 2 : ℝ))) :
    SphericalLevelBounds C := by
  let μ := riemannianVolumeMeasure I₄ M g
  have : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  exact ⟨hr, hR, hr.sublevel_volume C (C.scalar_zero_of_leading hR) (lt_add_one C.start)
    (finite_sublevel_of_exhaustion μ hf _)⟩

end BryantBlueprint.SphericalLevelBounds

namespace BryantOrbifold.SmoothExterior
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N] (E : SmoothExterior g f N)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On the orbifold, exhaustion is required only on the ambient space. The
regular exterior can have an inner end, even when the ambient space has one end. -/
theorem sphericalLevelBounds_of_limits (C : NormalEndChart E.metric E.potential)
    (hf : Tendsto f (cocompact X) atTop) (hr : C.UniformRoundLimit)
    (hR : Tendsto (fun x => ‖x‖ * metricScalarAt E.metric (C.chart x))
      (comap (norm : V → ℝ) atTop) (𝓝 (3 / 2 : ℝ))) : SphericalLevelBounds C := by
  let μ := g.volume
  let ν := riemannianVolumeMeasure model N E.metric
  have : IsLocallyFiniteMeasure μ := g.hasVolume_volume.locallyFinite
  let s := C.start + 1
  let B := {x : X | f x ≤ s}
  have hB : MeasurableSet B := (isClosed_le f.continuous continuous_const).measurableSet
  have hpre : E.project ⁻¹' B = {y | E.potential y ≤ s} := by
    ext y
    change f (E.project y) ≤ s ↔ _
    rw [E.potential_project]
    rfl
  have he : ν.map E.project = μ.restrict E.project.target := E.map_volume g.hasVolume_volume
  have him := congrArg (fun m : Measure X => m B) he
  change ν.map E.project B = μ.restrict E.project.target B at him
  rw [Measure.map_apply (E.project.isOpenEmbedding E.full_source).continuous.measurable hB,
    Measure.restrict_apply hB, hpre] at him
  have hfin : ν {y | E.potential y ≤ s} ≠ ⊤ := by
    rw [him]
    exact ((measure_mono inter_subset_left).trans_lt
      (finite_sublevel_of_exhaustion μ hf s).lt_top).ne
  exact ⟨hr, hR, hr.sublevel_volume C (C.scalar_zero_of_leading hR) (lt_add_one C.start) hfin⟩

end BryantOrbifold.SmoothExterior
