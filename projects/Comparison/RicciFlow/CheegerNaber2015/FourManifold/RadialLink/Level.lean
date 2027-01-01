import RicciFlow.CheegerNaber2015.FourManifold.RadialFlow.Cutoff
import DifferentialGeometry.Topology.Manifold.SubmersionFiber
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! The intrinsic smooth three-manifold at unit distance from the marked limit basepoint. -/
noncomputable section
open Set Manifold TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Operator
local notation:max "V" n:arg => EuclideanSpace ℝ (Fin n)
variable {Y : Type*} [MetricSpace Y] {b : Y}

/-- The actual unit level of marked squared radius in the punctured limit ball. -/
abbrev radialUnitLink (b : Y) := {x : puncturedFourBall b // radialPotential b x = 1}

instance [ProperSpace Y] : CompactSpace (radialUnitLink b) := by
  apply isCompact_iff_compactSpace.mp
  exact isCompact_preimage_radialPotential b (K := {1}) isCompact_singleton
    (singleton_subset_iff.mpr (by constructor <;> norm_num))

/-- The squared radius has a surjective differential on its unit level. -/
theorem SmoothRadialRegion.submersionAt_unit_level (S : SmoothRadialRegion b) :
    letI := S.atlas
    letI := S.manifold
    ∀ x, radialPotential b x = 1 → Manifold.IsSubmersionAtOfComplement (V 3) (𝓡 4) 𝓘(ℝ) ∞
      (radialPotential b) x := by
  let := S.atlas
  let := S.manifold
  intro x hx
  apply (Topology.Manifold.isSubmersionAtOfComplement_of_surjective_mfderiv (radialPotential b)
    S.smooth x ?_).trans_F
  · apply ContinuousLinearEquiv.ofFinrankEq
    simp
  · intro z
    change ℝ at z
    let f := radialPotential b
    refine ⟨(z / 4 : ℝ) • gradFun S.metric f x,?_⟩
    rw [map_smul,← inner_gradFun]
    change (z / 4) * normGradSqFun S.metric f x = z
    rw [S.gradient_eq,hx]
    ring

/-- The smooth atlas of the real unit fiber, with its original subspace topology. -/
@[instance_reducible] def SmoothRadialRegion.linkAtlas (S : SmoothRadialRegion b) :
    ChartedSpace (V 3) (radialUnitLink b) :=
  letI := S.atlas
  letI := S.manifold
  Topology.Manifold.submersionFiberChartedSpace (radialPotential b) 1 S.submersionAt_unit_level

/-- The original unit link is smooth in the atlas obtained by the submersion theorem. -/
theorem SmoothRadialRegion.linkManifold (S : SmoothRadialRegion b) :
    letI := S.linkAtlas; IsManifold (𝓡 3) ∞ (radialUnitLink b) :=
  letI := S.atlas
  letI := S.manifold
  Topology.Manifold.submersionFiberIsManifold (radialPotential b) 1 S.submersionAt_unit_level

/-- Smoothness into the unit link can be tested after its inclusion into the punctured ball. -/
theorem SmoothRadialRegion.contMDiff_link_iff (S : SmoothRadialRegion b)
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
    (φ : P → radialUnitLink b) :
    letI := S.atlas; letI := S.linkAtlas
    ContMDiff I (𝓡 3) ∞ φ ↔ ContMDiff I (𝓡 4) ∞ (Subtype.val ∘ φ) :=
  letI := S.atlas
  letI := S.manifold
  Topology.Manifold.contMDiff_submersionFiber_iff (radialPotential b) 1 S.submersionAt_unit_level φ

/-- The unit-level inclusion is a smooth immersion in the original limit metric. -/
theorem SmoothRadialRegion.linkImmersion (S : SmoothRadialRegion b) :
    letI := S.atlas; letI := S.linkAtlas
    ContMDiff (𝓡 3) (𝓡 4) ∞ (Subtype.val : radialUnitLink b → puncturedFourBall b) ∧
      ∀ z, Function.Injective (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : radialUnitLink b → _) z) :=
  letI := S.atlas
  letI := S.manifold
  ⟨Topology.Manifold.contMDiff_submersionFiberInclusion _ 1 S.submersionAt_unit_level,
    Topology.Manifold.mfderiv_submersionFiberInclusion_injective _ 1 S.submersionAt_unit_level⟩

/-- The metric induced by the marked unit-level immersion. -/
def SmoothRadialRegion.linkMetric (S : SmoothRadialRegion b) :
    letI := S.linkAtlas; letI := S.linkManifold; SmoothRiemannianMetric (𝓡 3) (radialUnitLink b) :=
  letI := S.atlas
  letI := S.manifold
  letI := S.linkAtlas
  letI := S.linkManifold
  S.metric.pullbackOfImmersion Subtype.val S.linkImmersion.1 S.linkImmersion.2

end DifferentialGeometry.FourManifold
