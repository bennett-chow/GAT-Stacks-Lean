import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCuts.Radial

/-! Marked original necks with a prescribed spherical quotient from the finite model catalogue. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

/-- The genuine marked geometry on an original body end with the specified model quotient.
The gluing angle is the original one supplied by its shell embedding. -/
structure FixedModelBodyEnd (g : SmoothRiemannianMetric (𝓡 4) M)
    (Q : RoundSphereQuotient.{0, 0} V 3) where
  center : M
  scale : ℝ
  scale_pos : 0 < scale
  embedding : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞
  error : ℝ
  error_le : error ≤ 1 / 64
  shell : IsMarkedC1RoundShellApproximation Q (scaleMetric (scale ^ 2) (sq_pos_of_pos scale_pos) g)
    center (1 / 2) 2 error embedding
  radius : M → ℝ
  clipped : IsBoundaryRadius Q (scaleMetric (scale ^ 2) (sq_pos_of_pos scale_pos) g)
    center embedding radius

variable {g : SmoothRiemannianMetric (𝓡 4) M} {Q : RoundSphereQuotient.{0, 0} V 3}

def MarkedBodyEnd.fixedModel (h : MarkedBodyEnd g) : FixedModelBodyEnd g h.Q :=
  ⟨h.center,h.scale,h.scale_pos,h.embedding,h.error,h.error_le,h.shell,h.radius,h.clipped⟩

def FixedModelBodyEnd.central (h : FixedModelBodyEnd g Q) (s : BodyCutSide) : MarkedBodyEnd g :=
  ⟨Q,h.center,h.scale,h.scale_pos,h.embedding,h.error,h.error_le,h.shell,h.radius,h.clipped,
    s,3/2,by constructor <;> norm_num⟩

end DifferentialGeometry.FourManifold
