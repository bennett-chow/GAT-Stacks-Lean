import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.OriginalEnd

/-! Change the body scale while keeping the physical marked necks and clipped cuts identical. -/
noncomputable section
open Set Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    {g : SmoothRiemannianMetric (𝓡 4) M} {Q : RoundSphereQuotient.{0, 0} V 3}

theorem neck_metric_normalize_body_units (g : SmoothRiemannianMetric (𝓡 4) M) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    scaleMetric ((a * r) ^ 2) (sq_pos_of_pos (mul_pos ha hr))
      (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g) =
      scaleMetric (a ^ 2) (sq_pos_of_pos ha) g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner,scaleMetric_inner,scaleMetric_inner]
  field_simp

def FixedModelBodyEnd.normalize (h : FixedModelBodyEnd g Q) {r : ℝ} (hr : 0 < r) :
    FixedModelBodyEnd (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g) Q where
  center := h.center
  scale := h.scale*r
  scale_pos := mul_pos h.scale_pos hr
  embedding := h.embedding
  error := h.error
  error_le := h.error_le
  shell := (neck_metric_normalize_body_units g h.scale_pos hr).symm ▸ h.shell
  radius := h.radius
  clipped := (neck_metric_normalize_body_units g h.scale_pos hr).symm ▸ h.clipped

theorem FixedModelBodyEnd.normalize_endRegion (h : FixedModelBodyEnd g Q) {r : ℝ} (hr : 0 < r)
    (s : BodyCutSide) : ((h.normalize hr).central s).endRegion = (h.central s).endRegion := by
  cases s <;>
    unfold MarkedBodyEnd.endRegion FixedModelBodyEnd.central FixedModelBodyEnd.normalize <;>
    dsimp only <;> rw [neck_metric_normalize_body_units g h.scale_pos hr]

end DifferentialGeometry.FourManifold
