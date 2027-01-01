import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.Projection

/-! Shell masses and a global upper cap bound on the actual orthogonal orbit space. -/
noncomputable section
open Metric Set MeasureTheory
open scoped ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian.VolumeComparison
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ V) := ⟨by simp⟩
variable (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ]
local instance : MeasurableSpace (euclideanOrbitSpace Γ) := borel _
local instance : BorelSpace (euclideanOrbitSpace Γ) := ⟨rfl⟩

/-- The unnormalized orbit measure counts all lifts in the Euclidean covering space. -/
def liftedOrbitVolume : Measure (euclideanOrbitSpace Γ) := volume.map (orbitProjection Γ)

instance : SFinite (liftedOrbitVolume Γ) := by unfold liftedOrbitVolume; infer_instance

theorem liftedOrbitVolume_ball_le (z : euclideanOrbitSpace Γ) {s : ℝ} (hs : 0 < s) :
    liftedOrbitVolume Γ (ball z s) ≤ (Fintype.card Γ : ℝ≥0∞) *
      ENNReal.ofReal (euclideanUnitBallVolume 4 * s ^ 4) := by
  obtain ⟨x,rfl⟩ := orbitProjection_surjective Γ z
  rw [liftedOrbitVolume,Measure.map_apply (measurable_orbitProjection Γ) measurableSet_ball,
    orbit_preimage_ball]
  apply (measure_iUnion_le _).trans
  simp only [volume_euclidean_ball (n := 4) _ hs,tsum_fintype,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,le_refl]

theorem liftedOrbitVolume_ball_origin {s : ℝ} (hs : 0 < s) :
    liftedOrbitVolume Γ (ball (orbitProjection Γ 0) s) =
      ENNReal.ofReal (euclideanUnitBallVolume 4 * s ^ 4) := by
  rw [liftedOrbitVolume,Measure.map_apply (measurable_orbitProjection Γ) measurableSet_ball,
    orbit_preimage_ball_origin,volume_euclidean_ball (n := 4) _ hs]

theorem liftedOrbitVolume_shell {t R : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    liftedOrbitVolume Γ (ball (orbitProjection Γ 0) R \ ball (orbitProjection Γ 0) t) =
      ENNReal.ofReal (euclideanUnitBallVolume 4 * (R ^ 4 - t ^ 4)) := by
  rw [measure_sdiff (ball_subset_ball htR) measurableSet_ball.nullMeasurableSet
    (by rw [liftedOrbitVolume_ball_origin Γ ht]; exact ENNReal.ofReal_ne_top),
    liftedOrbitVolume_ball_origin Γ (ht.trans_le htR),liftedOrbitVolume_ball_origin Γ ht,
    mul_sub,ENNReal.ofReal_sub _
      (mul_nonneg (euclideanUnitBallVolume_pos 4).le (pow_nonneg ht.le _))]

end DifferentialGeometry.FourManifold
