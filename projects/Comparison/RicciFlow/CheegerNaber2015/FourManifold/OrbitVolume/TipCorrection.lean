import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.Projection

/-! A vanishing measure correction at the tip restores the sharp cap bound everywhere. -/
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (Γ : Subgroup (Euc n ≃ₗᵢ[ℝ] Euc n)) [Fintype Γ]
local instance : MeasurableSpace (euclideanOrbitSpace Γ) := borel _
local instance : BorelSpace (euclideanOrbitSpace Γ) := ⟨rfl⟩

/-- Auxiliary measures on the genuine quotient. The excess is supported near the vertex. -/
def correctedOrbitMeasure (s : ℝ) : Measure (euclideanOrbitSpace Γ) :=
  volume.map (orbitProjection Γ) + (Fintype.card Γ : ℝ≥0∞) •
    (volume.restrict (ball 0 ((2 * (Fintype.card Γ : ℝ) + 1) * s))).map (orbitProjection Γ)

instance (s : ℝ) : SFinite (correctedOrbitMeasure Γ s) := by
  unfold correctedOrbitMeasure
  infer_instance

theorem correctedOrbitMeasure_ball_lower [NeZero (Module.finrank ℝ (Euc n))]
    (hf : ∀ A : Γ, A ≠ 1 → ∀ x : Euc n, A.val x = x → x = 0)
    {s : ℝ} (hs : 0 < s) (y : euclideanOrbitSpace Γ) :
    (Fintype.card Γ : ℝ≥0∞) * ENNReal.ofReal (euclideanUnitBallVolume n * s^n) ≤
      correctedOrbitMeasure Γ s (ball y s) := by
  obtain ⟨x,rfl⟩ := orbitProjection_surjective Γ y
  rw [correctedOrbitMeasure,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_orbitProjection Γ) measurableSet_ball,
    Measure.map_apply (measurable_orbitProjection Γ) measurableSet_ball]
  by_cases hx : 2 * s * (Fintype.card Γ : ℝ) ≤ ‖x‖
  · rw [orbit_preimage_ball_volume Γ hf x hs hx]
    exact le_self_add
  · apply le_trans ?_ le_add_self
    apply mul_le_mul' (le_refl _)
    rw [← volume_euclidean_ball x hs,Measure.restrict_apply
      ((measurable_orbitProjection Γ) measurableSet_ball)]
    apply measure_mono
    intro z hz
    refine ⟨(dist_orbitProjection_le Γ z x).trans_lt hz,?_⟩
    change dist z 0 < _
    have hx' := lt_of_not_ge hx
    have hd : dist z x < s := hz
    rw [← dist_zero_right] at hx'
    linarith [dist_triangle z x 0]

theorem correctedOrbitMeasure_ball_origin_upper [NeZero (Module.finrank ℝ (Euc n))]
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    correctedOrbitMeasure Γ s (ball (orbitProjection Γ 0) r) ≤
      ENNReal.ofReal (euclideanUnitBallVolume n * r^n) + (Fintype.card Γ : ℝ≥0∞) *
        ENNReal.ofReal (euclideanUnitBallVolume n * ((2*(Fintype.card Γ : ℝ)+1)*s)^n) := by
  rw [correctedOrbitMeasure,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_orbitProjection Γ) measurableSet_ball,
    Measure.map_apply (measurable_orbitProjection Γ) measurableSet_ball,
    Measure.restrict_apply ((measurable_orbitProjection Γ) measurableSet_ball),
    orbit_preimage_ball_origin,volume_euclidean_ball _ hr]
  apply add_le_add (le_refl _)
  apply mul_le_mul' (le_refl _)
  rw [← volume_euclidean_ball (0 : Euc n) (by positivity)]
  exact measure_mono inter_subset_right

end DifferentialGeometry.FourManifold
