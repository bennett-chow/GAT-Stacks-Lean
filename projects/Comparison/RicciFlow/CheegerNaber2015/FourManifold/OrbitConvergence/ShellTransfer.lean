import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.ModelMass
import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.ReverseSampling

/-! Sharp lower volume transfer by lifting almost all of the quotient unit ball. -/
noncomputable section
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian.VolumeComparison
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ]
local instance : MeasurableSpace (euclideanOrbitSpace Γ) := borel _
local instance : BorelSpace (euclideanOrbitSpace Γ) := ⟨rfl⟩
variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  (μ : ∀ i, Measure (X i)) [∀ i, SFinite (μ i)]

theorem eventually_shell_mass_comparison
    (hGH : TendstoPointedGromovHausdorff X p (orbitProjection Γ 0))
    {t R s c δ : ℝ} (ht : 0 < t) (htR : t ≤ R) (hs : 0 < s)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hδt : 3 * δ ≤ t / 2) (hR : R + s + 3 * δ ≤ 1)
    (hl : ∀ᶠ i in atTop, ∀ z, t / 2 ≤ dist z (p i) → dist z (p i) ≤ 2 →
      ENNReal.ofReal (c * s ^ 4) ≤ μ i (ball z s)) :
    ∀ᶠ i in atTop, ENNReal.ofReal (c * s ^ 4) *
        ENNReal.ofReal (euclideanUnitBallVolume 4 * (R ^ 4 - t ^ 4)) ≤
      ((Fintype.card Γ : ℝ≥0∞) * ENNReal.ofReal (euclideanUnitBallVolume 4 * (s + 3 * δ) ^ 4)) *
        μ i (ball (p i) 1) := by
  let b := orbitProjection Γ 0
  let A := ball b R \ ball b t
  have ha {y : euclideanOrbitSpace Γ} (hy : y ∈ A) : t ≤ dist y b ∧ dist y b < R :=
    ⟨le_of_not_gt hy.2,hy.1⟩
  have hinc : A ⊆ ball b 2 := fun y hy => (ha hy).2.trans (by linarith)
  filter_upwards [hGH.eventually_lift_limit_twoBall hδ hδ₁,hl] with i H hi
  obtain ⟨f,hf,hr,hpre⟩ := H
  rw [← liftedOrbitVolume_shell Γ ht htR]
  apply ball_mass_comparison_of_measurable_map (liftedOrbitVolume Γ) (μ i)
    (measurableSet_ball.diff measurableSet_ball) measurableSet_ball hf s
  · intro y hy
    have hd := abs_le.mp (hr y (hinc hy))
    obtain ⟨hty,hyR⟩ := ha hy
    exact hi _ (by linarith) (by linarith)
  · intro y hy z hz
    have hd := (abs_le.mp (hr y (hinc hy))).2
    have hzy : dist z (f y) < s := hz
    exact mem_ball.mpr (by linarith [dist_triangle z (f y) (p i),(ha hy).2])
  · intro z hz
    obtain ⟨w,hw⟩ := hpre z hz
    apply (measure_mono ?_).trans (liftedOrbitVolume_ball_le Γ w (by positivity : 0 < s + 3 * δ))
    exact (inter_subset_inter_right _ hinc).trans (hw s)

end DifferentialGeometry.FourManifold
