import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.OrbitRegion
import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.ClosedBall

/-! Marked isometry of the closed two-balls in the fixed-window limit and its round quotient. -/
noncomputable section
open Set Manifold Metric Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {b : Y}

theorem RoundRadialModel.exists_marked_closedTwoBall_isometry (R : RoundRadialModel b)
    (hgeo : ∀ a c : Y, ∃ γ : Path a c, ∀ s t, dist (γ s) (γ t) = dist s t * dist a c) :
    letI := deckFintype R.quotient
    let o := orbitProjection R.quotient.ρ.range (0 : V)
    ∃ F : closedBall b 2 ≃ᵢ closedBall o 2,
      F ⟨b,mem_closedBall_self (by norm_num)⟩ = ⟨o,mem_closedBall_self (by norm_num)⟩ ∧
      ∀ x : closedBall b 2, ∀ y : puncturedFourBall b, x.val = y.val →
        (F x).val = (R.puncturedOrbitChart y).val :=
  letI := deckFintype R.quotient
  exists_closedTwoBall_isometry_of_punctured_chart R.puncturedOrbitChart
    R.radius_puncturedOrbitChart
    R.local_distance_puncturedOrbitChart hgeo (exists_orbit_geodesic _)

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]

/-- The original smooth source closed two-balls converge to the two-ball of the exact same
finite subgroup as the smooth fixed-window collar, both in marked approximation and compact
Gromov--Hausdorff distance. Only the limiting two-ball need be isometric to this quotient. -/
theorem RoundRadialModel.eventually_roundQuotientApproximation_two (R : RoundRadialModel b)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {ε : ℝ} (hε : 0 < ε) :
    letI : ∀ i, MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b →
      ∀ᶠ i in atTop, HasRoundQuotientApproximation (g i) (hg i) (p i) R.quotient 2 ε := by
  let : ∀ i, MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun _ => .ofT0PseudoMetricSpace _
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let := deckFintype R.quotient
  let := properSpace_euclideanOrbitSpace R.quotient.ρ.range
  intro H
  obtain ⟨F,hF,_⟩ := R.exists_marked_closedTwoBall_isometry
    (exists_geodesic_of_complete_riemannian_pointed_limit M g hg p b H)
  let d := min (ε / 10) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  have hdε : d ≤ ε / 10 := min_le_left ..
  have hd1 : d ≤ 1 := min_le_right ..
  filter_upwards [H.eventually_ballCorrespondence (R := 2 + d) (by positivity) hd] with i hi
  obtain ⟨f,hf⟩ := hi.some.exists_based_ballMap (R := 2) (by norm_num) (by linarith) (by linarith)
    le_rfl (exists_constant_speed_path (g i) (hg i) (p i))
  have hh : IsBasedBallApproximation (by norm_num : (0 : ℝ) ≤ 2) (F ∘ f) (5 * d) := by
    constructor
    · have he := F.dist_eq (f ⟨p i,mem_closedBall_self (by norm_num)⟩)
        ⟨b,mem_closedBall_self (by norm_num)⟩
      rw [hF] at he
      exact he.le.trans hf.center
    · intro x y
      change |dist (F (f x)) (F (f y)) - dist x y| ≤ _
      simpa only [F.dist_eq] using hf.distortion x y
    · intro y
      obtain ⟨x,hx⟩ := hf.dense (F.symm y)
      refine ⟨x,?_⟩
      simpa only [Function.comp_apply,← F.dist_eq (f x) (F.symm y),F.apply_symm_apply] using hx
  exact ⟨hh.ghDistClosedBalls_le.trans_lt (by linarith),_,hh.mono (by linarith)⟩

end DifferentialGeometry.FourManifold
