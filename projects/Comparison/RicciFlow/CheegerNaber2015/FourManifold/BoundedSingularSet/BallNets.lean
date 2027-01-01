import RicciFlow.CheegerNaber2015.Stratification.RicciConeSplitting
import RicciFlow.CheegerNaber2015.Stratification.CorrespondenceBalls
import RicciFlow.CheegerNaber2015.Stratification.BasedConeBalls

/-! # Uniform closed-ball nets passed to a pointed Ricci limit -/
noncomputable section
open Set Metric Filter Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

/-- The Bishop–Gromov covering number for a closed ball of radius R with mesh s. -/
def ricciBallCoverNumber (n : ℕ) (κ R s : ℝ) : ℕ :=
  ⌈(hyperbolicRadialVolume κ (n - 1) (R + s / 2) /
    hyperbolicRadialVolume κ (n - 1) (s / 2 / 3)) ^ 2⌉₊

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A uniform finite net on every original closed ball of a prescribed radius and mesh. -/
theorem hasBallNet_of_ricci_lower_at_radius {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2))))
    {R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    HasBallNet p R s (ricciBallCoverNumber (Module.finrank ℝ E) κ R s) := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let r := s / 2
  let V := hyperbolicRadialVolume κ (Module.finrank ℝ E - 1)
  let D := V (R + r) / V (r / 3)
  have hr : 0 < r := half_pos hs
  have hD : 0 < D := div_pos (hyperbolicRadialVolume_pos hκ (by dsimp [r]; positivity))
    (hyperbolicRadialVolume_pos hκ (by positivity))
  obtain ⟨t, ht, hc, hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower
    g hg hκ hR hr hRic p
  have hclosed : closedBall p R = riemannianClosedBallOf g p R := by
    ext y
    change dist y p ≤ R ↔ edist p y ≤ ENNReal.ofReal R
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hR, dist_comm]
  have ht' : (t : Set M) ⊆ closedBall p R := hclosed ▸ ht
  refine ⟨t.subtype (fun y => y ∈ closedBall p R), ?_, ?_⟩
  · have hh : (t.card : ℝ) ≤ D ^ 2 := by
      change (t.card : ℝ≥0∞) ≤ ENNReal.ofReal D ^ 2 at hcard
      rwa [← ENNReal.ofReal_pow hD.le, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcard
    calc
      _ ≤ t.card := by rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
      _ ≤ ⌈D ^ 2⌉₊ := by exact_mod_cast hh.trans (Nat.le_ceil _)
  · intro y
    obtain ⟨z, hz, hyz⟩ := hc y (hclosed ▸ y.property)
    refine ⟨⟨z, ht' hz⟩, Finset.mem_subtype.mpr hz, ?_⟩
    change edist (y : M) z ≤ ENNReal.ofReal r at hyz
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hyz
    exact hyz.trans_lt (half_lt_self hs)

/-- Quantitative nets pass to the actual closed ball of the pointed limit. -/
theorem hasBallNet_of_ricci_limit {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hR : 0 ≤ R) (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2)))) {X : Type*} [MetricSpace X] (o : X) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace I _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p o →
      HasBallNet o R (1/2) (ricciBallCoverNumber (Module.finrank ℝ E) κ (R+1) (1/8)) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace I _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun _ => .ofT0PseudoMetricSpace _
  intro hlim
  obtain ⟨i, ⟨C⟩⟩ := (hlim.eventually_ballCorrespondence (by linarith : 0 ≤ R+1)
    (by norm_num : (0:ℝ)<1/4)).exists
  have H := hasBallNet_of_ricci_lower_at_radius (g i) (hg i) (p i) hκ (hRic i)
    (by linarith : 0 ≤ R+1) (by norm_num : (0:ℝ)<1/8)
  have h := C.symm.hasBallNet (by linarith : R ≤ R+1)
    (by rw [dist_self]; linarith : R+1/4+dist (p i) (p i) ≤ R+1) H
  norm_num at h ⊢
  exact h

end DifferentialGeometry
