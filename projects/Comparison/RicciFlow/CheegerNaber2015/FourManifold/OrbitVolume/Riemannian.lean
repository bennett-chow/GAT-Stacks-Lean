import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.Transfer
import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.Unrestricted

/-! Original noncollapsed ball volume bounds the degree of a flat cone limit. -/
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
  (hc : ∀ i, RiemannianMetricComplete (g i))
  (hRic : ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop, RicciBoundedBelow (g i) ((n - 1 : ℕ) * (-d)))

include hc hRic in
/-- For each fixed positive observation radius, vanishing lower Ricci deficit gives
the sharp asymptotic Euclidean ball volume upper bound uniformly in the center. -/
theorem eventually_ball_volume_le_of_ricci_deficit (hn : 0 < n) {r C : ℝ}
    (hr : 0 < r) (hC : euclideanUnitBallVolume n < C) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∀ᶠ i in atTop, ∀ z, riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) z r) ≤
      ENNReal.ofReal (C * r ^ n) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let w := euclideanUnitBallVolume n
  let F (d : ℝ) := w * Real.exp (Real.sqrt d * (n - 1 : ℕ) * r)
  have hcont : Continuous F := by dsimp only [F]; fun_prop
  have hh : Tendsto F (𝓝[>] 0) (𝓝 w) := by
    simpa [F] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨d,hd,hF⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (hh.eventually_lt_const hC)).exists
  filter_upwards [hRic d hd] with i hi
  intro z
  have h := (riemannianBallOf_volume_model_comparison (g i) (hc i) (-d)
    (by simpa only [finrank_euclideanSpace_fin] using hi) z hr le_rfl
    (fun hp => (not_lt_of_ge (neg_nonpos.mpr hd.le) hp).elim)).2
  rw [finrank_euclideanSpace_fin] at h
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  have he := modelVolume_neg_le_euclidean_mul_exp n hd.le le_rfl hr.le
  rw [modelVolume_zero n r hn] at he
  apply he.trans
  calc
    _ = F d * r ^ n := by dsimp only [F,w]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hF.le (pow_nonneg hr.le _)

include hc hRic in
/-- At the actual tip of a flat quotient limit, the Euclidean unit volume bounds the
original lower unit volume multiplied by the order of the free orthogonal group. -/
theorem group_order_mul_noncollapse_le_euclidean_unitVolume (hn : 0 < n)
    (Γ : Subgroup (Euc n ≃ₗᵢ[ℝ] Euc n)) [Fintype Γ]
    (hf : ∀ A : Γ, A ≠ 1 → ∀ x : Euc n, A.val x = x → x = 0)
    (p : ∀ i, M i) {v : ℝ} (hv : 0 ≤ v) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → TendstoPointedGromovHausdorff M p (orbitProjection Γ 0) →
    (Fintype.card Γ : ℝ) * v ≤ euclideanUnitBallVolume n := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let μ (i : ℕ) := riemannianVolumeMeasure (𝓡 n) (M i) (g i)
  let : ∀ i, SigmaFinite (μ i) := fun i => riemannianVolumeMeasure_sigmaFinite (g i)
  intro hvol hGH
  apply group_order_mul_volume_le_of_pointed_orbit_limit Γ hf μ hn hGH hv
    (euclideanUnitBallVolume_pos n)
  · simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball] using hvol
  · intro C hC r hr _
    simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball] using
      eventually_ball_volume_le_of_ricci_deficit M g hc hRic hn hr hC

end DifferentialGeometry.FourManifold
