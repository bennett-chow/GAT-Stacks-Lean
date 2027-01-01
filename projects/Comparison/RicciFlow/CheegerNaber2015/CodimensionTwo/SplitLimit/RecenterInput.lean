import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedRecenter

/-! Moving an arbitrary pointed base while preserving vanishing Ricci and noncollapse. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Recenter at any limit point, retaining completeness of the same smooth source
manifolds, a uniform positive unit-ball volume and a genuine global tensor-norm
bound tending to zero, now at every retained index. -/
theorem exists_recentered_noncollapsed_subsequence_of_ricci_norm_decay
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) {X : Type*} [PseudoMetricSpace X] (b o : X) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p b →
    ∃ (σ : ℕ → ℕ) (q : ∀ i, M (σ i)) (v' : ℝ) (κ : ℕ → ℝ), StrictMono σ ∧ 0 < v' ∧
      Tendsto κ atTop (𝓝 0) ∧ (∀ i, dist (q i) (p (σ i)) ≤ dist o b + 2) ∧
      (∀ i, RicciBoundedBelow (g (σ i)) (-((n - 1 : ℕ) : ℝ) * κ i)) ∧
      (∀ i z, Real.sqrt (normSq0S (g (σ i)) z 2 (metricRicciAt (g (σ i)) z)) ≤ δ (σ i)) ∧
      (∀ᶠ i in atTop, ENNReal.ofReal v' ≤ riemannianVolumeMeasure (𝓡 n) (M (σ i))
        (g (σ i)) (riemannianBallOf (g (σ i)) (q i) 1)) ∧
      TendstoPointedGromovHausdorff (fun i => M (σ i)) q o := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH
  obtain ⟨φ, hφ, q, hq, hpoint⟩ := hGH.exists_recentered_subsequence o
  have he := hφ.tendsto_atTop.eventually hRic
  obtain ⟨ψ, hψ, hall⟩ := extraction_forall_of_eventually (fun _ : ℕ => he)
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  let d : ℝ := ((n - 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < n - 1 by omega)
  let κ (i : ℕ) := δ (σ i) / d
  have hκ : Tendsto κ atTop (𝓝 0) := by
    simpa only [κ, Function.comp_def, zero_div] using (hδ.comp hσ.tendsto_atTop).div_const d
  have hl (i : ℕ) : RicciBoundedBelow (g (σ i)) (-d * κ i) := by
    rw [show -d * κ i = -δ (σ i) by dsimp [κ]; field_simp]
    exact ricciBoundedBelow_of_metricRicci_norm_le _ _ (hall i)
  obtain ⟨v', hv', href⟩ := exists_lower_unit_volume_at_bounded_distance.{u}
    (show 0 < n by omega) (show 0 ≤ dist o b + 2 by positivity) hv
  refine ⟨σ, fun i => q (ψ i), v', κ, hσ, hv', hκ, fun i => hq (ψ i), hl, hall, ?_,
    fun R hR ε hε => hψ.tendsto_atTop.eventually (hpoint R hR ε hε)⟩
  filter_upwards [hσ.tendsto_atTop.eventually hvol, hκ.eventually_lt_const zero_lt_one]
    with i hi hki
  apply href (g (σ i)) (hg _) _ _ (hq (ψ i)) _ hi
  intro z w
  have h := hl i z w
  have hnn : 0 ≤ (g (σ i)).inner z w w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact ((g (σ i)).pos z w hw).le
  have hdκ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hki.le hd.le) hnn
  change -d * _ ≤ _
  linarith

end DifferentialGeometry
