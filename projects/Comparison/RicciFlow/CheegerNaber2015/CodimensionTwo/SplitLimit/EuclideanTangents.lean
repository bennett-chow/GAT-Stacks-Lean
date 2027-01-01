import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.TangentApproximation
import RicciFlow.CheegerNaber2015.RicciLimits.RegularPoints

/-! All tangents are Euclidean wherever source harmonic coordinates persist. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace Metric

/-- Scale the source distances and dilate the Euclidean model by the same factor. -/
theorem HasOpenBallApproximation.rescale_euclidean {X E : Type*} [dX : PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X} {R ε c : ℝ} (hc : 0 < c)
    (H : HasOpenBallApproximation p (0 : E) (R / c) (ε / c)) :
    @HasOpenBallApproximation X E (dX.rescale c hc) _ p 0 R ε := by
  obtain ⟨f, hb, hd, hden⟩ := H
  let inc : @ball X (dX.rescale c hc) p R → ball p (R / c) := fun x =>
    ⟨x, (dX.rescale_ball c hc p R) ▸ x.property⟩
  refine ⟨fun x => c • f (inc x), fun x hx => by
    change c • f (inc x) = 0; rw [hb _ hx, smul_zero], ?_, ?_⟩
  · intro x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
    change |c * dist (f (inc x)) (f (inc y)) - c * dist x.val y.val| ≤ ε
    rw [← mul_sub, abs_mul, abs_of_pos hc, mul_comm]
    exact (le_div_iff₀ hc).mp (hd (inc x) (inc y))
  · intro y hy
    have hsy : c⁻¹ • y ∈ ball (0 : E) (R / c - ε / c) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
        ← sub_div, ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hc]
      exact mem_ball_zero_iff.mp hy
    obtain ⟨x, hx⟩ := hden _ hsy
    have hxr : x.val ∈ @ball X (dX.rescale c hc) p R := (dX.rescale_ball c hc p R).symm ▸ x.property
    refine ⟨⟨x, hxr⟩, ?_⟩
    change dist (c • f x) y ≤ ε
    calc
      _ = dist (c • f x) (c • (c⁻¹ • y)) := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      _ = c * dist (f x) (c⁻¹ • y) := by rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
      _ ≤ _ := by simpa only [mul_comm c] using (le_div_iff₀ hc).mp hx

end Metric

namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- All shrinking scales give the Euclidean pointed limit when the original
sources carry uniform elliptic harmonic charts of fixed positive radius. -/
theorem tendsto_euclidean_of_uniform_charts_and_vanishing_scales {n : ℕ}
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)
    {r : ℝ} (hr : 0 < r) (hchart : ∀ i, HasEllipticChart (g i) (1 / 2) 2 (p i) r)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    @TendstoPointedGromovHausdorff M
      (fun i => (g i).toPseudoMetricSpace.rescale (t i)⁻¹ (inv_pos.mpr (ht i))) p _ _
      (0 : Euc n) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro R hR ε hε
  let η := min (1 / 2) (ε / (4 * R))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hsmall : 4 * η * R ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * R)).mp (min_le_right (1 / 2) (ε / (4 * R)))
    dsimp [η]; linarith
  obtain ⟨a, ha, hf⟩ := exists_uniform_euclidean_approximation_scale.{u} n hr hη (min_le_left ..)
  have hscale : Tendsto (fun i => t i * R) atTop (𝓝 0) := by simpa using ht0.mul_const R
  filter_upwards [hscale.eventually_lt_const ha] with i hi
  have H := hf (g i) (p i) (hchart i) (t i * R) (mul_pos (ht i) hR) hi.le
  have H' : HasOpenBallApproximation (p i) (0 : Euc n) (R / (t i)⁻¹) (ε / (t i)⁻¹) := by
    rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm R]
    apply H.mono_error
    calc
      _ = (4 * η * R) * t i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (ht i).le
  obtain ⟨F, hb, hd, hden⟩ := H'.rescale_euclidean (inv_pos.mpr (ht i))
  exact ⟨F, hb _ rfl, hd, hden⟩

/-- A positive source chart radius on a subsequence identifies every proper
tangent cone of its pointed limit with Euclidean n-space, including its basepoint. -/
theorem exists_based_euclidean_tangent_of_frequently_harmonic_charts {n : ℕ}
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)
    {r : ℝ} (hr : 0 < r) (hchart : ∃ᶠ i in atTop, HasEllipticChart (g i) (1 / 2) 2 (p i) r)
    {X : Type*} [PseudoMetricSpace X] (x : X) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (y : Y) (ht : IsTangentCone x y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p x → ∃ J : Y ≃ᵢ Euc n, J y = 0 := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hp
  obtain ⟨σ, hσ, hh⟩ := extraction_forall_of_frequently (fun _ : ℕ => hchart)
  obtain ⟨φ, _, t, ht, ht0, hY⟩ := ht.exists_source_realization (hp.comp hσ.tendsto_atTop)
  have hE := tendsto_euclidean_of_uniform_charts_and_vanishing_scales
    (fun i => M (σ (φ i))) (fun i => g (σ (φ i))) (fun i => p (σ (φ i))) hr
    (fun i => hh (φ i)) ht ht0
  exact @TendstoPointedGromovHausdorff.exists_isometryEquiv (fun i => M (σ (φ i)))
    (fun i => (g (σ (φ i))).toPseudoMetricSpace.rescale (t i)⁻¹ (inv_pos.mpr (ht i)))
    (fun i => p (σ (φ i))) Y (Euc n) _ _ _ _ y 0 hY hE

end DifferentialGeometry.HarmonicRadius
