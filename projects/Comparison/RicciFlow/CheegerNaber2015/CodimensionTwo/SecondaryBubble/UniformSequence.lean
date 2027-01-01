import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.Unrestricted

/-! The harmonic-radius obstruction can always be reduced to a uniformly regular Euclidean limit. -/
noncomputable section
open Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- At any preassigned observation radius either the primary sequence already has
uniform harmonic charts or an actual secondary blowup does. Both cases keep the
complete original manifolds up to homothety, and the center harmonic radius is one. -/
theorem IsEuclideanUnitHarmonicRadiusLimit.exists_uniform_rescaled_subsequence
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)
    (H : IsEuclideanUnitHarmonicRadiusLimit g p) (R : ℝ) :
    ∃ (σ : ℕ → ℕ) (G : ∀ i, SmoothRiemannianMetric (𝓡 n) (M (σ i))) (x : ∀ i, M (σ i)),
      StrictMono σ ∧ (∀ i, ∃ (c : ℝ) (hc : 0 < c), G i = scaleMetric c hc (g (σ i))) ∧
      IsEuclideanUnitHarmonicRadiusLimit G x ∧ HasUniformEllipticHarmonicChartsOnBall G x R := by
  by_cases h : HasUniformEllipticHarmonicChartsOnBall g p R
  · refine ⟨id, g, p, strictMono_id, fun i => ⟨1, zero_lt_one, ?_⟩, H, h⟩
    exact SmoothRiemannianMetric.ext_inner fun z v w => by simp [scaleMetric_inner]
  obtain ⟨σ, q, a, hσ, ha, hq, hw⟩ := exists_shrinking_harmonic_radii_of_not_uniform M g p R h
  obtain ⟨ρ, x, t, ht, hρ, _, _, HS, HC⟩ := (H.subsequence hσ).exists_secondary_of_shrinking_radii
    hn (fun i => M (σ i)) (fun i => g (σ i)) (fun i => p (σ i)) q hq ha hw
  let G (i : ℕ) := scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g (σ (ρ i)))
  exact ⟨σ ∘ ρ, G, x, hσ.comp hρ, fun i => ⟨_, _, rfl⟩, HS, 1 / 2, by norm_num, by norm_num, HC R⟩

end DifferentialGeometry
