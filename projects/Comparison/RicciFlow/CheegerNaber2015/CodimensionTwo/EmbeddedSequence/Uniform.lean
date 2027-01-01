import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedSequence.Selection
import RicciFlow.CheegerNaber2015.CodimensionTwo.DiskEstimates.Interior

/-! Uniform convergence of the actual harmonic tuple on an interior disk. -/
noncomputable section
open Manifold Metric Filter Set
open scoped ContDiff Manifold Topology NNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞} {σ : ℕ → ℕ}
  {w : ∀ i, Fin n → M (σ i) → ℝ} {v : ℕ → Fin n → Euc n → ℝ}

theorem IsDiskReplacementSequence.interior_gradient (H : IsDiskReplacementSequence g Φ σ w v)
    (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) :
    ∃ A ≥ (0 : ℝ), ∀ i j, ∀ z ∈ closedBall (0 : Euc n) (5 / 4),
      Real.sqrt (normGradSqFun (g (σ i)) (w i j) (Φ (σ i) z)) ≤ A := by
  refine ⟨Real.sqrt (4 * chengYauEnergyConstant n * ((1 / 1000 : ℝ)⁻¹ ^ 2 + 1) *
    (131 / 100 : ℝ)^2),Real.sqrt_nonneg _,fun i j z hz => ?_⟩
  apply embedded_disk_gradient_bound (hg _) (s := 129 / 100) (b := 1 / 1000)
    (A := 131 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ((ball_subset_ball (by norm_num)).trans (H.source i))
    (H.elliptic i) ((H.smooth i j).mono (image_mono (ball_subset_ball (by norm_num))))
    _ _ (hRic _) hz
  · rintro _ ⟨x,hx,rfl⟩
    rw [H.agrees i j x (ball_subset_closedBall hx)]
    exact H.bound i j x (closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hx))
  · rintro _ ⟨x,hx,rfl⟩
    exact H.harmonic i j x (ball_subset_closedBall hx)

theorem IsDiskReplacementSequence.uniform (H : IsDiskReplacementSequence g Φ σ w v)
    (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (j : Fin n) :
    TendstoUniformlyOn (fun i => w i j ∘ Φ (σ i)) (fun z => z j) atTop
      (closedBall (0 : Euc n) (6 / 5)) := by
  obtain ⟨A,hA,hG⟩ := H.interior_gradient hg hRic
  have hLip i := embedded_disk_lipschitzOn_of_gradient hA (by norm_num)
    ((ball_subset_ball (by norm_num)).trans (H.source i)) (H.elliptic i)
    ((H.smooth i j).mono (image_mono (ball_subset_ball (by norm_num))))
    (fun z hz => hG i j z (ball_subset_closedBall hz))
  have hL (i : ℕ) : LipschitzOnWith ((A * (101 / 100)).toNNReal + 1)
      (fun z : Euc n => v i j z - z j) (ball 0 (5 / 4)) := by
    have hp : LipschitzWith 1 (fun z : Euc n => z j) :=
      LipschitzWith.mk_one fun x y => PiLp.dist_apply_le x y j
    have he (x : Euc n) (hx : x ∈ ball 0 (5 / 4 : ℝ)) :=
      H.agrees i j x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))
    intro x hx y hy
    change edist (v i j x - x j) (v i j y - y j) ≤ _
    rw [← he x hx, ← he y hy]
    exact ((hLip i).sub hp.lipschitzOnWith) hx hy
  have hU := uniform_on_closedBall_of_lipschitzOn_eLpNorm (by norm_num : (6 / 5 : ℝ) < 5 / 4)
    (by norm_num) hL (H.residual j)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε] with i hi
  intro x hx
  rw [Function.comp_apply, H.agrees i j x (closedBall_subset_closedBall (by norm_num) hx)]
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_sub_comm] using hi x hx

end DifferentialGeometry
