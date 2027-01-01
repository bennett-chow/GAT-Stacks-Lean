import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.JetModulus
import DifferentialGeometry.Analysis.Schauder.Holder.LocalDerivativeLimit

/-! Convergence of both scalar derivatives at the centers of moving harmonic charts. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Analysis.Schauder
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
local notation "E" => Coordinates n

theorem tendsto_two_jets_of_harmonic (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    (f : ∀ i, M i → ℝ) (hf : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (f i) (φ i '' ball 0 r))
    (hh : ∀ i, ∀ x ∈ φ i '' ball 0 r, laplacian (LeviCivita (g i)) (g i) (f i) x = 0) {V A : ℝ}
    (hv : ∀ i, ∀ x ∈ ball 0 r, |f i (φ i x)| ≤ V)
    (hg : ∀ i, ∀ x ∈ ball 0 r, Real.sqrt (normGradSqFun (g i) (f i) (φ i x)) ≤ A)
    {u : E → ℝ} {d : ℝ} (hd : 0 < d)
    (hu : TendstoUniformlyOn (fun i => f i ∘ φ i) u atTop (ball 0 d)) :
    Tendsto (fun i => fderiv ℝ (f i ∘ φ i) 0) atTop (𝓝 (fderiv ℝ u 0)) ∧
      Tendsto (fun i => fderiv ℝ (fderiv ℝ (f i ∘ φ i)) 0) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ u) 0)) := by
  let α : ℝ≥0 := 1/2
  have hα : 0 < α := by norm_num [α]
  have hα' : α < 1 := by norm_num [α]
  obtain ⟨t,ht,htr,B,hB⟩ := exists_local_hessian_holderBound_of_harmonic h f hf hh hv hg hα hα'
  let c := min t d / 4
  have hc : 0 < c := div_pos (lt_min ht hd) (by norm_num)
  have h₁ : 3*c < t := by dsimp [c]; linarith [min_le_left t d, lt_min ht hd]
  have h₂ : 3*c < d := by dsimp [c]; linarith [min_le_right t d, lt_min ht hd]
  have hs i := (h i).chart.contDiffOn_scalar_comp (hf i)
  let K := closedBall (0 : E) (3*c)
  obtain ⟨_,C,_,hC⟩ := uniformHolderBound_harmonic_differential h f hf hh hv hg hα hα'
    (isCompact_closedBall (0 : E) (3*c)) (closedBall_subset_ball (h₁.trans htr))
  have hF : TendstoUniformlyOn (fun i => fderiv ℝ (f i ∘ φ i)) (fderiv ℝ u) atTop
      (ball 0 (2*c)) := by
    apply tendstoUniformlyOn_fderiv_ball_of_holderOnWith (by linarith : 2*c < 3*c) hα
    · intro i x hx
      exact ((hs i).contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (h₁.trans htr).le hx)))
        |>.differentiableAt (by simp)
    · intro i x hx y hy
      exact hC i (⟨x,ball_subset_closedBall hx⟩ : K) ⟨y,ball_subset_closedBall hy⟩
    · exact hu.mono (ball_subset_ball h₂.le)
  refine ⟨hF.tendsto_at (mem_ball_self (by positivity)), ?_⟩
  refine (tendstoUniformlyOn_fderiv_ball_of_holderOnWith (C := B) (by linarith : c < 2*c) hα
    (f := fun i => fderiv ℝ (f i ∘ φ i)) (u := fderiv ℝ u) ?_ ?_ hF).tendsto_at
    (mem_ball_self hc)
  · intro i x hx
    have hx' := ball_subset_ball (show 2*c ≤ r by linarith) hx
    exact (((hs i).contDiffAt (isOpen_ball.mem_nhds hx')).fderiv_right (m := 1) (by simp))
      |>.differentiableAt one_ne_zero
  · intro i
    exact (hB i).2.mono ((ball_subset_ball (show 2*c ≤ t by linarith)).trans ball_subset_closedBall)

end DifferentialGeometry.HarmonicRadius
