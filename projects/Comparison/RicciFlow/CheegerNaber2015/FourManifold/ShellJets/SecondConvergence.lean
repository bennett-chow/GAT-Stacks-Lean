/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.ObservingChart
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Local convergence of the second derivative of functions with controlled Poisson equations. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
local notation "E" => Coordinates n

/-- The second derivatives converge on every compact interior subdisk of the value convergence
domain. The limiting second derivative is the classical derivative of the prescribed function. -/
theorem hessian_convergence_in_moving_charts
    {r m L s : ℝ} (hsr : s ≤ r) {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph E (M i)} (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {f : ∀ i, M i → ℝ} (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f i))
    {V G H A D : ℝ≥0} (hv : ∀ i y, |f i y| ≤ V)
    (hg : ∀ i y, Real.sqrt (normGradSqFun (g i) (f i) y) ≤ G)
    (hh : ∀ i y, Real.sqrt (normSq0S (g i) y 2 (hessTensorAt (g i) (f i) y)) ≤ H)
    (hΔ : ∀ i y, |laplacian (LeviCivita (g i)) (g i) (f i) y| ≤ A)
    (hD : ∀ i y, Real.sqrt (normGradSqFun (g i) (laplacian (LeviCivita (g i)) (g i) (f i)) y)
      ≤ D) {v : E → ℝ} (hc : ∀ K : Set E, IsCompact K → K ⊆ ball 0 s →
        TendstoUniformlyOn (fun i => f i ∘ φ i) v atTop K)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ ball 0 s) :
    TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i ∘ φ i)))
      (fderiv ℝ (fderiv ℝ v)) atTop K := by
  have hfirst := fderiv_convergence_in_moving_charts hsr h hf H.coe_nonneg hg hh hc
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨t,ht,_,B,hB⟩ := exists_local_hessian_of_chart_poisson h hf hv hg hh hΔ hD
    (ball_subset_ball hsr (hKs hx)) (α := 1/2) (by norm_num) (by norm_num)
  obtain ⟨b,hb,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball x (hKs hx)
  let a := min b t
  have ha : 0 < a := lt_min hb ht
  have hbs := (ball_subset_ball (x := x) (min_le_left b t)).trans hsub
  have hbt := (ball_subset_ball (x := x) (min_le_right b t)).trans ball_subset_closedBall
  have hsm i := (h i).chart.contDiffOn_scalar_comp (hf i).contMDiffOn
  have he := (contDiffOn_and_fderiv_convergence_of_interior_holder (c := x) (r := a)
    (α := 1/2) (by norm_num)
    (fun i y hy => (((hsm i).contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball hsr (hbs hy)))).fderiv_right (m := 1) (by simp))
      |>.differentiableAt one_ne_zero)
    (fun K' _ hK' => ⟨B,fun i => (hB i).2.mono (hK'.trans hbt)⟩)
    (fun K' hK' hK'' => hfirst K' hK' (hK''.trans hbs))).2
  exact ⟨closedBall x (a/2),mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos ha)),
    Metric.tendstoUniformlyOn_iff.mp (he _ (isCompact_closedBall ..)
      (closedBall_subset_ball (half_lt_self ha))) ε hε⟩

end DifferentialGeometry.HarmonicRadius
