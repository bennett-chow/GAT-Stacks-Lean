/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.FamilyEstimate
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.Approximation
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.InteriorConvergence

/-! # Interior classical second derivatives of weak variable-coefficient solutions -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "BC" => BoundedContinuousFunction E ℝ

theorem exists_contDiffOn_two_of_weak_divergence (c : E) {R : ℝ} (hR : 0 < R)
    (a : Fin n → Fin n → BC) (hA : Matrix.PosDef (fun i j => a i j c))
    (hD : ∀ i j, Differentiable ℝ (a i j)) (hL : ∀ i j, ∃ L, LipschitzWith L (a i j))
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    (haH : ∀ i j, ∃ K, HolderWith K α (fderiv ℝ (a i j))) {u f : E → ℝ}
    (hu : ContDiff ℝ 1 u) (huS : HasCompactSupport u) {V K M : ℝ≥0}
    (huD : HolderWith V α (fderiv ℝ u)) (hf : Continuous f) (hfH : HolderWith K α f)
    (hfB : ∀ x, ‖f x‖ ≤ M) (hw : HasFrameDivergence b (ball c R)
      (fun i x => ∑ j, a i j x * fderiv ℝ u x (b j)) f) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ContDiffOn ℝ 2 u (ball c ρ) ∧
      ∃ C, HolderOnWith C α (fderiv ℝ (fderiv ℝ u)) (ball c ρ) := by
  let e (s : ℕ) := min (R / 4) (1 / ((s : ℝ) + 1))
  have he s : 0 < e s := lt_min (by positivity) (by positivity)
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa only [min_eq_right (by linarith : 0 ≤ R / 4)] using
      (tendsto_const_nhds (x := R / 4)).min tendsto_one_div_add_atTop_nhds_zero_nat
  let p s : {ε : ℝ // 0 < ε} := ⟨e s, he s⟩
  let η s := scaledKernel n (e s)
  let U s := kernelAverage (η s) u
  let F s := mollifiedSource b (fun i j => (a i j : E → ℝ)) u f (p s)
  have hη s := scaledKernel_smooth (n := n) (e s)
  have hcη s := scaledKernel_compact (n := n) (he s)
  have hs s : ContDiff ℝ ∞ (U s) := contDiff_kernelAverage (hη s) (hcη s) hu.continuous
  have hc s : HasCompactSupport (U s) := hasCompactSupport_kernelAverage (hcη s) huS
  have hDU s : fderiv ℝ (U s) = kernelAverage (η s) (fderiv ℝ u) :=
    funext (fderiv_kernelAverage (hη s).continuous hu huS)
  obtain ⟨Mu, Ku, hMu, hKu⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    hu huS hα'.le
  obtain ⟨Md, hMd⟩ := (huS.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv one_ne_zero)
  have hMd' x : ‖fderiv ℝ u x‖ ≤ Real.toNNReal Md := (hMd x).trans (Real.le_coe_toNNReal _)
  have huf := uniformHolderBound_mollification hu.continuous hKu hMu
  have hdu := uniformHolderBound_mollification (hu.continuous_fderiv one_ne_zero) huD hMd'
  have hf' := uniformHolderBound_mollifiedSource b hD haH hL hu huD hMd' hf hfH hfB
  have hsel {G : Type} [NormedAddCommGroup G] {v : {ε : ℝ // 0 < ε} → E → G}
      (H : UniformHolderBound α v) : UniformHolderBound α (fun s => v (p s)) := by
    obtain ⟨m, k, hm, hk⟩ := H
    exact ⟨m, k, fun s => hm (p s), fun s => hk (p s)⟩
  have hdu' : UniformHolderBound α (fun s => fderiv ℝ (U s)) := by
    simp only [hDU]
    exact hsel hdu
  obtain ⟨ρ, hρ, hρR, C, hC⟩ := exists_uniform_holderOnWith_hessian_of_smooth_equation
    c (by linarith : 0 < R / 2) a hA (fun i j => (hL i j).imp fun _ l => l.lipschitzOnWith)
    hα hα' hs hc (hsel huf) hdu' (hsel hf') (by
      intro s x hx
      apply hw.mollified_operator (fun i j => (a i j).continuous) hu huS hf (hη s) (hcη s)
      intro y hy
      have hdist : dist y x ≤ e s := by
        have hb := mem_closedBall_zero_iff.mp (scaledKernel_tsupport (he s) hy)
        simpa only [← dist_eq_norm, dist_comm x y] using hb
      apply mem_ball.mpr
      have hh := dist_triangle y x c
      have hrad : e s ≤ R / 4 := min_le_left ..
      linarith [mem_ball.mp hx])
  have hconv : TendstoUniformly (fun s => fderiv ℝ (U s)) (fderiv ℝ u) atTop := by
    simp only [hDU]
    exact tendstoUniformly_scaledKernel_average hα (hu.continuous_fderiv one_ne_zero) huD he he0
  obtain ⟨hDreg, hlim⟩ := contDiffOn_and_fderiv_convergence_of_interior_holder
    (c := c) (r := ρ) (f := fun s => fderiv ℝ (U s)) hα
    (fun s x _ => ((hs s).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
    (fun K _ hKU => ⟨C, fun s => (hC s).mono (hKU.trans ball_subset_closedBall)⟩)
    (fun K _ _ => hconv.tendstoUniformlyOn (s := K))
  refine ⟨ρ, hρ, by linarith, (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mpr
    ⟨(hu.differentiable one_ne_zero).differentiableOn, by simp, hDreg⟩, C, ?_⟩
  rw [holderOnWith_iff_dist_bound_real]
  intro x hx y hy
  have hpoint z (hz : z ∈ ball c ρ) := (hlim {z} isCompact_singleton
    (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
  exact le_of_tendsto_of_tendsto' ((hpoint x hx).dist (hpoint y hy)) tendsto_const_nhds
    (fun s => (hC s).dist_le (ball_subset_closedBall hx) (ball_subset_closedBall hy))

end DifferentialGeometry.HarmonicRadius
