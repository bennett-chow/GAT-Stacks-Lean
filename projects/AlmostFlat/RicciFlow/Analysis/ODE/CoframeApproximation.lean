/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.CoframeRadial
import RicciFlow.Analysis.ODE.LinearControlLimit
import RicciFlow.Analysis.ODE.CoframeRadialEstimate
import RicciFlow.Analysis.Calculus.CoframeLimit

/-! # Actual local development from smooth approximations

A smooth local Maurer–Cartan coframe, with its actual local inverse, is a
sufficient target. Common coefficient bounds choose the source radius before
the approximating family. No global Lie group or supplied limiting derivative
is used. Constructing the approximations from weak equations is separate.
-/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
private local instance : CompleteSpace Q := FiniteDimensional.complete ℝ Q

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
private theorem endpoint_residual (theta : Q → Q →L[ℝ] E)
    (γ : ℝ × P → Q) (omega : P → P →L[ℝ] E) (x : P)
    (hg : DifferentiableAt ℝ γ (1, x)) :
    ((theta (γ (1, x))).comp (fderiv ℝ γ (1, x))).comp
      (ContinuousLinearMap.inr ℝ ℝ P) - (1 : ℝ) • omega ((1 : ℝ) • x) =
      (theta (γ (1, x))).comp (fderiv ℝ (fun y => γ (1, y)) x) - omega x := by
  have hs : HasFDerivAt (fun y : P => ((1 : ℝ), y))
      (ContinuousLinearMap.inr ℝ ℝ P) x :=
    (hasFDerivAt_const (1 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hd : fderiv ℝ (fun y => γ (1, y)) x =
      (fderiv ℝ γ (1, x)).comp (ContinuousLinearMap.inr ℝ ℝ P) := by
    simpa only [Function.comp_def] using (hg.hasFDerivAt.comp x hs).fderiv
  rw [hd]
  simp only [one_smul, ContinuousLinearMap.comp_assoc]

/-- Smooth approximations with uniformly vanishing actual Maurer–Cartan defect
produce a normalized genuine C1 local development into the given local target.
The radius is chosen before the approximating forms and their defects. -/
theorem exists_uniform_radius_development_of_approximation
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (A : Q → E →L[ℝ] Q) (hA : ContDiff ℝ ∞ A)
    (B : E →L[ℝ] E →L[ℝ] E) (hskew : ∀ a b, B a b = -B b a)
    (z₀ : Q) {ρ : ℝ} (hρ : 0 < ρ)
    (hinverse : ∀ z ∈ closedBall z₀ ρ,
      (theta z).comp (A z) = ContinuousLinearMap.id ℝ E ∧
        (A z).comp (theta z) = ContinuousLinearMap.id ℝ Q)
    (hMC : ∀ z ∈ closedBall z₀ ρ, ∀ u v : Q,
      fderiv ℝ theta z u v - fderiv ℝ theta z v u + B (theta z u) (theta z v) = 0)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ r > 0, 2 * r ≤ R ∧ ∀ (omega : P → P →L[ℝ] E)
      (a : ℕ → P → P →L[ℝ] E) (ε : ℕ → ℝ),
      (∀ n, ContDiff ℝ ∞ (a n)) →
      (∀ n, ∀ x ∈ ball (0 : P) R, ‖a n x‖ ≤ M) →
      TendstoUniformlyOn a omega atTop (ball (0 : P) R) →
      (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) →
      (∀ n, ∀ x ∈ ball (0 : P) R, ∀ v w : P,
        ‖radialDefect B (a n) x v w‖ ≤ ε n * ‖v‖ * ‖w‖) →
      ∃ f : P → Q, ContDiffOn ℝ 1 f (ball (0 : P) r) ∧ f 0 = z₀ ∧
        MapsTo f (ball (0 : P) r) (closedBall z₀ ρ) ∧
        ∀ x ∈ ball (0 : P) r, (theta (f x)).comp (fderiv ℝ f x) = omega x := by
  obtain ⟨r, hr, hrR, hsolve⟩ := exists_uniform_radial_solution
    (P := P) theta A hA z₀ hρ (fun z hz => (hinverse z hz).1) hR hM
  refine ⟨r, hr, hrR, ?_⟩
  intro omega a ε ha habound haconv hε hεconv hdefect
  choose γ hγ hzero hode htime hstay using fun n => hsolve (a n) (ha n) (habound n)
  let b : ℕ → ℝ × P → E := fun n q => a n (q.1 • q.2) q.2
  have hxnorm (x : P) (hx : x ∈ ball (0 : P) r) : ‖x‖ < r := by
    simpa only [mem_ball, dist_zero_right] using hx
  have hrR' : r ≤ R := by linarith
  have hray (x : P) (hx : x ∈ ball (0 : P) r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • x ∈ ball (0 : P) R := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt ((hxnorm x hx).trans_le hrR')
  have hinterval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb (n : ℕ) (q : ℝ × P) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : P) r) :
      ‖b n q‖ ≤ M * r :=
    ((a n (q.1 • q.2)).le_opNorm q.2).trans
      (mul_le_mul (habound n _ (hray q.2 hq.2 q.1 hq.1)) (hxnorm q.2 hq.2).le
        (norm_nonneg q.2) hM)
  have hbcauchy : UniformCauchySeqOn b atTop (Icc (0 : ℝ) 1 ×ˢ ball (0 : P) r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro δ hδ
    have hdiv : 0 < δ / (r + 1) := div_pos hδ (by positivity)
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp haconv.uniformCauchySeqOn
      (δ / (r + 1)) hdiv
    refine ⟨N, fun m hm n hn q hq => ?_⟩
    rw [dist_eq_norm]
    change ‖(a m (q.1 • q.2) - a n (q.1 • q.2)) q.2‖ < δ
    calc
      _ ≤ ‖a m (q.1 • q.2) - a n (q.1 • q.2)‖ * ‖q.2‖ :=
        (a m (q.1 • q.2) - a n (q.1 • q.2)).le_opNorm _
      _ ≤ (δ / (r + 1)) * r := mul_le_mul
        (by simpa only [dist_eq_norm] using (hN m hm n hn _ (hray q.2 hq.2 q.1 hq.1)).le)
        (hxnorm q.2 hq.2).le (norm_nonneg q.2) hdiv.le
      _ < (δ / (r + 1)) * (r + 1) := mul_lt_mul_of_pos_left (by linarith) hdiv
      _ = δ := div_mul_cancel₀ δ (by positivity)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn
    (hA.continuous_fderiv (by simp)).continuousOn
  let C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
  let D : ℝ≥0 := ⟨max D₀ 0, le_max_right _ _⟩
  obtain ⟨u, hu, huK, -⟩ := ParametricODE.exists_uniform_limit_of_linear_control_odes
    A (hA.differentiable (by simp)) z₀ ρ C D ⟨M * r, mul_nonneg hM hr.le⟩
    (fun z hz => (hC₀ z hz).trans (le_max_left _ _))
    (fun z hz => (hD₀ z hz).trans (le_max_left _ _)) γ b (ball (0 : P) r) z₀
    (fun n x hx t ht => hode n x hx t (hinterval t ht))
    (fun n x hx t _ => hstay n x hx t) hzero hb hbcauchy
  let fₙ : ℕ → P → Q := fun n x => γ n (1, x)
  have hfn (n : ℕ) : ContDiffOn ℝ ∞ (fₙ n) (ball (0 : P) r) :=
    (hγ n).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨by norm_num, hx⟩)
  have huend : TendstoUniformlyOn fₙ (fun x => u (1, x)) atTop (ball (0 : P) r) := by
    simpa only [Function.comp_def, show (fun x : P => ((1 : ℝ), x)) ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ ball (0 : P) r) = ball (0 : P) r from by ext; simp]
      using hu.comp (fun x : P => ((1 : ℝ), x))
  let S : Set (ℝ × P) := Ioo (-2 : ℝ) 2 ×ˢ ball (0 : P) r
  have hres (n : ℕ) (x : P) (hx : x ∈ ball (0 : P) r) :
      ‖(theta (fₙ n x)).comp (fderiv ℝ (fₙ n) x) - a n x‖ ≤
      gronwallBound 0 (‖B‖ * (M * r)) (ε n * r) 1 := by
    rw [← endpoint_residual theta (γ n) (a n) x
      ((hγ n).contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
        ⟨by norm_num, hx⟩) |>.differentiableAt (by simp))]
    apply norm_radialResidualMap_le_gronwallBound theta htheta B hskew hMC
      (γ n) (a n) (ha n) (S := S) (isOpen_Ioo.prod isOpen_ball) (hγ n)
      (fun q hq => hstay n q.2 hq.2 q.1)
      (fun q hq => htime n q.2 hq.2 q.1 hq.1) isOpen_ball z₀ (hzero n) hx
      (fun t ht => ⟨hinterval t ht, hx⟩) (mul_nonneg hM hr.le) (mul_nonneg (hε n) hr.le)
      (fun t ht => hb n (t, x) ⟨ht, hx⟩) ?_ (by simp)
    intro t ht v
    calc
      _ ≤ ε n * ‖v‖ * ‖x‖ := hdefect n _ (hray x hx t ht) v x
      _ ≤ ε n * ‖v‖ * r := mul_le_mul_of_nonneg_left (hxnorm x hx).le
        (mul_nonneg (hε n) (norm_nonneg v))
      _ = ε n * r * ‖v‖ := by ring
  have hresconv : Tendsto (fun n => gronwallBound 0 (‖B‖ * (M * r)) (ε n * r) 1)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, gronwallBound_ε0_δ0] using
      (gronwallBound_continuous_ε 0 (‖B‖ * (M * r)) 1).continuousAt.tendsto.comp
        (hεconv.mul_const r)
  have hAconv : TendstoUniformlyOn
      (fun n x => (theta (fₙ n x)).comp (fderiv ℝ (fₙ n) x)) omega atTop
        (ball (0 : P) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [hresconv (gt_mem_nhds (half_pos hδ)),
      Metric.tendstoUniformlyOn_iff.mp haconv (δ / 2) (half_pos hδ)] with n hn hn'
    intro x hx
    have hxR : x ∈ ball (0 : P) R := ball_subset_ball hrR' hx
    have he : dist (a n x) ((theta (fₙ n x)).comp (fderiv ℝ (fₙ n) x)) < δ / 2 := by
      rw [dist_comm, dist_eq_norm]
      exact (hres n x hx).trans_lt hn
    calc
      _ ≤ dist (omega x) (a n x) +
          dist (a n x) ((theta (fₙ n x)).comp (fderiv ℝ (fₙ n) x)) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hn' x hxR) he
      _ = δ := by ring
  have homega : ContinuousOn omega (ball (0 : P) r) :=
    (haconv.continuousOn (Eventually.frequently
      (Eventually.of_forall fun n => (ha n).continuous.continuousOn))).mono (ball_subset_ball hrR')
  obtain ⟨hf, hdf⟩ := development_of_locally_uniform_limit theta A hA.continuous hinverse
    isOpen_ball (fun n => (hfn n).differentiableOn (by simp))
    (fun n x hx => hstay n x hx 1) (fun x hx => huK (1, x) ⟨by simp, hx⟩)
    huend.tendstoLocallyUniformlyOn hAconv.tendstoLocallyUniformlyOn homega
  have hzmem : (0 : P) ∈ ball (0 : P) r := mem_ball_self hr
  have hγzero (n : ℕ) : γ n (1, 0) = z₀ := by
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun s => γ n (s, (0 : P))) 0 t := by
      simpa only [smul_zero, map_zero] using hode n 0 hzmem t (hinterval t ht)
    have he := constant_of_has_deriv_right_zero
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt (s := Ici t)) 1 (by simp)
    exact he.trans (hzero n 0 hzmem)
  have hbase : u (1, 0) = z₀ := tendsto_nhds_unique
    (hu.tendsto_at (by exact ⟨by simp, hzmem⟩))
    (by simpa only [hγzero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => z₀) atTop (𝓝 z₀)))
  exact ⟨(fun x => u (1, x)), hf, hbase, (fun x hx => huK (1, x) ⟨by simp, hx⟩), hdf⟩

end LocalCoframe
