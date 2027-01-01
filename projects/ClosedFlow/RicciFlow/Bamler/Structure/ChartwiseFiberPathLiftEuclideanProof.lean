/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartwiseFiberPathLiftInverseProof

/-! # Child (i-1) of the chartwise fiber path lift: the uniform Euclidean lift

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
(`Lem_conv_P_star`); Bamler II, arXiv:2008.09298v2, Theorem 9.31. Lemma for 7a-4 (the fiber
lift).

Proof of the named child `UniformEuclideanLevelLiftStatement`
(`ChartwiseFiberPathLiftChildren.lean`), following its docstring route.

* `uell_local_inverse` (`ChartwiseFiberPathLiftInverseProof.lean`): a smooth map `H` with
  `‖DH - 1‖ ≤ 1/2` on `B(z₀, ε)` is `2`-anti-Lipschitz there, covers `B̄(H z₀, ε/4)`, and
  `invFunOn H (B(z₀, ε))` is smooth on that ball with derivative of norm at most `2`.
* `uniformEuclideanLevelLift`: with `A = Dg(z₀)`, a right inverse `B`, `P = 1 - BA`, the maps
  `Hₙ = B Gₙ + P` satisfy the hypotheses of `uell_local_inverse` uniformly for large `n`; the
  lift is `σₙ(t) = Hₙ⁻¹(P pₙ + s(t) P(y₁ - y₀))` with the flat step `s`.
* `chartwiseFiberPathLift`: the frozen `ChartwiseFiberPathLiftStatement`, with no open child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Function
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (i-1), proved** (`UniformEuclideanLevelLiftStatement`). See the module docstring. -/
theorem uniformEuclideanLevelLift : UniformEuclideanLevelLiftStatement := by
  intro d k O z₀ r hO hr hrO G hGs g hgs hcv hg0 hsurj
  -- the `C⁰` and `C¹` convergence, read off
  have hC0 : ∀ a, ∀ y ∈ closedBall z₀ r, Tendsto (fun n => G n a y) atTop (𝓝 (g a y)) := by
    intro a y hy
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k0, hk0⟩ := hcv a (δ / 2) (by positivity)
    refine ⟨k0, fun n hn => ?_⟩
    have h1 := hk0 n hn 0 (Nat.zero_le _) y hy
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h1
    rw [dist_eq_norm]
    linarith
  have hC1 : ∀ η > 0, ∀ᶠ n in atTop, ∀ a, ∀ z ∈ closedBall z₀ r,
      ‖fderiv ℝ (G n a) z - fderiv ℝ (g a) z‖ ≤ η := by
    intro η hη
    have h1 : ∀ a, ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ r,
        mapDerivNorm 1 (G n a) (g a) z ≤ η := by
      intro a
      obtain ⟨k0, hk0⟩ := hcv a η hη
      exact eventually_atTop.2 ⟨k0, fun n hn z hz => hk0 n hn 1 le_rfl z hz⟩
    filter_upwards [eventually_all.2 h1, hGs] with n hn hsm a z hz
    have hzO : O ∈ 𝓝 z := hO.mem_nhds (hrO hz)
    have hdG : DifferentiableAt ℝ (G n a) z :=
      ((hsm a).contDiffAt hzO).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ (g a) z := ((hgs a).contDiffAt hzO).differentiableAt (by simp)
    have h2 := hn a z hz
    simp only [mapDerivNorm, norm_iteratedFDeriv_one] at h2
    have h3 : (fun y => G n a y - g a y) = G n a - g a := rfl
    rwa [h3, fderiv_sub hdG hdg] at h2
  -- the linear algebra
  set A : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun a => fderiv ℝ (g a) z₀ with hA
  have hAs : A.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ?_
    obtain ⟨w, hw⟩ := hsurj v
    exact ⟨w, funext fun a => hw a⟩
  obtain ⟨B, hB⟩ := A.exists_rightInverse_of_surjective hAs
  have hAB : ∀ v, A (B v) = v := fun v => by
    have h1 := congrArg (fun T => T v) hB
    simpa using h1
  set P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ _ - B.comp A with hP
  have hAP : ∀ z, A (P z) = 0 := fun z => by simp [hP, hAB]
  set H : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n z => B (fun a => G n a z) + P z with hH
  -- the radius `ε`
  set η : ℝ := 1 / (4 * (‖B‖ + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η * (4 * (‖B‖ + 1)) = 1 := one_div_mul_cancel (by positivity)
  have hz₀O : O ∈ 𝓝 z₀ := hO.mem_nhds (hrO (mem_closedBall_self hr.le))
  have hcont : ∀ a, ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ (g a) z - fderiv ℝ (g a) z₀‖ < η := by
    intro a
    have hc := ((hgs a).continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt hz₀O
    filter_upwards [hc.eventually (ball_mem_nhds _ hη)] with z hz
    rwa [dist_eq_norm] at hz
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hcont)
  set ε : ℝ := min ε₀ r with hεdef
  have hε : 0 < ε := lt_min hε₀ hr
  have hεr : ball z₀ ε ⊆ closedBall z₀ r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _))
  have hεε₀ : ball z₀ ε ⊆ ball z₀ ε₀ := ball_subset_ball (min_le_left _ _)
  -- the uniform local inverse of `Hₙ`
  have hinv : ∀ n, (∀ a, ContDiffOn ℝ ∞ (G n a) O) → (∀ a, ∀ z ∈ closedBall z₀ r,
      ‖fderiv ℝ (G n a) z - fderiv ℝ (g a) z‖ ≤ η) →
      (∀ x ∈ ball z₀ ε, ∀ y ∈ ball z₀ ε, ‖x - y‖ ≤ 2 * ‖H n x - H n y‖) ∧
      closedBall (H n z₀) (ε / 4) ⊆ H n '' ball z₀ ε ∧
      ∀ w ∈ closedBall (H n z₀) (ε / 4), ContDiffAt ℝ ∞ (invFunOn (H n) (ball z₀ ε)) w ∧
        ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
          HasFDerivAt (invFunOn (H n) (ball z₀ ε)) L w ∧ ∀ v, ‖L v‖ ≤ 2 * ‖v‖ := by
    intro n hsm hcl
    refine uell_local_inverse hε
      (D := fun x => B.comp (ContinuousLinearMap.pi fun a => fderiv ℝ (G n a) x) + P) ?_ ?_ ?_
    · intro x hx
      have hxO : O ∈ 𝓝 x := hO.mem_nhds (hrO (hεr hx))
      have hpi : HasFDerivAt (fun z a => G n a z)
          (ContinuousLinearMap.pi fun a => fderiv ℝ (G n a) x) x :=
        hasFDerivAt_pi.2 fun a =>
          (((hsm a).contDiffAt hxO).differentiableAt (by simp)).hasFDerivAt
      exact (B.hasFDerivAt.comp x hpi).add P.hasFDerivAt
    · intro x hx
      have hxO : O ∈ 𝓝 x := hO.mem_nhds (hrO (hεr hx))
      have hpi : ContDiffAt ℝ ∞ (fun z a => G n a z) x :=
        contDiffAt_pi.2 fun a => (hsm a).contDiffAt hxO
      exact (B.contDiff.contDiffAt.comp x hpi).add P.contDiff.contDiffAt
    · intro x hx
      set Y : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin k → ℝ) :=
        ContinuousLinearMap.pi fun a => fderiv ℝ (G n a) x - fderiv ℝ (g a) z₀ with hY
      have hpt : B.comp (ContinuousLinearMap.pi fun a => fderiv ℝ (G n a) x) + P -
          ContinuousLinearMap.id ℝ _ = B.comp Y := by
        refine ContinuousLinearMap.ext fun v => ?_
        have h1 : Y v = (ContinuousLinearMap.pi fun a => fderiv ℝ (G n a) x) v - A v := by
          funext a
          simp [hY, hA]
        rw [ContinuousLinearMap.comp_apply B Y, h1, map_sub]
        simp [hP]
        abel
      have hYn : ‖Y‖ ≤ 2 * η := by
        refine ContinuousLinearMap.norm_pi_le_of_le (fun a => ?_) (by positivity)
        calc ‖fderiv ℝ (G n a) x - fderiv ℝ (g a) z₀‖
            ≤ ‖fderiv ℝ (G n a) x - fderiv ℝ (g a) x‖ +
              ‖fderiv ℝ (g a) x - fderiv ℝ (g a) z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ η + η := add_le_add (hcl a x (hεr hx)) (hball x (hεε₀ hx) a).le
          _ = 2 * η := by ring
      change ‖B.comp (ContinuousLinearMap.pi fun a => fderiv ℝ (G n a) x) + P -
          ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2
      rw [hpt]
      calc ‖B.comp Y‖ ≤ ‖B‖ * ‖Y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖B‖ * (2 * η) := mul_le_mul_of_nonneg_left hYn (norm_nonneg _)
        _ ≤ 1 / 2 := by nlinarith [norm_nonneg B]
  -- the radius `ρ` and the speed bound `Λ`
  obtain ⟨M, hM⟩ := uell_step_deriv_bound
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set ρ : ℝ := ε / (32 * (‖P‖ + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ * (32 * (‖P‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hρε : 4 * (‖P‖ * ρ) ≤ ε / 8 := by nlinarith [norm_nonneg P]
  have h2ρ : 2 * ρ < ε := by nlinarith [norm_nonneg P]
  refine ⟨ρ, hρ, 4 * M * ‖P‖ * ρ, fun y₀ hy₀ y₁ hy₁ hgy₁ p hp hp0 => ?_⟩
  have hρS : ball z₀ ρ ⊆ ball z₀ ε := ball_subset_ball (by linarith)
  have hy₁S : y₁ ∈ ball z₀ ε := hρS hy₁
  have hdy : ‖y₁ - y₀‖ ≤ 2 * ρ := by
    rw [← dist_eq_norm]
    have h1 := dist_triangle_right y₁ y₀ z₀
    rw [mem_ball] at hy₀ hy₁
    linarith
  -- the eventual facts
  have hGz₀ : Tendsto (fun n => B (fun a => G n a z₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n a => G n a z₀) atTop (𝓝 (fun a => g a z₀)) :=
      tendsto_pi_nhds.2 fun a => hC0 a z₀ (mem_closedBall_self hr.le)
    have h2 : (fun a => g a z₀) = 0 := funext hg0
    rw [h2] at h1
    have h3 := (B.continuous.tendsto 0).comp h1
    rw [map_zero] at h3
    exact h3
  have hGy₁ : Tendsto (fun n a => G n a y₁) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n a => G n a y₁) atTop (𝓝 (fun a => g a y₁)) :=
      tendsto_pi_nhds.2 fun a => hC0 a y₁ (hεr hy₁S)
    have h2 : (fun a => g a y₁) = 0 := funext hgy₁
    rwa [h2] at h1
  have hev : ∀ᶠ n in atTop, ((∀ a, ContDiffOn ℝ ∞ (G n a) O) ∧ ∀ a, ∀ z ∈ closedBall z₀ r,
      ‖fderiv ℝ (G n a) z - fderiv ℝ (g a) z‖ ≤ η) ∧ ‖B (fun a => G n a z₀)‖ ≤ ε / 8 ∧
      dist (p n) y₀ < ρ ∧ ∀ a, G n a (p n) = 0 := by
    refine (hGs.and (hC1 η hη)).and ((hGz₀.eventually (closedBall_mem_nhds 0
      (by positivity : (0 : ℝ) < ε / 8))).and ((hp.eventually (ball_mem_nhds y₀ hρ)).and hp0))
      |>.mono fun n hn => ⟨hn.1, ?_, hn.2.2.1, hn.2.2.2⟩
    exact mem_closedBall_zero_iff.1 hn.2.1
  -- the curves
  set s : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1) with hsdef
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hs01 : ∀ t, ‖s t‖ ≤ 1 := fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hs0 : s 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hs1 : s 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  set b : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun n t => P (p n) + s t • P (y₁ - y₀) with hbdef
  set σ : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun n t => invFunOn (H n) (ball z₀ ε) (b n t)
    with hσdef
  have key : ∀ n, ((∀ a, ContDiffOn ℝ ∞ (G n a) O) ∧ ∀ a, ∀ z ∈ closedBall z₀ r,
      ‖fderiv ℝ (G n a) z - fderiv ℝ (g a) z‖ ≤ η) ∧ ‖B (fun a => G n a z₀)‖ ≤ ε / 8 ∧
      dist (p n) y₀ < ρ ∧ (∀ a, G n a (p n) = 0) →
      (ContDiff ℝ ∞ (σ n) ∧ (∀ t, σ n t ∈ closedBall z₀ r) ∧
        (∀ t a, G n a (σ n t) = 0) ∧ σ n 0 = p n ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (σ n) t‖ ≤ 4 * M * ‖P‖ * ρ) ∧
        σ n =ᶠ[𝓝 0] (fun _ => p n) ∧ σ n =ᶠ[𝓝 1] (fun _ => σ n 1)) ∧
      ‖σ n 1 - y₁‖ ≤ 2 * (‖P‖ * ‖p n - y₀‖ + ‖B‖ * ‖fun a => G n a y₁‖) := by
    rintro n ⟨⟨hsm, hcl⟩, hBz, hpd, hpz⟩
    obtain ⟨hanti, hcov, hsmooth⟩ := hinv n hsm hcl
    have hpS : p n ∈ ball z₀ ε := by
      rw [mem_ball] at hy₀ ⊢
      have := dist_triangle (p n) y₀ z₀
      linarith
    have hbin : ∀ t, b n t ∈ closedBall (H n z₀) (ε / 4) := by
      intro t
      rw [mem_closedBall, dist_eq_norm]
      have e1 : b n t - H n z₀ = P (p n - z₀) + s t • P (y₁ - y₀) - B (fun a => G n a z₀) := by
        simp only [hbdef, hH, map_sub]
        abel
      have hpz₀ : ‖p n - z₀‖ ≤ 2 * ρ := by
        rw [← dist_eq_norm]
        rw [mem_ball] at hy₀
        have := dist_triangle (p n) y₀ z₀
        linarith
      have h1 : ‖P (p n - z₀)‖ ≤ ‖P‖ * (2 * ρ) :=
        (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hpz₀ (norm_nonneg _))
      have h2 : ‖P (y₁ - y₀)‖ ≤ ‖P‖ * (2 * ρ) :=
        (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdy (norm_nonneg _))
      have h3 : ‖s t • P (y₁ - y₀)‖ ≤ ‖P‖ * (2 * ρ) := by
        rw [norm_smul]
        calc ‖s t‖ * ‖P (y₁ - y₀)‖ ≤ 1 * (‖P‖ * (2 * ρ)) :=
              mul_le_mul (hs01 t) h2 (norm_nonneg _) zero_le_one
          _ = ‖P‖ * (2 * ρ) := one_mul _
      rw [e1]
      calc ‖P (p n - z₀) + s t • P (y₁ - y₀) - B (fun a => G n a z₀)‖
          ≤ ‖P (p n - z₀) + s t • P (y₁ - y₀)‖ + ‖B (fun a => G n a z₀)‖ := norm_sub_le _ _
        _ ≤ ‖P (p n - z₀)‖ + ‖s t • P (y₁ - y₀)‖ + ‖B (fun a => G n a z₀)‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤ ε / 4 := by linarith
    have hex : ∀ t, ∃ x ∈ ball z₀ ε, H n x = b n t := fun t => hcov (hbin t)
    have hσS : ∀ t, σ n t ∈ ball z₀ ε := fun t => invFunOn_mem (hex t)
    have hHσ : ∀ t, H n (σ n t) = b n t := fun t => invFunOn_eq (hex t)
    have hHp : H n (p n) = P (p n) := by
      have h0 : (fun a => G n a (p n)) = 0 := funext hpz
      simp only [hH, h0, map_zero, zero_add]
    have hinvp : invFunOn (H n) (ball z₀ ε) (P (p n)) = p n := by
      have hex' : ∃ x ∈ ball z₀ ε, H n x = P (p n) := ⟨p n, hpS, hHp⟩
      have h1 := hanti _ (invFunOn_mem hex') _ hpS
      rw [invFunOn_eq hex', hHp, sub_self, norm_zero, mul_zero] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    have hb0 : b n 0 = P (p n) := by simp only [hbdef, hs0, zero_smul, add_zero]
    have hb1 : b n 1 = P (p n) + P (y₁ - y₀) := by simp only [hbdef, hs1, one_smul]
    have hbs : ContDiff ℝ ∞ (b n) := contDiff_const.add (hs.smul contDiff_const)
    have hAH : ∀ x, A (H n x) = fun a => G n a x := fun x => by
      simp only [hH, map_add, hAB, hAP, add_zero]
    have hAb : ∀ t, A (b n t) = 0 := fun t => by
      simp only [hbdef, map_add, map_smul, hAP, smul_zero, add_zero]
    refine ⟨⟨contDiff_iff_contDiffAt.2 fun t => (hsmooth _ (hbin t)).1.comp t hbs.contDiffAt,
      fun t => hεr (hσS t), fun t a => ?_, ?_, fun t ht => ?_, ?_, ?_⟩, ?_⟩
    · have h1 := hAH (σ n t)
      rw [hHσ t, hAb t] at h1
      exact (congrFun h1 a).symm
    · change invFunOn (H n) (ball z₀ ε) (b n 0) = p n
      rw [hb0, hinvp]
    · obtain ⟨L, hL, hLn⟩ := (hsmooth _ (hbin t)).2
      have hbd : HasDerivAt (b n) (deriv s t • P (y₁ - y₀)) t :=
        ((hs.differentiable (by simp) t).hasDerivAt.smul_const (P (y₁ - y₀))).const_add
          (P (p n))
      have hσd : HasDerivAt (σ n) (L (deriv s t • P (y₁ - y₀))) t := hL.comp_hasDerivAt t hbd
      rw [hσd.deriv]
      have h1 : ‖deriv s t • P (y₁ - y₀)‖ ≤ M * (‖P‖ * (2 * ρ)) := by
        rw [norm_smul]
        exact mul_le_mul (hM t ht) ((P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hdy (norm_nonneg _))) (norm_nonneg _) hM0
      calc ‖L (deriv s t • P (y₁ - y₀))‖ ≤ 2 * ‖deriv s t • P (y₁ - y₀)‖ := hLn _
        _ ≤ 2 * (M * (‖P‖ * (2 * ρ))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 4 * M * ‖P‖ * ρ := by ring
    · filter_upwards [levelPath_step_eventually_zero] with t ht
      have hbt : b n t = P (p n) := by
        change P (p n) + Real.smoothTransition (3 * t - 1) • P (y₁ - y₀) = P (p n)
        rw [ht, zero_smul, add_zero]
      change invFunOn (H n) (ball z₀ ε) (b n t) = p n
      rw [hbt, hinvp]
    · filter_upwards [levelPath_step_eventually_one] with t ht
      have hbt : b n t = b n 1 := by
        rw [hb1]
        change P (p n) + Real.smoothTransition (3 * t - 1) • P (y₁ - y₀) = _
        rw [ht, one_smul]
      change invFunOn (H n) (ball z₀ ε) (b n t) = invFunOn (H n) (ball z₀ ε) (b n 1)
      rw [hbt]
    · have h1 := hanti _ (hσS 1) _ hy₁S
      have e1 : H n (σ n 1) - H n y₁ = P (p n - y₀) - B (fun a => G n a y₁) := by
        rw [hHσ 1, hb1]
        simp only [hH, map_sub]
        abel
      rw [e1] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (P.le_opNorm _) (B.le_opNorm _))) (by norm_num))
  refine ⟨σ, ?_, hev.mono fun n hn => (key n hn).1⟩
  -- the endpoint
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpy : Tendsto (fun n => ‖p n - y₀‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hp
  have hlim : Tendsto (fun n => 2 * (‖P‖ * ‖p n - y₀‖ + ‖B‖ * ‖fun a => G n a y₁‖)) atTop
      (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := ‖P‖)).mul hpy).add
      ((tendsto_const_nhds (x := ‖B‖)).mul hGy₁.norm)
    simpa using h1.const_mul 2
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    (hev.mono fun n hn => (key n hn).2) hlim

/-- **`ChartwiseFiberPathLiftStatement` holds** (child (i) of 7a-4(i) (c-ii)): child (i-1) is
`uniformEuclideanLevelLift`, child (i-2) is `fiberFlatReachLocal_of_euclidean`. -/
theorem chartwiseFiberPathLift : ChartwiseFiberPathLiftStatement.{u} :=
  chartwiseFiberPathLift_of_euclidean uniformEuclideanLevelLift

end RicciFlow.Bamler.Structure
