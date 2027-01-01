/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqFlowExist

/-! # M4 over a fast-subsequence interpolation child

`g2SeqGeodesicMinimizing_of_fast` proves `G2SeqGeodesicMinimizingStatement` (M4) from
`G2FastInterpStatement`: a fast subsequence of any sequence `G (n j)` is interpolated by one
`C^∞` family `H ((s, τ), x)` of metrics on a fixed ball around `((s₀, 0), x₀)`, with
`H ((s, τ j), ·) = G (n (m j)) (s, ·)`. If M4 failed, bad data at radii `→ 0` along some `n j`
would contradict the proved minimisation for the single family `H`
(`coordGeodesicMinimizing_of_children coordNormalGauss`), after
* `IsCoordGeodesic.norm_sub_le_of_small`: a geodesic of a metric which is differentiable,
  symmetric and `c ≤ g ≤ C` on `B̄(x₀, R)`, with `‖γ 0 - x₀‖ + √(C / c) ‖γ' 0‖ < R`, moves by at
  most `√(C / c) ‖γ' 0‖` on `[0, 1]` (speed conservation up to the first exit);
* `coordEDistLocal`: both slice distances agree with the distance of the common ball metric.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

section Stay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Speed conservation on `[0, T]`, assuming differentiability and symmetry only along `γ`. -/
theorem IsCoordGeodesic.speed_eq_of_le {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {γ γ' : ℝ → E} (hγ : IsCoordGeodesic U g γ γ') {T : ℝ} (hT : T ≤ 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ g (γ t))
    (hsym : ∀ t ∈ Icc (0 : ℝ) T, ∀ v w : E, g (γ t) v w = g (γ t) w v) :
    ∀ t ∈ Icc (0 : ℝ) T, g (γ t) (γ' t) (γ' t) = g (γ 0) (γ' 0) (γ' 0) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun t => g (γ t) (γ' t) (γ' t)) 0 (Icc 0 T) t := by
    intro t ht
    obtain ⟨_, hγd, a, ha, hEL⟩ := hγ t ⟨ht.1, ht.2.trans hT⟩
    have h1 : HasDerivWithinAt (fun t => g (γ t)) (fderiv ℝ g (γ t) (γ' t)) (Icc 0 1) t :=
      (hg t ht).hasFDerivAt.comp_hasDerivWithinAt t hγd
    have h3 := ((h1.clm_apply ha).clm_apply ha).mono (Icc_subset_Icc_right hT)
    convert h3 using 1
    have e := hEL (γ' t)
    have s := hsym t ht (γ' t) a
    simp only [add_apply]
    linarith
  have hc : ContinuousOn (fun t => g (γ t) (γ' t) (γ' t)) (Icc 0 T) :=
    fun t ht => (hd t ht).continuousWithinAt
  intro t ht
  refine constant_of_has_deriv_right_zero hc (fun x hx => ?_) t ht
  exact (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))

/-- While a geodesic stays in a ball where `c ≤ g ≤ C`, it moves at speed at most
`√(C / c) ‖γ' 0‖`. -/
theorem IsCoordGeodesic.norm_sub_le_of_stay {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {γ γ' : ℝ → E} (hγ : IsCoordGeodesic U g γ γ') {x₀ : E} {R c C : ℝ} (hc : 0 < c)
    (hg : ∀ x ∈ Metric.closedBall x₀ R, DifferentiableAt ℝ g x)
    (hsym : ∀ x ∈ Metric.closedBall x₀ R, ∀ v w : E, g x v w = g x w v)
    (hco : ∀ x ∈ Metric.closedBall x₀ R, ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v ∧ g x v v ≤ C * ‖v‖ ^ 2)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1) (hst : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ Metric.closedBall x₀ R) :
    ‖γ T - γ 0‖ ≤ Real.sqrt (C / c) * ‖γ' 0‖ * T := by
  have hsp := hγ.speed_eq_of_le hT (fun t ht => hg _ (hst t ht)) (fun t ht => hsym _ (hst t ht))
  have hbd : ∀ t ∈ Icc (0 : ℝ) T, ‖γ' t‖ ≤ Real.sqrt (C / c) * ‖γ' 0‖ := by
    intro t ht
    have h1 := (hco _ (hst t ht) (γ' t)).1
    have h2 := (hco _ (hst 0 ⟨le_rfl, hT0⟩) (γ' 0)).2
    rw [hsp t ht] at h1
    have h3 : ‖γ' t‖ ^ 2 ≤ (C / c) * ‖γ' 0‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
    calc ‖γ' t‖ = Real.sqrt (‖γ' t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((C / c) * ‖γ' 0‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = Real.sqrt (C / c) * ‖γ' 0‖ := by
        rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (γ' t) (Icc 0 T) t := fun t ht =>
    (hγ t ⟨ht.1, ht.2.trans hT⟩).2.1.mono (Icc_subset_Icc_right hT)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun t ht => hbd t (Ico_subset_Icc_self ht)) T (right_mem_Icc.2 hT0)
  simpa using h

/-- **Short geodesics stay.** If `c ≤ g ≤ C` (with `g` differentiable and symmetric) on
`B̄(x₀, R)` and `‖γ 0 - x₀‖ + √(C / c) ‖γ' 0‖ < R`, then `‖γ t - γ 0‖ ≤ √(C / c) ‖γ' 0‖` on
`[0, 1]`. -/
theorem IsCoordGeodesic.norm_sub_le_of_small {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {γ γ' : ℝ → E} (hγ : IsCoordGeodesic U g γ γ') {x₀ : E} {R c C : ℝ} (hc : 0 < c)
    (hg : ∀ x ∈ Metric.closedBall x₀ R, DifferentiableAt ℝ g x)
    (hsym : ∀ x ∈ Metric.closedBall x₀ R, ∀ v w : E, g x v w = g x w v)
    (hco : ∀ x ∈ Metric.closedBall x₀ R, ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v ∧ g x v v ≤ C * ‖v‖ ^ 2)
    (hsmall : ‖γ 0 - x₀‖ + Real.sqrt (C / c) * ‖γ' 0‖ < R) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ 0‖ ≤ Real.sqrt (C / c) * ‖γ' 0‖ := by
  have hD : 0 ≤ Real.sqrt (C / c) * ‖γ' 0‖ := by positivity
  have hfc : ContinuousOn (fun t => ‖γ t - x₀‖) (Icc 0 1) := fun t ht =>
    ((hγ t ht).2.1.continuousWithinAt.sub continuousWithinAt_const).norm
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ t - x₀‖ < (‖γ 0 - x₀‖ + Real.sqrt (C / c) * ‖γ' 0‖ + R) / 2 := by
    by_contra hne
    push Not at hne
    obtain ⟨T, hT, hTeq, hTle⟩ := DifferentialGeometry.Analysis.ODE.exists_first_hit_Icc
      zero_le_one hfc (by linarith) hne
    have hst : ∀ s ∈ Icc (0 : ℝ) T, γ s ∈ Metric.closedBall x₀ R := fun s hs => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have := hTle s hs
      linarith
    have hb := hγ.norm_sub_le_of_stay hc hg hsym hco hT.1 hT.2 hst
    have htri : ‖γ T - x₀‖ ≤ ‖γ T - γ 0‖ + ‖γ 0 - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    nlinarith [hT.1, hT.2]
  intro t ht
  have hst : ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ Metric.closedBall x₀ R := fun s hs => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := hlt s ⟨hs.1, hs.2.trans ht.2⟩
    linarith
  have hb := hγ.norm_sub_le_of_stay hc hg hsym hco ht.1 ht.2 hst
  nlinarith [ht.1, ht.2]

end Stay

/-- **Child: fast-subsequence interpolation.** Under the hypotheses of G2, with each `G k`
symmetric, each `q₀ ∈ Ω` has `R > 0` such that for every sequence `n j → ∞` there are a
subsequence `m j → ∞`, parameters `τ j → 0` and a `C^∞` family `H ((s, τ), x)` of coordinate
metrics on the ball `B(((s₀, 0), x₀), R)` with `H ((s, τ j), x) = G (n (m j)) (s, x)` there.

True (checked by hand): take `R` with `B̄(q₀, 2R)` compact in `Ω`, a cutoff `ψ = 1` on `B(q₀, R)`
supported in `B(q₀, 2R)`, bumps `χ_j` in `τ` with disjoint supports around `τ j = 2^{-j}`,
`χ_j (τ j) = 1`, `‖∂^a χ_j‖ ≤ A_a 2^{(j + 2) a}`, and pick `m j` so fast that
`‖G (n (m j)) - Ginf‖_{C^j(B̄(q₀, 2R))} ≤ 2^{-(j + 2) j - j} ε` (`C^∞` convergence). Then
`H = Ginf + ∑ χ_j (τ) ψ (s, x) (G (n (m j)) - Ginf)` converges with all derivatives
(`contDiff_tsum`), is symmetric, and is positive definite on the ball for `ε` below half the
coercivity constant of `Ginf` on `B̄(q₀, 2R)`. -/
def G2FastInterpStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    (∀ k q (v w : E), G k q v w = G k q w v) →
    ∀ q₀ ∈ Ω, ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      ∃ (m : ℕ → ℕ) (τ : ℕ → ℝ) (H : (ℝ × ℝ) × E → E →L[ℝ] E →L[ℝ] ℝ),
        Tendsto m atTop atTop ∧ Tendsto τ atTop (𝓝 0) ∧
        IsCoordMetricOn (Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R) H ∧
        ∀ j s x, ((s, τ j), x) ∈ Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R →
          H ((s, τ j), x) = G (n (m j)) (s, x)

/-- The minimisation property of M4 for one metric family `G'`, at radius `ρ`. -/
def SeqMinGood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set (ℝ × E))
    (G' : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (q₀ : ℝ × E) (ρ : ℝ) : Prop :=
  ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w : E, ‖w‖ < ρ →
    ∀ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G' (s, x)) γ γ' →
      γ 0 = p → γ' 0 = w → coordDistSq Ω G' s (γ 1) p = G' (s, p) w w

theorem exists_small_radius {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ M ∧ ρ * (1 + A) < M := by
  refine ⟨M / (2 * (1 + A)), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- **M4 over the fast-subsequence interpolation child.** -/
theorem g2SeqGeodesicMinimizing_of_fast (hF : G2FastInterpStatement) :
    G2SeqGeodesicMinimizingStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀
  obtain ⟨R, hR, hFq⟩ := hF E Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ q₀ hq₀
  obtain ⟨δ, hδ, hδε, hδR⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < R :=
    ⟨min ε R / 2, half_pos (lt_min hε hR), by linarith [min_le_left ε R, lt_min hε hR],
      by linarith [min_le_right ε R, lt_min hε hR]⟩
  have hK : Metric.closedBall q₀ δ ⊆ Ω := (Metric.closedBall_subset_ball hδε).trans hball
  have hKc : IsCompact (Metric.closedBall q₀ δ) := isCompact_closedBall q₀ δ
  obtain ⟨c, hc, C, _, hcoer⟩ :=
    eventually_coercive_of_conv hGinf.1.continuousOn hGinf.2.2 hconv hKc hK
  obtain ⟨ρl, hρl, hloc⟩ := coordEDistLocal E q₀.2 δ c C hδ hc
  change ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, SeqMinGood Ω (G k) q₀ ρ
  by_contra hcon
  have hbad : ∀ j : ℕ, ∃ k, j ≤ k ∧ ¬ SeqMinGood Ω (G k) q₀ (1 / ((j : ℝ) + 1)) := by
    intro j
    have h1 : ¬ ∀ᶠ k in atTop, SeqMinGood Ω (G k) q₀ (1 / ((j : ℝ) + 1)) :=
      fun h => hcon ⟨_, by positivity, h⟩
    exact frequently_atTop.1 (not_eventually.1 h1) j
  choose n hn hnbad using hbad
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨m, τ, H, hm, hτ, hH, hHG⟩ := hFq n hnt
  obtain ⟨ρH, hρH, hminH⟩ := coordGeodesicMinimizing_of_children coordNormalGauss E (ℝ × ℝ)
    (Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R) Metric.isOpen_ball H hH ((q₀.1, (0 : ℝ)), q₀.2)
    (Metric.mem_ball_self hR)
  have hA : 0 ≤ Real.sqrt (C / c) := Real.sqrt_nonneg _
  obtain ⟨ρs, hρs, hρsM, hρsA⟩ := exists_small_radius (lt_min hρH (lt_min hδ hρl)) hA
  have hρsH : ρs ≤ ρH := hρsM.trans (min_le_left _ _)
  have hρsδ : ρs * (1 + Real.sqrt (C / c)) < δ :=
    hρsA.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρsl : ρs * (1 + Real.sqrt (C / c)) < ρl :=
    hρsA.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hρs1 : ρs ≤ ρs * (1 + Real.sqrt (C / c)) := by nlinarith
  have hev1 : ∀ᶠ j in atTop, 1 / ((m j : ℝ) + 1) ≤ ρs :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm).eventually (ge_mem_nhds hρs)
  have hev2 : ∀ᶠ j in atTop, τ j ∈ Metric.ball (0 : ℝ) (min ρH R) :=
    hτ (Metric.ball_mem_nhds 0 (lt_min hρH hR))
  have hev3 := (hnt.comp hm).eventually (hcoer.and (hGs _ hK hKc))
  obtain ⟨j, ⟨hj1, hj2⟩, hj3c, hj3s⟩ := ((hev1.and hev2).and hev3).exists
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hj2
  have hτH : |τ j| < ρH := hj2.trans_le (min_le_left _ _)
  have hτR : |τ j| < R := hj2.trans_le (min_le_right _ _)
  apply hnbad (m j)
  intro s hs p hp w hw γ γ' hγ h0 h0'
  have hs' : dist s q₀.1 < ρs := lt_of_lt_of_le (Metric.mem_ball.1 hs) hj1
  have hp' : ‖p - q₀.2‖ < ρs := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le (Metric.mem_ball.1 hp) hj1
  have hw' : ‖w‖ < ρs := lt_of_lt_of_le hw hj1
  have hsδ : dist s q₀.1 < δ := by linarith
  have hmemK : ∀ x ∈ Metric.closedBall q₀.2 δ, (s, x) ∈ Metric.closedBall q₀ δ := by
    intro x hx
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le hsδ.le (Metric.mem_closedBall.1 hx)
  have hgd : ∀ x ∈ Metric.closedBall q₀.2 δ,
      DifferentiableAt ℝ (fun x => G (n (m j)) (s, x)) x := fun x hx =>
    ((hj3s (s, x) (hmemK x hx)).comp x
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : E => (s, y)) x)).differentiableAt (by simp)
  have hgco : ∀ x ∈ Metric.closedBall q₀.2 δ, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ G (n (m j)) (s, x) v v ∧ G (n (m j)) (s, x) v v ≤ C * ‖v‖ ^ 2 :=
    fun x hx v => hj3c (s, x) (hmemK x hx) v
  have hAw : Real.sqrt (C / c) * ‖w‖ ≤ Real.sqrt (C / c) * ρs :=
    mul_le_mul_of_nonneg_left hw'.le hA
  have hsmall : ‖γ 0 - q₀.2‖ + Real.sqrt (C / c) * ‖γ' 0‖ < δ := by
    rw [h0, h0']; nlinarith
  have hstay := hγ.norm_sub_le_of_small (g := fun x => G (n (m j)) (s, x)) hc hgd
    (fun x _ v w => hsym _ _ v w) hgco hsmall
  have hγt : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - q₀.2‖ < ρs * (1 + Real.sqrt (C / c)) := by
    intro t ht
    have h1 := hstay t ht
    rw [h0, h0'] at h1
    have h2 : ‖γ t - q₀.2‖ ≤ ‖γ t - p‖ + ‖p - q₀.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    nlinarith
  have hmemΩ' : ∀ x : E, ‖x - q₀.2‖ < R →
      ((s, τ j), x) ∈ Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R := by
    intro x hx
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq (τ j), sub_zero,
      dist_eq_norm x]
    exact max_lt (max_lt (by linarith) hτR) hx
  have hHeq : ∀ x : E, ‖x - q₀.2‖ < R → H ((s, τ j), x) = G (n (m j)) (s, x) :=
    fun x hx => hHG j s x (hmemΩ' x hx)
  have hγH : IsCoordGeodesic {x | ((s, τ j), x) ∈ Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R}
      (fun x => H ((s, τ j), x)) γ γ' := by
    intro t ht
    obtain ⟨_, hd, a, ha, hel⟩ := hγ t ht
    have hxt : ‖γ t - q₀.2‖ < R := by linarith [hγt t ht]
    have hev : (fun x => H ((s, τ j), x)) =ᶠ[𝓝 (γ t)] (fun x => G (n (m j)) (s, x)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hxt) : γ t ∈ Metric.ball q₀.2 R)]
        with x hx
      exact hHeq x (by rwa [Metric.mem_ball, dist_eq_norm] at hx)
    refine ⟨hmemΩ' _ hxt, hd, a, ha, fun z => ?_⟩
    have h := hel z
    beta_reduce at h ⊢
    rw [hev.fderiv_eq, hHeq _ hxt]
    exact h
  have hsτ : (s, τ j) ∈ Metric.ball ((q₀.1, (0 : ℝ)), q₀.2).1 ρH := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq (τ j), sub_zero]
    exact max_lt (by linarith) hτH
  have hpH : p ∈ Metric.ball ((q₀.1, (0 : ℝ)), q₀.2).2 ρH := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hmin := hminH (s, τ j) hsτ p hpH w (by linarith) γ γ' hγH h0 h0'
  have hpR : ‖p - q₀.2‖ < R := by linarith
  have hy : γ 1 ∈ Metric.ball q₀.2 ρl := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [hγt 1 (right_mem_Icc.2 zero_le_one)]
  have hpl : p ∈ Metric.ball q₀.2 ρl := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hballδ : ∀ x ∈ Metric.ball q₀.2 δ, ‖x - q₀.2‖ < R := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx; linarith
  have hG1 := hloc {x | (s, x) ∈ Ω} (fun x => G (n (m j)) (s, x))
    (fun x hx => hK (hmemK x (Metric.ball_subset_closedBall hx)))
    (fun x hx v => hgco x (Metric.ball_subset_closedBall hx) v) (γ 1) hy p hpl
  have hH1 := hloc {x | ((s, τ j), x) ∈ Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R}
    (fun x => H ((s, τ j), x)) (fun x hx => hmemΩ' x (hballδ x hx))
    (fun x hx v => by
      rw [hHeq x (hballδ x hx)]
      exact hgco x (Metric.ball_subset_closedBall hx) v) (γ 1) hy p hpl
  have hcongr : coordEDist (Metric.ball q₀.2 δ) (fun x => H ((s, τ j), x)) (γ 1) p =
      coordEDist (Metric.ball q₀.2 δ) (fun x => G (n (m j)) (s, x)) (γ 1) p :=
    coordEDist_congr_quad (fun x hx v => by rw [hHeq x (hballδ x hx)]) _ _
  have e1 : coordDistSq Ω (G (n (m j))) s (γ 1) p =
      coordDistSq (Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R) H (s, τ j) (γ 1) p := by
    unfold coordDistSq
    rw [hG1, hH1, hcongr]
  rw [e1, hmin, hHeq p hpR]

end RicciFlow.Analysis.Manifold
