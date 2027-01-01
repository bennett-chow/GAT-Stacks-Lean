/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqFlow
import DifferentialGeometry.Analysis.Calculus.MapConvergence.DerivativeBounds

/-! # M1′: uniform existence of the geodesic flow

`g2SeqGeodFlow` proves `G2SeqGeodFlowStatement`. Take `Ω₀ = B(q₀, 2δ)` with
`closure Ω₀ ⊆ Ω`, and pad the sequence by `Ginf` for small `k`, so that all the
`G k` are metrics on `Ω₀` and the geodesic fields converge in `C^∞` on `{(s, x, v) | (s, x) ∈ Ω₀}`
(`field_mapCInf`). On the compact ball `B̄((s₀, x₀, 0), δ)` the fields then have uniform bounds
`‖field‖ ≤ L` and `Lip ≤ K` (`exists_iteratedFDeriv_bound`). Picard–Lindelöf on that ball gives
integral curves on `[0, τ]`, `L τ ≤ δ / 2`, from `(s, p, w / τ)` with `(s, p, w / τ)` within
`δ / 2` of the centre, staying in the ball; rescaling time by `τ` (`scaleV_field`) gives the
curves on `[0, 1]` from `(s, p, w)`. The radius `ρ = min (δ / 2) (τ δ / 2)` depends only on
`δ, L`, hence is fixed before `k`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace RicciFlow.Analysis.Manifold

open CoordFamilyExp

/-- **Picard–Lindelöf, keeping the solution in the ball.** -/
theorem exists_picard_stay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : ℝ → X → X} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : X} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ Metric.closedBall x₀ r) :
    ∃ α : ℝ → X, α t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      ∀ t, α t ∈ Metric.closedBall x₀ a := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht => ?_, fun t => α.compProj_mem_closedBall hf.mul_max_le⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

theorem dist_proj_le {E : Type*} [NormedAddCommGroup E] (z w : ℝ × E × E) :
    dist (z.1, z.2.1) (w.1, w.2.1) ≤ dist z w := by
  simp only [Prod.dist_eq]
  exact max_le_max le_rfl (le_max_left _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Integral curves on `[0, 1]` from bounds on a ball.** If `‖field H‖ ≤ L` and `field H` is
`K`-Lipschitz on `B̄(z₀, a)`, `L τ ≤ a / 2` and `(s, p, w / τ)` is within `a / 2` of `z₀`, there
is an integral curve of `field H` on `[0, 1]` from `(s, p, w)` whose `(s, x)` stays within `a` of
`(z₀.1, z₀.2.1)`. -/
theorem exists_curve_of_bounds {H : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {z₀ : ℝ × E × E} {a L : ℝ}
    {K : ℝ≥0} (ha : 0 < a) (hL : 0 ≤ L)
    (hb : ∀ z ∈ Metric.closedBall z₀ a, ‖field H z‖ ≤ L)
    (hl : LipschitzOnWith K (field H) (Metric.closedBall z₀ a))
    {τ : ℝ} (hτ : 0 < τ) (hτL : L * τ ≤ a / 2) {z : ℝ × E × E}
    (hz : dist (z.1, z.2.1, τ⁻¹ • z.2.2) z₀ ≤ a / 2) :
    ∃ c : ℝ → ℝ × E × E, c 0 = z ∧ IsIntegralCurveOn c (fun _ => field H) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist ((c t).1, (c t).2.1) (z₀.1, z₀.2.1) ≤ a := by
  have hpl : IsPicardLindelof (fun _ => field H) (tmin := 0) (tmax := τ)
      ⟨0, left_mem_Icc.2 hτ.le⟩ z₀ ⟨a, ha.le⟩ ⟨a / 2, by positivity⟩ ⟨L, hL⟩ K :=
    IsPicardLindelof.of_time_independent hb hl (by
      change L * max (τ - 0) (0 - 0) ≤ a - a / 2
      rw [sub_zero, sub_self, max_eq_left hτ.le]
      linarith)
  obtain ⟨β, hβ0, hβd, hβs⟩ := exists_picard_stay hpl (x := (z.1, z.2.1, τ⁻¹ • z.2.2)) hz
  have hβ0' : β 0 = (z.1, z.2.1, τ⁻¹ • z.2.2) := hβ0
  have hm : MapsTo (fun t : ℝ => τ * t) (Icc (0 : ℝ) 1) (Icc 0 τ) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨fun t => scaleV τ (β (τ * t)), ?_, ?_, ?_⟩
  · change scaleV τ (β (τ * 0)) = z
    rw [mul_zero, hβ0', scaleV_apply, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  · intro t ht
    have h1 := (hβd (τ * t) (hm ht)).scomp t ((hasDerivAt_id' t).const_mul τ).hasDerivWithinAt hm
    have h2 := (scaleV τ).hasFDerivAt.comp_hasDerivWithinAt t h1
    change HasDerivWithinAt (fun t => scaleV τ (β (τ * t))) (field H (scaleV τ (β (τ * t))))
      (Icc 0 1) t
    rw [← scaleV_field]
    simpa only [Function.comp_def, mul_one] using h2
  · intro t _
    exact (dist_proj_le (β (τ * t)) z₀).trans (hβs (τ * t))

/-- The sequence `G` padded by `Ginf` before `N`. -/
def padSeq {α : Type*} (N : ℕ) (G : ℕ → α) (Ginf : α) : ℕ → α :=
  fun n => if N ≤ n then G n else Ginf

theorem padSeq_of_le {α : Type*} {N n : ℕ} (G : ℕ → α) (Ginf : α) (h : N ≤ n) :
    padSeq N G Ginf n = G n := by
  simp only [padSeq, h, ↓reduceIte]

theorem padSeq_of_lt {α : Type*} {N n : ℕ} (G : ℕ → α) (Ginf : α) (h : n < N) :
    padSeq N G Ginf n = Ginf := by
  simp only [padSeq, not_le.2 h, ↓reduceIte]

/-- **M1′ holds.** -/
theorem g2SeqGeodFlow : G2SeqGeodFlowStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ q₀ hq₀
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ < ε := ⟨ε / 4, by positivity, by linarith⟩
  have hcl : closure (Metric.ball q₀ (2 * δ)) ⊆ Ω :=
    Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball hδε).trans hball)
  have hcpt : IsCompact (closure (Metric.ball q₀ (2 * δ))) :=
    (isCompact_closedBall q₀ (2 * δ)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hΩ₀ : IsOpen (Metric.ball q₀ (2 * δ)) := Metric.isOpen_ball
  have hsub0 : Metric.ball q₀ (2 * δ) ⊆ Ω := subset_closure.trans hcl
  have hGinf0 : IsCoordMetricOn (Metric.ball q₀ (2 * δ)) Ginf :=
    ⟨hGinf.1.mono hsub0, fun q hq => hGinf.2.1 q (hsub0 hq), fun q hq => hGinf.2.2 q (hsub0 hq)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_isCoordMetricOn hGinf hGs hconv hsym hcpt hcl)
  have hGp : ∀ n, IsCoordMetricOn (Metric.ball q₀ (2 * δ)) (padSeq (N + 1) G Ginf n) := by
    intro n
    by_cases hn : N + 1 ≤ n
    · rw [padSeq_of_le G Ginf hn]; exact hN n (by omega)
    · rw [padSeq_of_lt G Ginf (not_le.1 hn)]; exact hGinf0
  have hconv0 : MapCInfConvergenceOnCompacts (Metric.ball q₀ (2 * δ)) G Ginf := fun K hK hKU =>
    hconv K hK (hKU.trans hsub0)
  have hconvp : MapCInfConvergenceOnCompacts (Metric.ball q₀ (2 * δ)) (padSeq (N + 1) G Ginf)
      Ginf :=
    hconv0.congr_eventually hΩ₀
      (eventually_atTop.2 ⟨N + 1, fun n hn q _ => by rw [padSeq_of_le G Ginf hn]⟩)
      (fun _ _ => rfl)
  have hU : IsOpen {z : ℝ × E × E | (z.1, z.2.1) ∈ Metric.ball q₀ (2 * δ)} :=
    hΩ₀.preimage (by fun_prop)
  have hKU : Metric.closedBall (q₀.1, q₀.2, (0 : E)) δ ⊆
      {z : ℝ × E × E | (z.1, z.2.1) ∈ Metric.ball q₀ (2 * δ)} := by
    intro z hz
    have h := (dist_proj_le z (q₀.1, q₀.2, (0 : E))).trans (Metric.mem_closedBall.1 hz)
    change (z.1, z.2.1) ∈ Metric.ball q₀ (2 * δ)
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt h (by linarith)
  obtain ⟨Cb, hCb0, hCb⟩ := MapCInfConvergenceOnCompacts.exists_iteratedFDeriv_bound hU
    (fun n => field_contDiffOn hΩ₀ (hGp n)) (field_contDiffOn hΩ₀ hGinf0)
    (field_mapCInf hΩ₀ hGp hGinf0 hconvp) (isCompact_closedBall _ δ) hKU
  have hbd : ∀ n, ∀ z ∈ Metric.closedBall (q₀.1, q₀.2, (0 : E)) δ,
      ‖field (padSeq (N + 1) G Ginf n) z‖ ≤ Cb 0 := fun n z hz => by
    have h := hCb 0 n z hz
    rwa [norm_iteratedFDeriv_zero] at h
  have hlip : ∀ n, LipschitzOnWith (Cb 1).toNNReal (field (padSeq (N + 1) G Ginf n))
      (Metric.closedBall (q₀.1, q₀.2, (0 : E)) δ) := fun n =>
    (convex_closedBall _ δ).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => ((field_contDiffOn hΩ₀ (hGp n)).contDiffAt
        (hU.mem_nhds (hKU hz))).differentiableAt (by simp))
      (fun z hz => by
        have h := hCb 1 n z hz
        rw [norm_iteratedFDeriv_one] at h
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (hCb0 1)]
        exact h)
  obtain ⟨τ, hτ, hτL⟩ : ∃ τ : ℝ, 0 < τ ∧ Cb 0 * τ ≤ δ / 2 := by
    refine ⟨δ / (2 * (Cb 0 + 1)), by have := hCb0 0; positivity, ?_⟩
    rw [mul_div_assoc', div_le_div_iff₀ (by have := hCb0 0; positivity) (by positivity)]
    nlinarith [hCb0 0]
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ / 2 ∧ ρ ≤ τ * (δ / 2) :=
    ⟨min (δ / 2) (τ * (δ / 2)), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  have hex : ∀ (n : ℕ) (z : ℝ × E × E), ∃ c : ℝ → ℝ × E × E, z ∈ expBox q₀ ρ →
      c 0 = z ∧ IsIntegralCurveOn c (fun _ => field (padSeq (N + 1) G Ginf n)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((c t).1, (c t).2.1) ∈ Metric.ball q₀ (2 * δ) := by
    intro n z
    by_cases hz : z ∈ expBox q₀ ρ
    · obtain ⟨hs, hp, hw⟩ := hz
      have hdist : dist (z.1, z.2.1, τ⁻¹ • z.2.2) (q₀.1, q₀.2, (0 : E)) ≤ δ / 2 := by
        simp only [Prod.dist_eq, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos hτ]
        rw [Metric.mem_ball] at hs hp
        rw [mem_ball_zero_iff] at hw
        have hw' : τ⁻¹ * ‖z.2.2‖ ≤ δ / 2 := by
          rw [inv_mul_le_iff₀ hτ]; linarith
        exact max_le (by linarith) (max_le (by linarith) hw')
      obtain ⟨c, h0, hc, hst⟩ := exists_curve_of_bounds hδ (hCb0 0) (hbd n) (hlip n) hτ hτL hdist
      refine ⟨c, fun _ => ⟨h0, hc, fun t ht => ?_⟩⟩
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (hst t ht) (by linarith)
    · exact ⟨fun _ => z, fun h => absurd h hz⟩
  choose γp hγp using hex
  refine ⟨Metric.ball q₀ (2 * δ), hΩ₀, hcpt, hcl, ρ, hρ, γp, γp 0, fun z hz => ?_, ?_⟩
  · have h := hγp 0 z hz
    rw [padSeq_of_lt G Ginf (Nat.succ_pos N)] at h
    exact h
  · filter_upwards [eventually_ge_atTop (N + 1)] with k hk z hz
    have h := hγp k z hz
    rw [padSeq_of_le G Ginf hk] at h
    exact h

end RicciFlow.Analysis.Manifold
