/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordNormalGaussFlow

/-! # The exponential map of the rescaled geodesic flow

`Exp (s, p, w) = pos α τ (s, p, w) 1` for the rescaled geodesic flow of `CoordNormalGaussFlow`:
it is `C^∞` on `{z | ιτ τ z ∈ B(z₀, r)}`, `Exp (s, p, 0) = p`, `∂_w Exp (s, p, ·) (0) = id`,
and it satisfies the Gauss lemma
`G (s, p) u y = G (s, Exp (s, p, u)) (γ_u' (1), ∂_w Exp (s, p, ·) (u) y)` with
`|γ_u' (1)|_{G(s, Exp(s,p,u))} = |u|_{G(s,p)}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

namespace CoordNormalGauss

open CoordFamilyExp

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] in
/-- The exponential map is `C^∞`. -/
theorem exp_contDiffOn {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E}
    (hαs : ContDiffOn ℝ ∞ (fun z : (P × E × E) × ℝ => α z.1 z.2)
      (Metric.ball z₀ r ×ˢ Ioo (-ε) ε)) {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) :
    ContDiffOn ℝ ∞ (fun z => pos α τ z 1) {z | ιτ τ z ∈ Metric.ball z₀ r} := by
  have h := flowY_contDiffOn hαs hτ hτε
  have hm : ContDiff ℝ ∞ fun z : P × E × E => ((z, (1 : ℝ)) : (P × E × E) × ℝ) := by fun_prop
  exact (contDiff_fst.comp contDiff_snd).comp_contDiffOn
    (h.comp hm.contDiffOn fun z hz => ⟨hz, by norm_num, by norm_num⟩)

/-- `Exp (s, p, 0) = p`. -/
theorem exp_zero {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) {s₀ : P} {x₀ : E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E}
    (hα : IsGeodFlow Ω G ((s₀, x₀, 0) : P × E × E) r ε α) (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hτε : 2 * τ ≤ ε) {s : P} {p : E}
    (hz : ιτ τ ((s, p, 0) : P × E × E) ∈ Metric.ball ((s₀, x₀, 0) : P × E × E) r) :
    pos α τ ((s, p, 0) : P × E × E) 1 = p := by
  have h := pos_scale hΩ hG hα hε hτ hτε hz (c := 0) (by simp) (t := 1) (by norm_num)
  simp only [smul_zero, zero_mul] at h
  rw [h]
  exact (pos_vel_zero hα hτ hz).1

/-- `∂_w Exp (s, p, ·) (0) = id`. -/
theorem fderiv_exp_zero {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) {s₀ : P} {x₀ : E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E}
    (hα : IsGeodFlow Ω G ((s₀, x₀, 0) : P × E × E) r ε α)
    (hαs : ContDiffOn ℝ ∞ (fun z : (P × E × E) × ℝ => α z.1 z.2)
      (Metric.ball ((s₀, x₀, 0) : P × E × E) r ×ˢ Ioo (-ε) ε))
    (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) {s : P} {p : E}
    (hz : ιτ τ ((s, p, 0) : P × E × E) ∈ Metric.ball ((s₀, x₀, 0) : P × E × E) r) :
    fderiv ℝ (fun w => pos α τ ((s, p, w) : P × E × E) 1) 0 = ContinuousLinearMap.id ℝ E := by
  set z₀ : P × E × E := (s₀, x₀, 0)
  set W : Set E := {w | ιτ τ ((s, p, w) : P × E × E) ∈ Metric.ball z₀ r} with hW_def
  have hWo : IsOpen W := Metric.isOpen_ball.preimage (by simp only [ιτ]; fun_prop)
  set D := fderiv ℝ (fun w => pos α τ ((s, p, w) : P × E × E) 1) 0 with hD_def
  have hExpd : HasFDerivAt (fun w => pos α τ ((s, p, w) : P × E × E) 1) D 0 := by
    have hc := (exp_contDiffOn hαs hτ hτε).contDiffAt
      ((Metric.isOpen_ball.preimage (by simp only [ιτ]; fun_prop :
        Continuous fun z : P × E × E => ιτ τ z)).mem_nhds hz)
    exact ((hc.comp (0 : E) (by fun_prop : ContDiffAt ℝ ∞ (fun w : E => (s, p, w)) 0)
      ).differentiableAt (by simp)).hasFDerivAt
  have hsmall : ∀ c ∈ W, D c = c := by
    intro c hc
    have hev : (fun l : ℝ => pos α τ ((s, p, l • c) : P × E × E) 1) =ᶠ[𝓝 0]
        fun l : ℝ => pos α τ ((s, p, c) : P × E × E) l := by
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)] with l hl
      have h := pos_scale hΩ hG hα hε hτ hτε (z := (s, p, c)) hc (c := l)
        (abs_le.2 ⟨hl.1.le, hl.2.le⟩) (t := 1) (by norm_num)
      rw [mul_one] at h
      exact h
    have hd2 : HasDerivAt (fun l : ℝ => pos α τ ((s, p, c) : P × E × E) l) c 0 := by
      have h := (pos_vel_ode hΩ hG hα hε hτ hτε hc (t := 0) (by norm_num)).2.1
      rwa [(pos_vel_zero hα hτ hc).2] at h
    have hl : HasDerivAt (fun l : ℝ => l • c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
    have hd1 : HasDerivAt (fun l : ℝ => pos α τ ((s, p, l • c) : P × E × E) 1) (D c) 0 := by
      have hExpd' : HasFDerivAt (fun w => pos α τ ((s, p, w) : P × E × E) 1) D
          ((0 : ℝ) • c) := by rw [zero_smul]; exact hExpd
      exact hExpd'.comp_hasDerivAt (0 : ℝ) hl
    exact hd1.unique (hd2.congr_of_eventuallyEq hev)
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hWo 0 hz
  refine ContinuousLinearMap.ext fun c => ?_
  set k : ℝ := ρ / (2 * (‖c‖ + 1)) with hk_def
  have hk : 0 < k := by positivity
  have hkc : ‖k • c‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg hk.le, hk_def, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg c]
  have h := hsmall (k • c) (hρW (mem_ball_zero_iff.2 hkc))
  rw [map_smul] at h
  exact smul_right_injective E hk.ne' h

/-- **The Gauss lemma for `Exp`.** -/
theorem gauss_exp {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E}
    (hα : IsGeodFlow Ω G z₀ r ε α)
    (hαs : ContDiffOn ℝ ∞ (fun z : (P × E × E) × ℝ => α z.1 z.2)
      (Metric.ball z₀ r ×ˢ Ioo (-ε) ε))
    (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ) (hτε : 2 * τ ≤ ε) {s : P} {p u : E}
    (hz : ιτ τ ((s, p, u) : P × E × E) ∈ Metric.ball z₀ r) :
    (s, pos α τ ((s, p, u) : P × E × E) 1) ∈ Ω ∧
    G (s, pos α τ ((s, p, u) : P × E × E) 1) (vel α τ ((s, p, u) : P × E × E) 1)
        (vel α τ ((s, p, u) : P × E × E) 1) = G (s, p) u u ∧
      ∀ y : E, G (s, pos α τ ((s, p, u) : P × E × E) 1) (vel α τ ((s, p, u) : P × E × E) 1)
        (fderiv ℝ (fun w => pos α τ ((s, p, w) : P × E × E) 1) u y) = G (s, p) u y := by
  set U : Set E := {x | (s, x) ∈ Ω} with hU_def
  have hU : IsOpen U := hΩ.preimage (by fun_prop)
  set W : Set E := {w | ιτ τ ((s, p, w) : P × E × E) ∈ Metric.ball z₀ r} with hW_def
  have hWo : IsOpen W := Metric.isOpen_ball.preimage (by simp only [ιτ]; fun_prop)
  have hg : ContDiffOn ℝ ∞ (fun x => G (s, x)) U :=
    hG.1.comp (by fun_prop : ContDiff ℝ ∞ fun x : E => (s, x)).contDiffOn fun x hx => hx
  have hΨ : ContDiffOn ℝ ∞ (fun y : ℝ × E => pos α τ ((s, p, y.2) : P × E × E) y.1)
      (Ioo (-2) 2 ×ˢ W) := by
    have h := flowY_contDiffOn hαs hτ hτε
    have hm : ContDiff ℝ ∞ fun y : ℝ × E => ((((s, p, y.2) : P × E × E), y.1) :
        (P × E × E) × ℝ) := by fun_prop
    exact (contDiff_fst.comp contDiff_snd).comp_contDiffOn
      (h.comp hm.contDiffOn fun y hy => ⟨hy.2, hy.1⟩)
  have hode := fun (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) (w : E) (hw : w ∈ W) =>
    pos_vel_ode hΩ hG hα hε hτ hτε (z := (s, p, w)) hw ht
  have h := gauss_identity (U := U) hU hg (fun x hx v w => hG.2.1 _ hx v w) hWo
    (Ψ := fun y : ℝ × E => pos α τ ((s, p, y.2) : P × E × E) y.1)
    (Vl := fun y : ℝ × E => vel α τ ((s, p, y.2) : P × E × E) y.1) (p := p) hΨ
    (fun y hy => (hode y.1 hy.1 y.2 hy.2).1)
    (fun t ht w hw => (hode t ht w hw).2.1)
    (fun t ht w hw => (hode t ht w hw).2.2)
    (fun w hw => (pos_vel_zero hα hτ hw).1) (fun w hw => (pos_vel_zero hα hτ hw).2) hz
  exact ⟨(hode 1 (by norm_num) u hz).1, h⟩

end CoordNormalGauss

end RicciFlow.Analysis.Manifold
