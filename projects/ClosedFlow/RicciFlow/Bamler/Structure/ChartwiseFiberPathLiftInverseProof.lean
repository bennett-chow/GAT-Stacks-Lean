/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartwiseFiberPathLiftLocalProof
import RicciFlow.Bamler.Structure.RegularLevelSmoothPathProof

/-! # A uniform local inverse, for the uniform Euclidean lift (child (i-1))

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
(`Lem_conv_P_star`); Bamler II, arXiv:2008.09298v2, Theorem 9.31. Lemma for 7a-4 (the fiber
lift). Helpers for `ChartwiseFiberPathLiftEuclideanProof.lean`.

* `uell_equiv`: a linear endomorphism within `1/2` of the identity is invertible, with inverse
  of norm at most `2`.
* `uell_local_inverse`: a smooth map `H` with `‖DH - 1‖ ≤ 1/2` on `B(z₀, ε)` is `2`-anti-
  Lipschitz there, covers `B̄(H z₀, ε/4)`, and `invFunOn H (B(z₀, ε))` is smooth on that ball
  with derivative of norm at most `2` (`ApproximatesLinearOn.toOpenPartialHomeomorph`,
  `OpenPartialHomeomorph.contDiffAt_symm`).
* `uell_step_deriv_bound`: the flat step `smoothTransition (3t - 1)` has bounded derivative on
  `[0, 1]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Function
open scoped ContDiff Topology NNReal
namespace RicciFlow.Bamler.Structure

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- A linear endomorphism within `1/2` of the identity is invertible, with inverse of norm at
most `2`. -/
theorem uell_equiv (D : E →L[ℝ] E) (hD : ‖D - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = D ∧ ∀ w, ‖L.symm w‖ ≤ 2 * ‖w‖ := by
  have hlow : ∀ v, ‖v‖ ≤ 2 * ‖D v‖ := by
    intro v
    have h1 : ‖(D - ContinuousLinearMap.id ℝ E) v‖ ≤ 1 / 2 * ‖v‖ :=
      ((D - ContinuousLinearMap.id ℝ E).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg v))
    have h2 : D v - (D - ContinuousLinearMap.id ℝ E) v = v := by
      simp
    have h3 := norm_sub_le (D v) ((D - ContinuousLinearMap.id ℝ E) v)
    rw [h2] at h3
    linarith
  have hinj : Injective (D : E →ₗ[ℝ] E) := by
    intro v v' hvv
    have h1 := hlow (v - v')
    have h2 : D (v - v') = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hvv
    rw [h2, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  let L : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (D : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] E) = D := ContinuousLinearMap.ext fun v => rfl
  refine ⟨L, hL, fun w => ?_⟩
  have h1 := hlow (L.symm w)
  have h2 : D (L.symm w) = w := by
    rw [← hL]
    exact L.apply_symm_apply w
  rw [h2] at h1
  exact h1

/-- **A uniform local inverse.** A smooth map `H` with `‖DH - 1‖ ≤ 1/2` on `B(z₀, ε)` is
`2`-anti-Lipschitz there, covers `B̄(H z₀, ε/4)`, and `invFunOn H (B(z₀, ε))` is smooth on that
ball with derivative of norm at most `2`. -/
theorem uell_local_inverse {H : E → E} {D : E → E →L[ℝ] E} {z₀ : E} {ε : ℝ} (hε : 0 < ε)
    (hD : ∀ x ∈ ball z₀ ε, HasFDerivAt H (D x) x)
    (hH : ∀ x ∈ ball z₀ ε, ContDiffAt ℝ ∞ H x)
    (hb : ∀ x ∈ ball z₀ ε, ‖D x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    (∀ x ∈ ball z₀ ε, ∀ y ∈ ball z₀ ε, ‖x - y‖ ≤ 2 * ‖H x - H y‖) ∧
    closedBall (H z₀) (ε / 4) ⊆ H '' ball z₀ ε ∧
    ∀ w ∈ closedBall (H z₀) (ε / 4), ContDiffAt ℝ ∞ (invFunOn H (ball z₀ ε)) w ∧
      ∃ L : E →L[ℝ] E, HasFDerivAt (invFunOn H (ball z₀ ε)) L w ∧ ∀ v, ‖L v‖ ≤ 2 * ‖v‖ := by
  set c : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have happ : ApproximatesLinearOn H (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)
      (ball z₀ ε) c := by
    intro x hx y hy
    have hmv := (convex_ball z₀ ε).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => H z - z) (f' := fun z => D z - ContinuousLinearMap.id ℝ E)
      (fun z hz => ((hD z hz).sub (hasFDerivAt_id z)).hasFDerivWithinAt) hb hy hx
    have e1 : H x - H y - (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (x - y) =
        (H x - x) - (H y - y) := by
      change H x - H y - (x - y) = _
      abel
    rw [e1]
    exact hmv
  have hanti : ∀ x ∈ ball z₀ ε, ∀ y ∈ ball z₀ ε, ‖x - y‖ ≤ 2 * ‖H x - H y‖ := by
    intro x hx y hy
    have h1 : ‖H x - H y - (x - y)‖ ≤ 1 / 2 * ‖x - y‖ := happ x hx y hy
    have h2 : ‖x - y‖ - ‖H x - H y‖ ≤ ‖H x - H y - (x - y)‖ := by
      calc ‖x - y‖ - ‖H x - H y‖ ≤ ‖(x - y) - (H x - H y)‖ := norm_sub_norm_le _ _
        _ = ‖H x - H y - (x - y)‖ := norm_sub_rev _ _
    linarith
  have hinj : InjOn H (ball z₀ ε) := by
    intro x hx y hy hxy
    have h1 := hanti x hx y hy
    rw [hxy, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have hc : Subsingleton E ∨ c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      have hN : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by simp
      rw [hN, inv_one, ← NNReal.coe_lt_coe, NNReal.coe_one]
      change (1 / 2 : ℝ) < 1
      norm_num
  set h := happ.toOpenPartialHomeomorph H (ball z₀ ε) hc isOpen_ball
  have hcoe : (h : E → E) = H := rfl
  have hTS : h.target = H '' ball z₀ ε := rfl
  have hsrc : h.source = ball z₀ ε := rfl
  have htgt : closedBall (H z₀) (ε / 4) ⊆ h.target := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · intro w _
      rw [Subsingleton.elim w (H z₀)]
      exact h.map_source (by rw [hsrc]; exact mem_ball_self hε)
    · have hsub := happ.closedBall_subset_target hc isOpen_ball (by positivity)
        (closedBall_subset_ball (half_lt_self hε))
      have hN : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by simp
      refine (closedBall_subset_closedBall ?_).trans hsub
      rw [hN, inv_one]
      have h12 : ((1 : ℝ≥0) : ℝ) - (c : ℝ) = 1 / 2 := by
        rw [NNReal.coe_one]
        change (1 : ℝ) - 1 / 2 = 1 / 2
        norm_num
      rw [h12]
      linarith
  have hagree : ∀ w ∈ h.target, invFunOn H (ball z₀ ε) w = h.symm w := by
    intro w hw
    have hex : ∃ a ∈ ball z₀ ε, H a = w := by
      rw [hTS] at hw
      exact hw
    refine hinj (invFunOn_mem hex) (h.map_target hw) ?_
    rw [invFunOn_eq hex]
    exact (h.right_inv hw).symm
  refine ⟨hanti, hTS ▸ htgt, fun w hw => ?_⟩
  have hwt : w ∈ h.target := htgt hw
  have hev : invFunOn H (ball z₀ ε) =ᶠ[𝓝 w] h.symm := by
    filter_upwards [h.open_target.mem_nhds hwt] with w' hw'
    exact hagree w' hw'
  have hxs : h.symm w ∈ ball z₀ ε := h.map_target hwt
  obtain ⟨L, hL, hLn⟩ := uell_equiv (D (h.symm w)) (hb _ hxs)
  have hder : HasFDerivAt h (L : E →L[ℝ] E) (h.symm w) := by
    rw [hL, hcoe]
    exact hD _ hxs
  have hsm : ContDiffAt ℝ ∞ h.symm w := h.contDiffAt_symm hwt hder (hcoe ▸ hH _ hxs)
  exact ⟨hsm.congr_of_eventuallyEq hev, (L.symm : E →L[ℝ] E),
    (h.hasFDerivAt_symm hwt hder).congr_of_eventuallyEq hev, hLn⟩

end Inverse

/-- The flat step `t ↦ smoothTransition (3t - 1)` has bounded derivative on `[0, 1]`. -/
theorem uell_step_deriv_bound : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖deriv (fun t : ℝ => Real.smoothTransition (3 * t - 1)) t‖ ≤ M := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (3 * t - 1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact isCompact_Icc.exists_bound_of_continuousOn (hs.continuous_deriv (by simp)).continuousOn

end RicciFlow.Bamler.Structure
