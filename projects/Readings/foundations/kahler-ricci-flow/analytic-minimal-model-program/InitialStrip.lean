/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.InitialLevi
import RicciFlow.Analysis.Distribution.JointApproximation

/-! # A common parameter interval on a compact regular chart

At parameter zero check strictness on the unit sphere of the product
coordinate space. Compactness and homogeneity then suffice.
-/

open Metric Set Function
open scoped ContDiff

namespace Real

/-- The Hessian expression in the two complex-line directions. The vectors
are allowed to vary, as needed when taking a minimum over a sphere. -/
theorem leviTest_eq_second_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (J : E → E) (x v : E) (a c r q : ℝ) :
    leviTest J F v a c x r q =
      (fderiv ℝ (fderiv ℝ F) (x, r, q) (v, a, c) (v, a, c) +
       fderiv ℝ (fderiv ℝ F) (x, r, q) (J v, -c, a) (J v, -c, a)) / 4 := by
  have eq (w : E × ℝ × ℝ) :
      fderiv ℝ (fun p => fderiv ℝ F p w) (x, r, q) w =
        fderiv ℝ (fderiv ℝ F) (x, r, q) w w := by
    rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
      (differentiableAt_const w)]
    simp
  rw [leviTest_eq_fderiv J hf v a c (x, r, q), eq, eq]

end Real

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A smooth test with positive squared-gradient margin starts a joint
current on a strip of uniform width over a compact regular patch.
g represents the real central metric. The dual estimate uses v and Jv
together. The functions can be extended by cutoffs beyond the patch. -/
theorem exists_initial_joint_strip (J : E →L[ℝ] E) {F f N : E → ℝ}
    (hF : ContDiff ℝ ∞ F) (hf : ContDiff ℝ ∞ f) (hn : ContDiff ℝ ∞ N)
    {K : Set E} (hk : IsCompact K) {b : E → E →L[ℝ] E →L[ℝ] ℝ} (hb : Continuous b)
    {g : E → E → ℝ} (metric : ∀ x ∈ K, ∀ v, g x v =
      b x v v + 2 * Real.leviTest J (fun p => F p.1) v 0 0 x 0 0)
    (pos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < g x v)
    (nonneg : ∀ x ∈ K, 0 ≤ N x)
    (dual : ∀ x ∈ K, ∀ v, (fderiv ℝ f x v) ^ 2 + (fderiv ℝ f x (J v)) ^ 2 ≤ g x v * N x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ HasPositiveJointCurrent μ K R J (fun x v => b x v v)
      (fun x r => F x + r * f x + r ^ 2 * (N x + ε) / 4) := by
  let V := fun p : E × ℝ × ℝ => F p.1 + p.2.1 * f p.1 + p.2.1 ^ 2 * (N p.1 + ε) / 4
  have hv : ContDiff ℝ ∞ V := by unfold V; fun_prop
  let A := fun (x : E) (w : E × ℝ × ℝ) (r : ℝ) => b x w.1 w.1 / 2 +
    Real.leviTest J V w.1 w.2.1 w.2.2 x r 0
  have cont : Continuous (fun p : (E × E × ℝ × ℝ) × ℝ => A p.1.1 p.1.2 p.2) := by
    have hess := (hv.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    unfold A
    simp_rw [Real.leviTest_eq_second_fderiv hv]
    fun_prop
  have hom (x : E) (w : E × ℝ × ℝ) (r t : ℝ) :
      A x (t • w) r = t ^ 2 * A x w r := by
    have eq : (J (t • w.1), -(t • w.2.2), t • w.2.1) =
        t • (J w.1, -w.2.2, w.2.1) := by simp [Prod.smul_mk]
    unfold A
    simp only [Real.leviTest_eq_second_fderiv hv, Prod.smul_fst, Prod.smul_snd]
    rw [eq, ← Prod.smul_mk, ← Prod.smul_mk]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have center (x : E) (hx : x ∈ K) (w : E × ℝ × ℝ) (hw : w ∈ sphere 0 1) :
      0 < A x w 0 := by
    have g0 : g x 0 = 0 := by
      rw [metric x hx, Real.leviTest_eq_second_fderiv (by fun_prop)]
      simp [show ((0 : E), (0 : ℝ), (0 : ℝ)) = (0 : E × ℝ × ℝ) from rfl]
    have pg : 0 ≤ g x w.1 := by
      by_cases z : w.1 = 0
      · exact (z ▸ g0).ge
      exact (pos x hx _ z).le
    have nz : 0 < g x w.1 + (w.2.1 ^ 2 + w.2.2 ^ 2) := by
      by_cases z : w.1 = 0
      · by_contra! le
        have e₁ : w.2.1 = 0 := by nlinarith [sq_nonneg w.2.2]
        have e₂ : w.2.2 = 0 := by nlinarith [sq_nonneg w.2.1]
        have zw : w = 0 := Prod.ext z (Prod.ext e₁ e₂)
        simp [zw] at hw
      have p := pos x hx _ z
      positivity
    have hp := Real.initial_levi_pos pg (nonneg x hx) he (dual x hx w.1) nz
    rw [metric x hx] at hp
    unfold A V
    rw [Real.leviTest_initial J hF hf (hn.add contDiff_const)]
    unfold Real.leviTest at hp ⊢
    linarith
  obtain ⟨O, I, _, oi, sub, mem, tube⟩ := generalized_tube_lemma
    (hk.prod (isCompact_sphere (0 : E × ℝ × ℝ) 1)) (isCompact_singleton (x := (0 : ℝ)))
    (isOpen_lt continuous_const cont) (by
      rintro ⟨⟨x, w⟩, r⟩ ⟨⟨hx, hw⟩, hr⟩
      obtain rfl := mem_singleton_iff.mp hr
      exact center x hx w hw)
  obtain ⟨R, pr, small⟩ := Metric.mem_nhds_iff.mp (oi.mem_nhds (mem (mem_singleton _)))
  refine ⟨R, pr, HasPositiveJointCurrent.of_smooth_approximation
    (by unfold uncurry; fun_prop) (fun v => by fun_prop) ?_⟩
  intro T _ hs v a c δ hd
  refine ⟨V, hv, ?_⟩
  rintro ⟨x, r, q⟩ hp
  refine ⟨by simpa [V] using hd.le, ?_⟩
  let w := (v, a, c)
  change -δ ≤ A x w r
  by_cases z : w = 0
  · have zero := hom x w r 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at zero
    rw [z, zero]
    exact neg_nonpos.mpr hd.le
  have sph : ‖w‖⁻¹ • w ∈ sphere (0 : E × ℝ × ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)
  have inI : r ∈ I := small (by rw [mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr (hs hp).2.1)
  have bc : 0 < A x (‖w‖⁻¹ • w) r :=
    tube (show ((x, ‖w‖⁻¹ • w), r) ∈ O ×ˢ I from ⟨sub ⟨(hs hp).1, sph⟩, inI⟩)
  rw [hom] at bc
  exact (neg_nonpos.mpr hd.le).trans (nonneg_of_mul_nonneg_right bc.le (by positivity))

end MeasureTheory
