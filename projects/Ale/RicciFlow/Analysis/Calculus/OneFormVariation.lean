/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.OneFormPullback
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Parameter variation in a local Maurer–Cartan target

The target is an actual smooth vector-valued one-form on an open subset of a
normed space. No group structure or globally invertible coframe is required.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
variable {P Q E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A true Maurer–Cartan form and the actual time component of a smooth map
force the transverse component to satisfy its parameter variation equation.
The given equation is needed only on the original open parameter tube. -/
theorem hasDerivAt_oneForm_pullback_parameter
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (B : E →L[ℝ] E →L[ℝ] E) {U : Set Q}
    (hMC : ∀ z ∈ U, ∀ u v : Q,
      fderiv ℝ theta z u v - fderiv ℝ theta z v u + B (theta z u) (theta z v) = 0)
    (γ : ℝ × P → Q) (b : ℝ × P → E)
    {S : Set (ℝ × P)} (hS : IsOpen S) (hγ : ContDiffOn ℝ ∞ γ S)
    (hstay : MapsTo γ S U)
    (hode : ∀ q ∈ S, theta (γ q) (fderiv ℝ γ q (1, 0)) = b q)
    {t : ℝ} {x : P} (htx : (t, x) ∈ S) (v : P) :
    HasDerivAt (fun s => theta (γ (s, x)) (fderiv ℝ γ (s, x) (0, v)))
      (fderiv ℝ b (t, x) (0, v) -
        B (b (t, x)) (theta (γ (t, x)) (fderiv ℝ γ (t, x) (0, v)))) t := by
  have hg : ContDiffAt ℝ ∞ γ (t, x) := hγ.contDiffAt (hS.mem_nhds htx)
  have hξ (w : ℝ × P) : ContDiffAt ℝ ∞
      (fun q => theta (γ q) (fderiv ℝ γ q w)) (t, x) :=
    (htheta.contDiffAt.comp (t, x) hg).clm_apply
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  have he : (fun q => theta (γ q) (fderiv ℝ γ q (1, 0))) =ᶠ[𝓝 (t, x)] b := by
    filter_upwards [hS.mem_nhds htx] with q hq
    exact hode q hq
  have hm := (htheta.differentiable (by simp) (γ (t, x))).fderiv_oneForm_pullback_sub
    (hg.of_le (by simp) : ContDiffAt ℝ 2 γ (t, x)) (1, 0) (0, v)
  rw [he.fderiv_eq] at hm
  have hder (u w : Q) :
      fderiv ℝ (fun z => theta z w) (γ (t, x)) u =
        fderiv ℝ theta (γ (t, x)) u w := by
    rw [fderiv_clm_apply (htheta.differentiable (by simp) _) (differentiableAt_const w)]
    simp
  simp only [hder] at hm
  have hmc := hMC _ (hstay htx) (fderiv ℝ γ (t, x) (1, 0))
    (fderiv ℝ γ (t, x) (0, v))
  rw [hode _ htx] at hmc
  have hv := ((hξ (0, v)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  apply hv.congr_deriv
  have heq := eq_neg_of_add_eq_zero_left hmc
  rw [← hm] at heq
  rw [sub_eq_iff_eq_add] at heq
  exact heq.trans (by abel)
