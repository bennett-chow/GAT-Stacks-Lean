/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CoframeRadialVariation
import Mathlib.Analysis.ODE.Gronwall

/-! # Actual operator defect estimate for a local coframe development

Only the original coefficient norm and antisymmetric defect are controlled.
No bounds on individual coefficient derivatives enter the estimate.
-/

noncomputable section
open Set
open scoped ContDiff
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem gronwallBound_zero_mul (K ε a t : ℝ) :
    gronwallBound 0 K (ε * a) t = gronwallBound 0 K ε t * a := by
  by_cases hK : K = 0
  · simp only [hK, gronwallBound_K0]
    ring
  · simp only [gronwallBound_of_K_ne_0 hK]
    ring

/-- The operator norm of the actual transverse residual is bounded by its
radial forcing. All target inverse/coframe identities may remain local. -/
theorem norm_radialResidualMap_le_gronwallBound
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (B : E →L[ℝ] E →L[ℝ] E) (hskew : ∀ a b, B a b = -B b a)
    {V : Set Q} (hMC : ∀ z ∈ V, ∀ u v : Q,
      fderiv ℝ theta z u v - fderiv ℝ theta z v u + B (theta z u) (theta z v) = 0)
    (γ : ℝ × P → Q) (omega : P → P →L[ℝ] E) (homega : ContDiff ℝ ∞ omega)
    {S : Set (ℝ × P)} (hS : IsOpen S) (hγ : ContDiffOn ℝ ∞ γ S)
    (hstay : MapsTo γ S V)
    (hode : ∀ q ∈ S, theta (γ q) (fderiv ℝ γ q (1, 0)) = omega (q.1 • q.2) q.2)
    {U : Set P} (hU : IsOpen U) (z₀ : Q) (hzero : ∀ y ∈ U, γ (0, y) = z₀)
    {x : P} (hx : x ∈ U) (hdomain : ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ S)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hvelocity : ∀ t ∈ Icc (0 : ℝ) 1, ‖omega (t • x) x‖ ≤ M)
    (hdefect : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : P,
      ‖radialDefect B omega (t • x) v x‖ ≤ ε * ‖v‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖((theta (γ (t, x))).comp (fderiv ℝ γ (t, x))).comp
        (ContinuousLinearMap.inr ℝ ℝ P) - t • omega (t • x)‖ ≤
      gronwallBound 0 (‖B‖ * M) ε t := by
  have hK : 0 ≤ ‖B‖ * M := mul_nonneg (norm_nonneg B) hM
  have hC : 0 ≤ gronwallBound 0 (‖B‖ * M) ε t := by
    simpa only [gronwallBound_x0] using (gronwallBound_mono le_rfl hε hK ht.1)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  let W : ℝ → E := fun s => radialResidual theta γ omega s x v
  let F : ℝ → E := fun s => -B (omega (s • x) x) (W s) +
    s • radialDefect B omega (s • x) v x
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt W (F s) s :=
    hasDerivAt_radialResidual theta htheta B hskew hMC γ omega homega
      hS hγ hstay hode (hdomain s hs) v
  have hW : ContinuousOn W (Icc (0 : ℝ) 1) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hinit : ‖W 0‖ ≤ 0 := by
    have hz : W 0 = 0 := radialResidual_zero theta γ hU hx
      ((hγ.contDiffAt (hS.mem_nhds (hdomain 0 (by simp)))).differentiableAt (by simp))
      z₀ hzero omega v
    rw [hz, norm_zero]
  have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖F s‖ ≤ (‖B‖ * M) * ‖W s‖ + ε * ‖v‖ := by
    have hscc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hb : ‖B (omega (s • x) x) (W s)‖ ≤ (‖B‖ * M) * ‖W s‖ :=
      (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hvelocity s hscc) (norm_nonneg B)) (norm_nonneg _))
    have he : ‖s • radialDefect B omega (s • x) v x‖ ≤ ε * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans (hdefect s hscc v)
    exact (norm_add_le _ _).trans (add_le_add (by simpa only [norm_neg] using hb) he)
  have he := norm_le_gronwallBound_of_norm_deriv_right_le hW
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) hinit hbound t ht
  change ‖W t‖ ≤ _
  simpa only [sub_zero, gronwallBound_zero_mul] using he

end LocalCoframe
