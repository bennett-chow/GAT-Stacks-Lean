/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section09
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proof of Section 9 unnumbered theorem: interior bounds from finite energy inequalities

This file proves `GenericTypeI.sec09_finite_energy_interior_bounds`, establishing
`Sec09FiniteEnergyInteriorBoundsStatement` (`paper/generic-type-i.tex`, lines 5660–5691).

Following the manuscript's proof verbatim:
1. For a step from `E_k` (bounded on `[a, h] × Ω_k`) to `E_{k+1}` on `[a + δ, h] × Ω_{k+1}`,
   apply the compact parabolic maximum principle on `[a, h] × closure (Ω_k)` to
   `F(t, x) = (t - a) * ψ(t, x) * E_{k+1}(t, x) + K * E_k(t, x) - M * (t - a)`.
2. At any interior maximum `(t_*, x_*) ∈ (a, h] × Ω_k`, `∂_t F ≥ 0` and `Δ F ≤ 0`, while the
   product rule, Cauchy–Schwarz, the two gradient bounds, and large `K` and `M` force
   `(∂_t - Δ) F(t_*, x_*) < 0`.
3. Hence the maximum is attained at `t = a` or `x ∈ frontier (Ω_k)` (where `(t - a) * ψ = 0`),
   yielding `(t - a) * ψ * E_{k+1} ≤ K * B_k + M * h` and therefore a uniform bound on `E_{k+1}`
   for `t ∈ [a + δ, h]` and `x ∈ Ω_{k+1}`.
4. Iterating over `k = 1, ..., n - 1` with step delay `δ = h0 / (2 * (n - 1))` bounds all
   energies `E_1, ..., E_n` uniformly on `[h / 2, h] × Ω_n` for every `h ∈ [h0, h1]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace GenericTypeI

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private def e3 (j : Fin 3) : R3 := EuclideanSpace.single j 1

private lemma opNorm_ge_sqrt_sum_sq (L : R3 →L[ℝ] ℝ) :
    ∑ j : Fin 3, (L (e3 j)) ^ 2 ≤ ‖L‖ ^ 2 := by
  let w : R3 := ∑ j : Fin 3, L (e3 j) • e3 j
  have hw_coord : ∀ k : Fin 3, w.ofLp k = L (e3 k) := by
    intro k
    simp [w, e3, Pi.single_apply]
  have hw_sq : ‖w‖ ^ 2 = ∑ j : Fin 3, (L (e3 j)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_coord j, Real.norm_eq_abs, sq_abs]
  have hLw : L w = ∑ j : Fin 3, (L (e3 j)) ^ 2 := by
    simp only [w, map_sum, map_smul, smul_eq_mul, sq]
  have hle : ‖w‖ ^ 2 ≤ ‖L‖ * ‖w‖ := by
    calc ‖w‖ ^ 2 = L w := by rw [hw_sq, hLw]
      _ ≤ ‖L w‖ := le_abs_self _
      _ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
  have hw_le : ‖w‖ ≤ ‖L‖ := by
    by_cases h0 : ‖w‖ = 0
    · rw [h0]; exact norm_nonneg L
    · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
      nlinarith
  rw [← hw_sq]
  exact pow_le_pow_left₀ (norm_nonneg w) hw_le 2

private lemma sum_fderiv_mul_le (L M : R3 →L[ℝ] ℝ) :
    |∑ j : Fin 3, L (e3 j) * M (e3 j)| ≤ ‖L‖ * ‖M‖ := by
  let w : R3 := ∑ j : Fin 3, L (e3 j) • e3 j
  let z : R3 := ∑ j : Fin 3, M (e3 j) • e3 j
  have hw_coord : ∀ k : Fin 3, w.ofLp k = L (e3 k) := by
    intro k; simp [w, e3, Pi.single_apply]
  have hz_coord : ∀ k : Fin 3, z.ofLp k = M (e3 k) := by
    intro k; simp [z, e3, Pi.single_apply]
  have hinner : ⟪w, z⟫_ℝ = ∑ j : Fin 3, L (e3 j) * M (e3 j) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_coord j, hz_coord j, RCLike.inner_apply, conj_trivial, mul_comm]
  have hw_le : ‖w‖ ≤ ‖L‖ := by
    have hsq : ‖w‖ ^ 2 ≤ ‖L‖ ^ 2 := by
      have hw_sq : ‖w‖ ^ 2 = ∑ j : Fin 3, (L (e3 j)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw_coord j, Real.norm_eq_abs, sq_abs]
      rw [hw_sq]
      exact opNorm_ge_sqrt_sum_sq L
    nlinarith [norm_nonneg w, norm_nonneg L]
  have hz_le : ‖z‖ ≤ ‖M‖ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖M‖ ^ 2 := by
      have hz_sq : ‖z‖ ^ 2 = ∑ j : Fin 3, (M (e3 j)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hz_coord j, Real.norm_eq_abs, sq_abs]
      rw [hz_sq]
      exact opNorm_ge_sqrt_sum_sq M
    nlinarith [norm_nonneg z, norm_nonneg M]
  calc |∑ j : Fin 3, L (e3 j) * M (e3 j)| = |⟪w, z⟫_ℝ| := by rw [hinner]
    _ ≤ ‖w‖ * ‖z‖ := abs_real_inner_le_norm w z
    _ ≤ ‖L‖ * ‖M‖ := mul_le_mul hw_le hz_le (norm_nonneg z) (norm_nonneg L)

private def lap3 (g : R3 → ℝ) (x : R3) : ℝ :=
  ∑ j : Fin 3, iteratedFDeriv ℝ 2 g x ![e3 j, e3 j]

private lemma contDiffAt_space {f : ℝ → R3 → ℝ} {t : ℝ} {x : R3}
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × R3 => f p.1 p.2) (t, x)) :
    ContDiffAt ℝ ∞ (fun y : R3 => f t y) x :=
  hf.comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_time {f : ℝ → R3 → ℝ} {t : ℝ} {x : R3}
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × R3 => f p.1 p.2) (t, x)) :
    ContDiffAt ℝ ∞ (fun s : ℝ => f s x) t :=
  hf.comp t (contDiffAt_id.prodMk contDiffAt_const)

private lemma hasDerivAt_line (x v : R3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v s := by
  simpa using ((hasDerivAt_id s).smul_const v).const_add x

private lemma eventually_differentiableAt_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ ∞ g x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y := by
  have hg1 : ContDiffAt ℝ (1 : ℕ∞ω) g x := hg.of_le (by simp)
  filter_upwards [hg1.eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

private lemma deriv_line_eventually {g : R3 → ℝ} {x : R3}
    (hg : ContDiffAt ℝ ∞ g x) (v : R3) :
    (fun s : ℝ => deriv (fun r : ℝ => g (x + r • v)) s) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => fderiv ℝ g (x + s • v) v := by
  have hcont : ContinuousAt (fun s : ℝ => x + s • v) 0 :=
    (hasDerivAt_line x v 0).continuousAt
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hev : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v), DifferentiableAt ℝ g y := by
    rw [h0]
    exact eventually_differentiableAt_of_contDiffAt hg
  filter_upwards [hcont.eventually hev] with s hs
  have hcomp : HasDerivAt (fun r : ℝ => g (x + r • v)) (fderiv ℝ g (x + s • v) v) s :=
    hs.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x v s)
  exact hcomp.deriv

private lemma hasDerivAt_fderiv_line {g : R3 → ℝ} {x : R3}
    (hg : ContDiffAt ℝ ∞ g x) (v : R3) :
    HasDerivAt (fun s : ℝ => fderiv ℝ g (x + s • v) v)
      (iteratedFDeriv ℝ 2 g x ![v, v]) 0 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) x :=
      (hg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_right (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hfd0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) (x + (0 : ℝ) • v) := by
    simpa using hfd.hasFDerivAt
  have hcomp1 : HasDerivAt (fun s : ℝ => fderiv ℝ g (x + s • v))
      (fderiv ℝ (fderiv ℝ g) x v) 0 :=
    hfd0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x v 0)
  have hcomp2 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp1
  have hval : iteratedFDeriv ℝ 2 g x ![v, v] = fderiv ℝ (fderiv ℝ g) x v v := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hval]
  simpa [Function.comp_def] using hcomp2

private lemma iteratedFDeriv_two_diag_eq_second_deriv {g : R3 → ℝ} {x : R3}
    (hg : ContDiffAt ℝ ∞ g x) (v : R3) :
    iteratedFDeriv ℝ 2 g x ![v, v] =
      deriv (deriv (fun r : ℝ => g (x + r • v))) 0 := by
  have hev := deriv_line_eventually hg v
  have hhd := (hasDerivAt_fderiv_line hg v).congr_of_eventuallyEq hev
  exact hhd.deriv.symm

private lemma second_deriv_nonpos_of_isLocalMax_real {φ : ℝ → ℝ}
    (hmax : IsLocalMax φ 0) (hφ : ContDiffAt ℝ ∞ φ 0) :
    deriv (deriv φ) 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  have hdiff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ s :=
    eventually_differentiableAt_of_contDiffAt hφ
  have hd_diff : DifferentiableAt ℝ (deriv φ) 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) 0 :=
      (hφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_right (by norm_num)
    have hf : DifferentiableAt ℝ (fun s => fderiv ℝ φ s 1) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp 0
        (h1.differentiableAt (by norm_num))
    exact hf
  have hslope := hd_diff.hasDerivAt.tendsto_slope_zero_right
  have hd_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < deriv φ s := by
    have hpos_slope : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s⁻¹ • (deriv φ (0 + s) - deriv φ 0) :=
      hslope.eventually (Ioi_mem_nhds hlt)
    filter_upwards [hpos_slope, self_mem_nhdsWithin] with s hs hsp
    have hsp' : (0 : ℝ) < s := hsp
    rw [zero_add, hd0, sub_zero, smul_eq_mul] at hs
    exact pos_of_mul_pos_right hs (inv_pos.mpr hsp').le
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hd_pos
  rcases hd_pos with ⟨ε₁, hε₁, h1⟩
  have hmax_ev : ∀ᶠ s in 𝓝 (0 : ℝ), φ s ≤ φ 0 := hmax
  rw [Metric.eventually_nhds_iff] at hmax_ev hdiff_ev
  rcases hmax_ev with ⟨ε₂, hε₂, h2⟩
  rcases hdiff_ev with ⟨ε₃, hε₃, h3⟩
  let r : ℝ := min (min ε₁ ε₂) ε₃ / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < ε₁ := by
    have : min (min ε₁ ε₂) ε₃ ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp [r]; linarith
  have hr_lt2 : r < ε₂ := by
    have : min (min ε₁ ε₂) ε₃ ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [r]; linarith
  have hr_lt3 : r < ε₃ := by
    have : min (min ε₁ ε₂) ε₃ ≤ ε₃ := min_le_right _ _
    dsimp [r]; linarith
  have hcont_Icc : ContinuousOn φ (Icc 0 r) := by
    intro s hs
    have hdist : dist s 0 < ε₃ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hr_lt3
    exact (h3 hdist).continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ φ (Ioo 0 r) := by
    intro s hs
    have hdist : dist s 0 < ε₃ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
      exact lt_trans hs.2 hr_lt3
    exact (h3 hdist).differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope φ hr_pos hcont_Icc hdiff_Ioo
  have hφr : φ r ≤ φ 0 := h2 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_pos.le]; exact hr_lt2)
  have hle0 : deriv φ c ≤ 0 := by
    rw [hce, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφr) hr_pos.le
  have hgt0 : 0 < deriv φ c := h1 (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]
    exact lt_trans hc.2 hr_lt1) hc.1
  linarith

private lemma lap3_nonpos_of_isLocalMax {g : R3 → ℝ} {x : R3}
    (hmax : IsLocalMax g x) (hg : ContDiffAt ℝ ∞ g x) :
    lap3 g x ≤ 0 := by
  unfold lap3
  refine Finset.sum_nonpos fun j _ => ?_
  rw [iteratedFDeriv_two_diag_eq_second_deriv hg (e3 j)]
  have h0 : x + (0 : ℝ) • e3 j = x := by simp
  have hline_cd : ContDiffAt ℝ ∞ (fun r : ℝ => g (x + r • e3 j)) 0 := by
    have hlin : ContDiff ℝ ∞ (fun r : ℝ => x + r • e3 j) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hg0 : ContDiffAt ℝ ∞ g (x + (0 : ℝ) • e3 j) := by rwa [h0]
    exact hg0.comp (0 : ℝ) hlin.contDiffAt
  have hline_max : IsLocalMax (fun r : ℝ => g (x + r • e3 j)) 0 := by
    have hcont : ContinuousAt (fun r : ℝ => x + r • e3 j) 0 :=
      (hasDerivAt_line x (e3 j) 0).continuousAt
    have hev : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • e3 j), g y ≤ g x := by rwa [h0]
    filter_upwards [hcont.eventually hev] with r hr
    simpa [h0] using hr
  exact second_deriv_nonpos_of_isLocalMax_real hline_max hline_cd

private lemma deriv_nonneg_of_isMaxOn_Icc {φ : ℝ → ℝ} {a h t₀ : ℝ}
    (hat : a < t₀) (hth : t₀ ≤ h) (hmax : IsMaxOn φ (Icc a h) t₀)
    (hdiff : DifferentiableAt ℝ φ t₀) :
    0 ≤ deriv φ t₀ := by
  have hslope := hdiff.hasDerivAt.tendsto_slope_zero_left
  have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 ≤ s⁻¹ • (φ (t₀ + s) - φ t₀) := by
    have hIoo : Ioo (a - t₀) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (sub_neg.mpr hat)
    filter_upwards [hIoo] with s hs
    have hmem : t₀ + s ∈ Icc a h := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hle : φ (t₀ + s) ≤ φ t₀ := hmax hmem
    rw [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.2.le) (sub_nonpos.mpr hle)
  exact ge_of_tendsto hslope hev

private lemma lap3_add {u v : R3 → ℝ} {x : R3}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    lap3 (fun y => u y + v y) x = lap3 u x + lap3 v x := by
  unfold lap3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_diag_eq_second_deriv (hu.add hv) (e3 j),
    iteratedFDeriv_two_diag_eq_second_deriv hu (e3 j),
    iteratedFDeriv_two_diag_eq_second_deriv hv (e3 j)]
  have h0 : x + (0 : ℝ) • e3 j = x := by simp
  have h1 : (fun s => deriv (fun r => u (x + r • e3 j) + v (x + r • e3 j)) s) =ᶠ[𝓝 (0 : ℝ)]
      fun s => fderiv ℝ u (x + s • e3 j) (e3 j) + fderiv ℝ v (x + s • e3 j) (e3 j) := by
    have hcont : ContinuousAt (fun s : ℝ => x + s • e3 j) 0 :=
      (hasDerivAt_line x (e3 j) 0).continuousAt
    have hev : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • e3 j), DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ v y := by
      rw [h0]
      exact (eventually_differentiableAt_of_contDiffAt hu).and
        (eventually_differentiableAt_of_contDiffAt hv)
    filter_upwards [hcont.eventually hev] with s ⟨hsu, hsv⟩
    have hdu := hsu.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x (e3 j) s)
    have hdv := hsv.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x (e3 j) s)
    exact (hdu.add hdv).deriv
  have h2 := ((hasDerivAt_fderiv_line hu (e3 j)).add
    (hasDerivAt_fderiv_line hv (e3 j))).congr_of_eventuallyEq h1
  rw [h2.deriv, iteratedFDeriv_two_diag_eq_second_deriv hu (e3 j),
    iteratedFDeriv_two_diag_eq_second_deriv hv (e3 j)]

private lemma lap3_const_mul {u : R3 → ℝ} {x : R3} (c : ℝ) (hu : ContDiffAt ℝ ∞ u x) :
    lap3 (fun y => c * u y) x = c * lap3 u x := by
  unfold lap3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_diag_eq_second_deriv (contDiffAt_const.mul hu) (e3 j),
    iteratedFDeriv_two_diag_eq_second_deriv hu (e3 j)]
  have h0 : x + (0 : ℝ) • e3 j = x := by simp
  have h1 : (fun s => deriv (fun r => c * u (x + r • e3 j)) s) =ᶠ[𝓝 (0 : ℝ)]
      fun s => c * fderiv ℝ u (x + s • e3 j) (e3 j) := by
    have hcont : ContinuousAt (fun s : ℝ => x + s • e3 j) 0 :=
      (hasDerivAt_line x (e3 j) 0).continuousAt
    have hevu : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • e3 j), DifferentiableAt ℝ u y := by
      rw [h0]
      exact eventually_differentiableAt_of_contDiffAt hu
    filter_upwards [hcont.eventually hevu] with s hsu
    have hdu := hsu.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x (e3 j) s)
    exact (hdu.const_mul c).deriv
  have h2 := ((hasDerivAt_fderiv_line hu (e3 j)).const_mul c).congr_of_eventuallyEq h1
  rw [h2.deriv, iteratedFDeriv_two_diag_eq_second_deriv hu (e3 j)]

private lemma lap3_const (c : ℝ) (x : R3) : lap3 (fun _ : R3 => c) x = 0 := by
  unfold lap3
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [iteratedFDeriv_two_diag_eq_second_deriv contDiffAt_const (e3 j)]
  simp

private lemma lap3_mul {u v : R3 → ℝ} {x : R3}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    lap3 (fun y => u y * v y) x =
      lap3 u x * v x + 2 * (∑ j : Fin 3, fderiv ℝ u x (e3 j) * fderiv ℝ v x (e3 j)) +
        u x * lap3 v x := by
  unfold lap3
  have hterm : ∀ j : Fin 3,
      iteratedFDeriv ℝ 2 (fun y => u y * v y) x ![e3 j, e3 j] =
        iteratedFDeriv ℝ 2 u x ![e3 j, e3 j] * v x +
          2 * (fderiv ℝ u x (e3 j) * fderiv ℝ v x (e3 j)) +
          u x * iteratedFDeriv ℝ 2 v x ![e3 j, e3 j] := by
    intro j
    rw [iteratedFDeriv_two_diag_eq_second_deriv (hu.mul hv) (e3 j)]
    have h0 : x + (0 : ℝ) • e3 j = x := by simp
    have h1 : (fun s => deriv (fun r => u (x + r • e3 j) * v (x + r • e3 j)) s) =ᶠ[𝓝 (0 : ℝ)]
        fun s => fderiv ℝ u (x + s • e3 j) (e3 j) * v (x + s • e3 j) +
          u (x + s • e3 j) * fderiv ℝ v (x + s • e3 j) (e3 j) := by
      have hcont : ContinuousAt (fun s : ℝ => x + s • e3 j) 0 :=
        (hasDerivAt_line x (e3 j) 0).continuousAt
      have hev : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • e3 j),
          DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ v y := by
        rw [h0]
        exact (eventually_differentiableAt_of_contDiffAt hu).and
          (eventually_differentiableAt_of_contDiffAt hv)
      filter_upwards [hcont.eventually hev] with s ⟨hsu, hsv⟩
      have hdu := hsu.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x (e3 j) s)
      have hdv := hsv.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x (e3 j) s)
      exact (hdu.mul hdv).deriv
    have hdu0 : HasDerivAt (fun s => u (x + s • e3 j)) (fderiv ℝ u x (e3 j)) (0 : ℝ) := by
      have hfu : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e3 j) := by
        simpa [h0] using (hu.differentiableAt (by simp)).hasFDerivAt
      exact hfu.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x (e3 j) 0)
    have hdv0 : HasDerivAt (fun s => v (x + s • e3 j)) (fderiv ℝ v x (e3 j)) (0 : ℝ) := by
      have hfv : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • e3 j) := by
        simpa [h0] using (hv.differentiableAt (by simp)).hasFDerivAt
      exact hfv.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x (e3 j) 0)
    have hd2u := hasDerivAt_fderiv_line hu (e3 j)
    have hd2v := hasDerivAt_fderiv_line hv (e3 j)
    have hprod := ((hd2u.mul hdv0).add (hdu0.mul hd2v)).congr_of_eventuallyEq h1
    rw [hprod.deriv]
    simp only [zero_smul, add_zero]
    ring
  calc ∑ j : Fin 3, iteratedFDeriv ℝ 2 (fun y => u y * v y) x ![e3 j, e3 j]
      = ∑ j : Fin 3, (iteratedFDeriv ℝ 2 u x ![e3 j, e3 j] * v x +
          2 * (fderiv ℝ u x (e3 j) * fderiv ℝ v x (e3 j)) +
          u x * iteratedFDeriv ℝ 2 v x ![e3 j, e3 j]) :=
        Finset.sum_congr rfl fun j _ => hterm j
    _ = (∑ j : Fin 3, iteratedFDeriv ℝ 2 u x ![e3 j, e3 j]) * v x +
          2 * (∑ j : Fin 3, fderiv ℝ u x (e3 j) * fderiv ℝ v x (e3 j)) +
          u x * (∑ j : Fin 3, iteratedFDeriv ℝ 2 v x ![e3 j, e3 j]) := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

private lemma finite_energy_step_algebra
    {h τ c Cprev Ccurr Bprev K M ψv Ec En Ep dψ dEc dEp mix : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ h) (hc : 0 < c)
    (hCprev : 0 ≤ Cprev) (hCcurr : 0 ≤ Ccurr) (hK_nn : 0 ≤ K)
    (hψ0 : 0 ≤ ψv) (hψ1 : ψv ≤ 1)
    (hEc0 : 0 ≤ Ec) (hEn0 : 0 ≤ En) (hEp_le : Ep ≤ Bprev)
    (hKc : K * c = 1 + h * (Cprev + Ccurr + 2 * Cprev * Ccurr ^ 2 / c))
    (hM_eq : M = h * Ccurr + K * Cprev * (1 + Bprev) + 1)
    (hparab : 0 ≤ ψv * Ec + τ * Ec * dψ + τ * ψv * dEc - 2 * τ * mix + K * dEp - M)
    (habs_mix : -mix ≤ Real.sqrt (Cprev * ψv) * (Ccurr * Real.sqrt (Ec * En)))
    (hdψ_le : dψ ≤ Cprev)
    (hdEc_le : dEc ≤ -c * En + Ccurr * (1 + Ec))
    (hdEp_le : dEp ≤ -c * Ec + Cprev * (1 + Ep)) : False := by
  have hmix :
      -2 * τ * mix ≤ (c / 2) * τ * ψv * En + (2 * Cprev * Ccurr ^ 2 / c) * τ * Ec := by
    let A : ℝ := Real.sqrt ((c / 2) * τ * ψv * En)
    let B : ℝ := Real.sqrt ((2 * Cprev * Ccurr ^ 2 / c) * τ * Ec)
    have hA2 : A ^ 2 = (c / 2) * τ * ψv * En := Real.sq_sqrt (by positivity)
    have hB2 : B ^ 2 = (2 * Cprev * Ccurr ^ 2 / c) * τ * Ec := Real.sq_sqrt (by positivity)
    have hAB : 2 * A * B ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hL_nn : 0 ≤ A * B := by positivity
    have hR_nn : 0 ≤ τ * (Real.sqrt (Cprev * ψv) * (Ccurr * Real.sqrt (Ec * En))) := by positivity
    have hsq_eq : (A * B) ^ 2 =
        (τ * (Real.sqrt (Cprev * ψv) * (Ccurr * Real.sqrt (Ec * En)))) ^ 2 := by
      rw [mul_pow, hA2, hB2, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hc.ne']
    have hAB_eq : A * B = τ * (Real.sqrt (Cprev * ψv) * (Ccurr * Real.sqrt (Ec * En))) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left habs_mix (show 0 ≤ 2 * τ by linarith)
    linarith
  have hψ_term : τ * Ec * dψ ≤ τ * Cprev * Ec := by
    have h1 := mul_le_mul_of_nonneg_left hdψ_le (show 0 ≤ τ * Ec by positivity)
    linarith
  have hpde_c := mul_le_mul_of_nonneg_left hdEc_le (show 0 ≤ τ * ψv by positivity)
  have hpde_p := mul_le_mul_of_nonneg_left hdEp_le hK_nn
  have hEn_drop : -((c / 2) * τ * ψv * En) ≤ 0 := by
    have : 0 ≤ (c / 2) * τ * ψv * En := by positivity
    linarith
  have hτCprev : τ * Cprev ≤ h * Cprev := mul_le_mul_of_nonneg_right hτ_le hCprev
  have hτψCcurr : τ * ψv * Ccurr ≤ h * Ccurr := by
    calc τ * ψv * Ccurr ≤ τ * 1 * Ccurr := by gcongr
      _ = τ * Ccurr := by ring
      _ ≤ h * Ccurr := mul_le_mul_of_nonneg_right hτ_le hCcurr
  have hτquad : (2 * Cprev * Ccurr ^ 2 / c) * τ ≤ (2 * Cprev * Ccurr ^ 2 / c) * h :=
    mul_le_mul_of_nonneg_left hτ_le (by positivity)
  have hcoeff_E :
      ψv + τ * Cprev + τ * ψv * Ccurr + (2 * Cprev * Ccurr ^ 2 / c) * τ - K * c ≤ 0 := by
    linarith
  have hE_drop :
      (ψv + τ * Cprev + τ * ψv * Ccurr + (2 * Cprev * Ccurr ^ 2 / c) * τ - K * c) * Ec ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_E hEc0
  have hEp_term : K * Cprev * (1 + Ep) ≤ K * Cprev * (1 + Bprev) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

private def stepK (h1 c Cprev Ccurr : ℝ) : ℝ :=
  (1 + h1 * (Cprev + Ccurr + 2 * Cprev * Ccurr ^ 2 / c)) / c

private def stepM (h1 c Cprev Ccurr Bprev : ℝ) : ℝ :=
  h1 * Ccurr + stepK h1 c Cprev Ccurr * Cprev * (1 + Bprev) + 1

private def stepBound (h1 δ c Cprev Ccurr Bprev : ℝ) : ℝ :=
  (stepK h1 c Cprev Ccurr * Bprev + stepM h1 c Cprev Ccurr Bprev * h1) / δ

private lemma stepK_nonneg {h1 c Cprev Ccurr : ℝ}
    (hh1 : 0 ≤ h1) (hc : 0 < c) (hCprev : 0 ≤ Cprev) (hCcurr : 0 ≤ Ccurr) :
    0 ≤ stepK h1 c Cprev Ccurr := by
  unfold stepK
  positivity

private lemma stepM_pos {h1 c Cprev Ccurr Bprev : ℝ}
    (hh1 : 0 ≤ h1) (hc : 0 < c) (hCprev : 0 ≤ Cprev) (hCcurr : 0 ≤ Ccurr) (hBprev : 0 ≤ Bprev) :
    0 < stepM h1 c Cprev Ccurr Bprev := by
  unfold stepM
  have hK : 0 ≤ stepK h1 c Cprev Ccurr := stepK_nonneg hh1 hc hCprev hCcurr
  have hterm : 0 ≤ h1 * Ccurr + stepK h1 c Cprev Ccurr * Cprev * (1 + Bprev) := by positivity
  linarith

private lemma stepBound_nonneg {h1 δ c Cprev Ccurr Bprev : ℝ}
    (hh1 : 0 ≤ h1) (hδ : 0 < δ) (hc : 0 < c)
    (hCprev : 0 ≤ Cprev) (hCcurr : 0 ≤ Ccurr) (hBprev : 0 ≤ Bprev) :
    0 ≤ stepBound h1 δ c Cprev Ccurr Bprev := by
  unfold stepBound
  have hK : 0 ≤ stepK h1 c Cprev Ccurr := stepK_nonneg hh1 hc hCprev hCcurr
  have hM : 0 ≤ stepM h1 c Cprev Ccurr Bprev :=
    (stepM_pos hh1 hc hCprev hCcurr hBprev).le
  positivity

private lemma finite_energy_step_bound
    {h h1 a δ c Cprev Ccurr Bprev : ℝ}
    {Ωprev Ωnext : Set R3}
    {Eprev Ecurr Enext ψ : ℝ → R3 → ℝ}
    (ha0 : 0 ≤ a) (hδ : 0 < δ) (hah : a + δ ≤ h) (hhh1 : h ≤ h1)
    (hc : 0 < c) (hCprev : 0 ≤ Cprev) (hCcurr : 0 ≤ Ccurr) (hBprev : 0 ≤ Bprev)
    (hΩopen : IsOpen Ωprev) (hΩbdd : Bornology.IsBounded Ωprev) (hΩsub : Ωnext ⊆ Ωprev)
    (hEprev_nn : ∀ t x, 0 ≤ Eprev t x)
    (hEcurr_nn : ∀ t x, 0 ≤ Ecurr t x)
    (hEnext_nn : ∀ t x, 0 ≤ Enext t x)
    (hEprev_cd : ∀ t x, ContDiffAt ℝ ∞ (fun p : ℝ × R3 => Eprev p.1 p.2) (t, x))
    (hEcurr_cd : ∀ t x, ContDiffAt ℝ ∞ (fun p : ℝ × R3 => Ecurr p.1 p.2) (t, x))
    (hEprev_bd : ∀ t x, t ∈ Icc a h → x ∈ Ωprev → Eprev t x ≤ Bprev)
    (hpde_prev : ∀ t x, t ∈ Icc 0 h → x ∈ Ωprev →
      deriv (fun s => Eprev s x) t - lap3 (Eprev t) x ≤
        -c * Ecurr t x + Cprev * (1 + Eprev t x))
    (hpde_curr : ∀ t x, t ∈ Icc 0 h → x ∈ Ωprev →
      deriv (fun s => Ecurr s x) t - lap3 (Ecurr t) x ≤
        -c * Enext t x + Ccurr * (1 + Ecurr t x))
    (hgrad_curr : ∀ t x, t ∈ Icc 0 h → x ∈ Ωprev →
      ‖fderiv ℝ (Ecurr t) x‖ ≤ Ccurr * Real.sqrt (Ecurr t x * Enext t x))
    (hψ_cd : ContDiff ℝ ∞ (fun p : ℝ × R3 => ψ p.1 p.2))
    (hψ_rng : ∀ t x, t ∈ Icc 0 h → 0 ≤ ψ t x ∧ ψ t x ≤ 1)
    (hψ_one : ∀ t x, t ∈ Icc 0 h → x ∈ Ωnext → ψ t x = 1)
    (hψ_zero : ∀ t x, t ∈ Icc 0 h → x ∉ Ωprev → ψ t x = 0)
    (hψ_grad : ∀ t x, t ∈ Icc 0 h → ‖fderiv ℝ (ψ t) x‖ ^ 2 ≤ Cprev * ψ t x)
    (hψ_pde : ∀ t x, t ∈ Icc 0 h → |deriv (fun s => ψ s x) t - lap3 (ψ t) x| ≤ Cprev) :
    ∀ t x, t ∈ Icc (a + δ) h → x ∈ Ωnext →
      Ecurr t x ≤ stepBound h1 δ c Cprev Ccurr Bprev := by
  by_cases hne : Ωprev.Nonempty
  · have hh1_nn : 0 ≤ h1 := by linarith
    have hK_cpt : IsCompact (Icc a h ×ˢ closure Ωprev) :=
      isCompact_Icc.prod hΩbdd.isCompact_closure
    have hK_ne : (Icc a h ×ˢ closure Ωprev).Nonempty :=
      ⟨(a, hne.some), ⟨le_rfl, by linarith⟩, subset_closure hne.some_mem⟩
    have hEprev_cl : ∀ t x, t ∈ Icc a h → x ∈ closure Ωprev → Eprev t x ≤ Bprev := by
      intro t x ht hx
      have hcont : Continuous (fun y : R3 => Eprev t y) :=
        continuous_iff_continuousAt.mpr fun y => (contDiffAt_space (hEprev_cd t y)).continuousAt
      have hmem : closure Ωprev ⊆ {y : R3 | Eprev t y ≤ Bprev} :=
        closure_minimal (fun y hy => hEprev_bd t y ht hy)
          (isClosed_le hcont continuous_const)
      exact hmem hx
    let K : ℝ := stepK h1 c Cprev Ccurr
    have hK_nn : 0 ≤ K := stepK_nonneg hh1_nn hc hCprev hCcurr
    let M : ℝ := stepM h1 c Cprev Ccurr Bprev
    have hM_pos : 0 < M := stepM_pos hh1_nn hc hCprev hCcurr hBprev
    let F : ℝ × R3 → ℝ := fun p =>
      (p.1 - a) * ψ p.1 p.2 * Ecurr p.1 p.2 + K * Eprev p.1 p.2 - M * (p.1 - a)
    have hF_cont : Continuous F := by
      have hEcurr_c : Continuous (fun p : ℝ × R3 => Ecurr p.1 p.2) :=
        continuous_iff_continuousAt.mpr fun p => (hEcurr_cd p.1 p.2).continuousAt
      have hEprev_c : Continuous (fun p : ℝ × R3 => Eprev p.1 p.2) :=
        continuous_iff_continuousAt.mpr fun p => (hEprev_cd p.1 p.2).continuousAt
      exact (((continuous_fst.sub continuous_const).mul hψ_cd.continuous).mul hEcurr_c).add
        (continuous_const.mul hEprev_c) |>.sub
        (continuous_const.mul (continuous_fst.sub continuous_const))
    obtain ⟨⟨t₀, x₀⟩, hmem₀, hmax₀⟩ := hK_cpt.exists_isMaxOn hK_ne hF_cont.continuousOn
    have hF_bd : F (t₀, x₀) ≤ K * Bprev := by
      by_cases hint : a < t₀ ∧ x₀ ∈ Ωprev
      · exfalso
        have ht₀_Icc : t₀ ∈ Icc 0 h := ⟨by linarith [hmem₀.1.1], hmem₀.1.2⟩
        have hτ_pos : 0 < t₀ - a := sub_pos.mpr hint.1
        have hτ_le : t₀ - a ≤ h1 := by linarith [hmem₀.1.2]
        have hψ0 : 0 ≤ ψ t₀ x₀ := (hψ_rng t₀ x₀ ht₀_Icc).1
        have hψ1 : ψ t₀ x₀ ≤ 1 := (hψ_rng t₀ x₀ ht₀_Icc).2
        have hEcurr0 : 0 ≤ Ecurr t₀ x₀ := hEcurr_nn t₀ x₀
        have hEnext0 : 0 ≤ Enext t₀ x₀ := hEnext_nn t₀ x₀
        have hEprev_le : Eprev t₀ x₀ ≤ Bprev := hEprev_bd t₀ x₀ hmem₀.1 hint.2
        -- Time derivative of F at (t₀, x₀) is nonnegative.
        have htime_max : IsMaxOn (fun t => F (t, x₀)) (Icc a h) t₀ := by
          intro t ht
          exact hmax₀ ⟨ht, hmem₀.2⟩
        have hψ_t : DifferentiableAt ℝ (fun s => ψ s x₀) t₀ :=
          (contDiffAt_time hψ_cd.contDiffAt).differentiableAt (by simp)
        have hEc_t : DifferentiableAt ℝ (fun s => Ecurr s x₀) t₀ :=
          (contDiffAt_time (hEcurr_cd t₀ x₀)).differentiableAt (by simp)
        have hEp_t : DifferentiableAt ℝ (fun s => Eprev s x₀) t₀ :=
          (contDiffAt_time (hEprev_cd t₀ x₀)).differentiableAt (by simp)
        have hFt_hasDeriv : HasDerivAt (fun s => F (s, x₀))
            ((1 * ψ t₀ x₀ + (t₀ - a) * deriv (fun s => ψ s x₀) t₀) * Ecurr t₀ x₀ +
              ((t₀ - a) * ψ t₀ x₀) * deriv (fun s => Ecurr s x₀) t₀ +
              K * deriv (fun s => Eprev s x₀) t₀ - M * 1) t₀ := by
          have hd_sub : HasDerivAt (fun s : ℝ => s - a) 1 t₀ :=
            (hasDerivAt_id t₀).sub_const a
          have hd1 := (hd_sub.mul hψ_t.hasDerivAt).mul hEc_t.hasDerivAt
          have hd2 := hEp_t.hasDerivAt.const_mul K
          have hd3 := hd_sub.const_mul M
          exact (hd1.add hd2).sub hd3
        have hFt_nonneg : 0 ≤ deriv (fun s => F (s, x₀)) t₀ :=
          deriv_nonneg_of_isMaxOn_Icc hint.1 hmem₀.1.2 htime_max hFt_hasDeriv.differentiableAt
        rw [hFt_hasDeriv.deriv] at hFt_nonneg
        -- Spatial Laplacian of F at (t₀, x₀) is nonpositive.
        have hspace_max : IsLocalMax (fun y => F (t₀, y)) x₀ := by
          filter_upwards [hΩopen.mem_nhds hint.2] with y hy
          exact hmax₀ ⟨hmem₀.1, subset_closure hy⟩
        have hψ_x : ContDiffAt ℝ ∞ (ψ t₀) x₀ := contDiffAt_space hψ_cd.contDiffAt
        have hEc_x : ContDiffAt ℝ ∞ (Ecurr t₀) x₀ := contDiffAt_space (hEcurr_cd t₀ x₀)
        have hEp_x : ContDiffAt ℝ ∞ (Eprev t₀) x₀ := contDiffAt_space (hEprev_cd t₀ x₀)
        have hFx_cd : ContDiffAt ℝ ∞ (fun y => F (t₀, y)) x₀ := by
          change ContDiffAt ℝ ∞
            (fun y => (t₀ - a) * ψ t₀ y * Ecurr t₀ y + K * Eprev t₀ y - M * (t₀ - a)) x₀
          exact ((contDiffAt_const.mul hψ_x).mul hEc_x).add (contDiffAt_const.mul hEp_x) |>.sub
            contDiffAt_const
        have hFx_lap_nonpos : lap3 (fun y => F (t₀, y)) x₀ ≤ 0 :=
          lap3_nonpos_of_isLocalMax hspace_max hFx_cd
        have hFx_lap_eq : lap3 (fun y => F (t₀, y)) x₀ =
            (t₀ - a) * (lap3 (ψ t₀) x₀ * Ecurr t₀ x₀ +
              2 * (∑ j : Fin 3, fderiv ℝ (ψ t₀) x₀ (e3 j) * fderiv ℝ (Ecurr t₀) x₀ (e3 j)) +
              ψ t₀ x₀ * lap3 (Ecurr t₀) x₀) +
            K * lap3 (Eprev t₀) x₀ := by
          have hsub_eq : (fun y : R3 => F (t₀, y)) =
              fun y => ((t₀ - a) * (ψ t₀ y * Ecurr t₀ y) + K * Eprev t₀ y) + (-M * (t₀ - a)) := by
            funext y; dsimp [F]; ring
          rw [hsub_eq,
            lap3_add ((contDiffAt_const.mul (hψ_x.mul hEc_x)).add (contDiffAt_const.mul hEp_x))
              contDiffAt_const,
            lap3_const, add_zero,
            lap3_add (contDiffAt_const.mul (hψ_x.mul hEc_x)) (contDiffAt_const.mul hEp_x),
            lap3_const_mul (t₀ - a) (hψ_x.mul hEc_x),
            lap3_const_mul K hEp_x,
            lap3_mul hψ_x hEc_x]
        rw [hFx_lap_eq] at hFx_lap_nonpos
        -- Combine (∂_t - Δ) F(t₀, x₀) ≥ 0 with the PDE and gradient bounds.
        have hparab_nonneg :
            0 ≤ ψ t₀ x₀ * Ecurr t₀ x₀ +
              (t₀ - a) * Ecurr t₀ x₀ * (deriv (fun s => ψ s x₀) t₀ - lap3 (ψ t₀) x₀) +
              (t₀ - a) * ψ t₀ x₀ * (deriv (fun s => Ecurr s x₀) t₀ - lap3 (Ecurr t₀) x₀) -
              2 * (t₀ - a) *
                (∑ j : Fin 3, fderiv ℝ (ψ t₀) x₀ (e3 j) * fderiv ℝ (Ecurr t₀) x₀ (e3 j)) +
              K * (deriv (fun s => Eprev s x₀) t₀ - lap3 (Eprev t₀) x₀) - M := by
          linarith
        -- Bound the mixed gradient term via Cauchy-Schwarz and finish by scalar algebra.
        have hcs : |∑ j : Fin 3, fderiv ℝ (ψ t₀) x₀ (e3 j) * fderiv ℝ (Ecurr t₀) x₀ (e3 j)| ≤
            ‖fderiv ℝ (ψ t₀) x₀‖ * ‖fderiv ℝ (Ecurr t₀) x₀‖ :=
          sum_fderiv_mul_le (fderiv ℝ (ψ t₀) x₀) (fderiv ℝ (Ecurr t₀) x₀)
        have hgradψ : ‖fderiv ℝ (ψ t₀) x₀‖ ≤ Real.sqrt (Cprev * ψ t₀ x₀) := by
          have h2 := Real.sqrt_le_sqrt (hψ_grad t₀ x₀ ht₀_Icc)
          rwa [Real.sqrt_sq (norm_nonneg _)] at h2
        have habs_mix :
            -(∑ j : Fin 3, fderiv ℝ (ψ t₀) x₀ (e3 j) * fderiv ℝ (Ecurr t₀) x₀ (e3 j)) ≤
              Real.sqrt (Cprev * ψ t₀ x₀) * (Ccurr * Real.sqrt (Ecurr t₀ x₀ * Enext t₀ x₀)) := by
          calc -(∑ j : Fin 3, fderiv ℝ (ψ t₀) x₀ (e3 j) * fderiv ℝ (Ecurr t₀) x₀ (e3 j))
              ≤ |∑ j : Fin 3, fderiv ℝ (ψ t₀) x₀ (e3 j) * fderiv ℝ (Ecurr t₀) x₀ (e3 j)| :=
                neg_le_abs _
            _ ≤ ‖fderiv ℝ (ψ t₀) x₀‖ * ‖fderiv ℝ (Ecurr t₀) x₀‖ := hcs
            _ ≤ Real.sqrt (Cprev * ψ t₀ x₀) * (Ccurr * Real.sqrt (Ecurr t₀ x₀ * Enext t₀ x₀)) :=
                mul_le_mul hgradψ (hgrad_curr t₀ x₀ ht₀_Icc hint.2)
                  (norm_nonneg _) (Real.sqrt_nonneg _)
        have hKc : K * c = 1 + h1 * (Cprev + Ccurr + 2 * Cprev * Ccurr ^ 2 / c) := by
          dsimp [K, stepK]
          exact div_mul_cancel₀ _ hc.ne'
        exact finite_energy_step_algebra (h := h1) hτ_pos hτ_le hc hCprev hCcurr hK_nn hψ0 hψ1
          hEcurr0 hEnext0 hEprev_le hKc rfl hparab_nonneg habs_mix
          (abs_le.mp (hψ_pde t₀ x₀ ht₀_Icc)).2
          (hpde_curr t₀ x₀ ht₀_Icc hint.2)
          (hpde_prev t₀ x₀ ht₀_Icc hint.2)
      · have hzero : (t₀ - a) * ψ t₀ x₀ * Ecurr t₀ x₀ = 0 := by
          by_cases ht : t₀ = a
          · rw [ht, sub_self, zero_mul, zero_mul]
          · have hlt : a < t₀ := lt_of_le_of_ne hmem₀.1.1 (Ne.symm ht)
            have hx : x₀ ∉ Ωprev := fun h => hint ⟨hlt, h⟩
            have ht₀_Icc : t₀ ∈ Icc 0 h := ⟨by linarith [hmem₀.1.1], hmem₀.1.2⟩
            rw [hψ_zero t₀ x₀ ht₀_Icc hx, mul_zero, zero_mul]
        have hEp0 : Eprev t₀ x₀ ≤ Bprev := hEprev_cl t₀ x₀ hmem₀.1 hmem₀.2
        have hMτ : 0 ≤ M * (t₀ - a) := mul_nonneg hM_pos.le (sub_nonneg.mpr hmem₀.1.1)
        have hKEp : K * Eprev t₀ x₀ ≤ K * Bprev := mul_le_mul_of_nonneg_left hEp0 hK_nn
        dsimp [F]
        linarith
    intro t x ht hx
    have ht_ah : t ∈ Icc a h := ⟨by linarith [ht.1], ht.2⟩
    have ht_0h : t ∈ Icc 0 h := ⟨by linarith [ht.1], ht.2⟩
    have hF_le : F (t, x) ≤ K * Bprev :=
      le_trans (hmax₀ ⟨ht_ah, subset_closure (hΩsub hx)⟩) hF_bd
    have hψ1 : ψ t x = 1 := hψ_one t x ht_0h hx
    have hEp_nn : 0 ≤ K * Eprev t x := mul_nonneg hK_nn (hEprev_nn t x)
    have hM_le : M * (t - a) ≤ M * h1 := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM_pos.le
    have hprod : (t - a) * Ecurr t x ≤ K * Bprev + M * h1 := by
      dsimp [F] at hF_le
      rw [hψ1, mul_one] at hF_le
      linarith
    have hδ_le : δ * Ecurr t x ≤ (t - a) * Ecurr t x :=
      mul_le_mul_of_nonneg_right (by linarith [ht.1]) (hEcurr_nn t x)
    exact (le_div_iff₀' hδ).mpr (le_trans hδ_le hprod)
  · intro t x _ hx
    exact absurd ⟨x, hΩsub hx⟩ hne

/-- Unconditional proof of the Euclidean special case of the Section 9 stand-alone theorem
(`paper/generic-type-i.tex`, lines 5660–5691). -/
theorem sec09_finite_energy_interior_bounds_euclidean :
    Sec09FiniteEnergyInteriorBoundsEuclideanStatement := by
  intro h0 h1 hh0 hh01 n c C B hc hC
  have hh1_nn : 0 ≤ h1 := by linarith
  by_cases hn1 : n ≤ 1
  · refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left 1 B), ?_⟩
    intro h hh0h _ E Ω _ _ _ _ hE1_bd _ _ _ i hi hin t x ht hx
    have hi1 : i = 1 := by omega
    have hn_eq : n = 1 := by omega
    subst hi1
    subst hn_eq
    have ht0h : t ∈ Icc 0 h := ⟨by linarith [ht.1], ht.2⟩
    exact le_trans (hE1_bd t x ht0h hx) (le_max_right 1 B)
  · have hn2 : 2 ≤ n := by omega
    let δ : ℝ := h0 / (2 * ((n - 1 : ℕ) : ℝ))
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hδ_pos : 0 < δ := by positivity
    let Bseq : ℕ → ℝ := Nat.rec (max 0 B) fun m Bm =>
      if m = 0 then max 0 B else stepBound h1 δ c (C m) (C (m + 1)) Bm
    have hBseq_nn : ∀ k : ℕ, k ≤ n → 0 ≤ Bseq k := by
      intro k hk
      induction k with
      | zero => exact le_max_left 0 B
      | succ m ih =>
        dsimp [Bseq]
        split_ifs with hm0
        · exact le_max_left 0 B
        · exact stepBound_nonneg hh1_nn hδ_pos hc (hC m (by omega) (by omega))
            (hC (m + 1) (by omega) hk) (ih (by omega))
    let Cfin : ℝ := 1 + ∑ i ∈ Finset.Icc 1 n, Bseq i
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, Bseq i :=
      Finset.sum_nonneg fun i hi => hBseq_nn i (Finset.mem_Icc.mp hi).2
    refine ⟨Cfin, by linarith, ?_⟩
    intro h hh0h hhh1 E Ω hΩ_prop hΩ_sub hE_nn hE_cd hE1_bd hpde hgrad hcut
    have hΩ_mono : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ n → Ω j ⊆ Ω i := by
      intro i j hi hij hjn
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hkeq : i = k + 1
        · subst hkeq; exact Subset.rfl
        · exact Subset.trans (hΩ_sub k (by omega) (by omega)) (ih (by omega) (by omega))
    have hind : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ t x, t ∈ Icc (((k - 1 : ℕ) : ℝ) * δ) h → x ∈ Ω k → E k t x ≤ Bseq k := by
      intro k hk hkn
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          intro t x ht hx
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul] at ht
          exact le_trans (hE1_bd t x ht hx) (le_max_right 0 B)
        · have hm1 : 1 ≤ m := by omega
          have hmn : m < n := by omega
          have hBm := ih hm1 (le_of_lt hmn)
          obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_zero, hψ_grad, hψ_pde⟩ := hcut m hm1 hmn
          have ha_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) * δ := by positivity
          have ha_step : ((m - 1 : ℕ) : ℝ) * δ + δ = (m : ℝ) * δ := by
            have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              have : (m - 1) + 1 = m := by omega
              exact_mod_cast this
            rw [← hcast]
            ring
          have ha_le : ((m - 1 : ℕ) : ℝ) * δ + δ ≤ h := by
            rw [ha_step]
            have hm_le : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show m ≤ n - 1 by omega)
            have hprod : ((n - 1 : ℕ) : ℝ) * δ = h0 / 2 := by
              dsimp [δ]
              field_simp [hn1_pos.ne']
            calc (m : ℝ) * δ ≤ ((n - 1 : ℕ) : ℝ) * δ :=
                  mul_le_mul_of_nonneg_right hm_le hδ_pos.le
              _ = h0 / 2 := hprod
              _ ≤ h := by linarith
          have hsub_prev : Ω m ⊆ Ω (max 1 (m - 1)) :=
            hΩ_mono (le_max_left 1 (m - 1)) (by omega) (le_of_lt hmn)
          have hmax_m : max 1 (m + 1 - 1) = m := by omega
          have hstep := finite_energy_step_bound
            (h := h) (h1 := h1) (a := ((m - 1 : ℕ) : ℝ) * δ) (δ := δ) (c := c)
            (Cprev := C m) (Ccurr := C (m + 1)) (Bprev := Bseq m)
            (Ωprev := Ω m) (Ωnext := Ω (m + 1))
            (Eprev := E m) (Ecurr := E (m + 1)) (Enext := E (m + 2)) (ψ := ψ)
            ha_nn hδ_pos ha_le hhh1 hc (hC m hm1 (le_of_lt hmn)) (hC (m + 1) (by omega) hkn)
            (hBseq_nn m (le_of_lt hmn))
            (hΩ_prop m hm1 (le_of_lt hmn)).1 (hΩ_prop m hm1 (le_of_lt hmn)).2 (hΩ_sub m hm1 hmn)
            (fun t x => hE_nn m t x hm1 (by omega))
            (fun t x => hE_nn (m + 1) t x (by omega) (by omega))
            (fun t x => hE_nn (m + 2) t x (by omega) (by omega))
            (fun t x => hE_cd m t x hm1 (le_of_lt hmn))
            (fun t x => hE_cd (m + 1) t x (by omega) hkn)
            hBm
            (fun t x ht hx => hpde m hm1 (le_of_lt hmn) t x ht (hsub_prev hx))
            (fun t x ht hx => by
              have h1' := hpde (m + 1) (by omega) hkn t x ht
              rw [hmax_m] at h1'
              exact h1' hx)
            (fun t x ht hx => by
              have h1' := hgrad (m + 1) (by omega) hkn t x ht
              rw [hmax_m] at h1'
              exact h1' hx)
            hψ_cd hψ_rng hψ_one hψ_zero hψ_grad hψ_pde
          intro t x ht hx
          rw [Nat.add_sub_cancel, ← ha_step] at ht
          have hBseq_succ : Bseq (m + 1) = stepBound h1 δ c (C m) (C (m + 1)) (Bseq m) := by
            change (if m = 0 then max 0 B else stepBound h1 δ c (C m) (C (m + 1)) (Bseq m)) = _
            simp [hm0]
          rw [hBseq_succ]
          exact hstep t x ht hx
    intro i hi hin t x ht hx
    have hi_le_half : ((i - 1 : ℕ) : ℝ) * δ ≤ h / 2 := by
      have hm_le : ((i - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i - 1 ≤ n - 1 by omega)
      have hprod : ((n - 1 : ℕ) : ℝ) * δ = h0 / 2 := by
        dsimp [δ]
        field_simp [hn1_pos.ne']
      calc ((i - 1 : ℕ) : ℝ) * δ ≤ ((n - 1 : ℕ) : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hm_le hδ_pos.le
        _ = h0 / 2 := hprod
        _ ≤ h / 2 := by linarith
    have ht_i : t ∈ Icc (((i - 1 : ℕ) : ℝ) * δ) h := ⟨le_trans hi_le_half ht.1, ht.2⟩
    have hx_i : x ∈ Ω i := hΩ_mono hi hin le_rfl hx
    have hle_Bi : E i t x ≤ Bseq i := hind i hi hin t x ht_i hx_i
    have hBi_le_sum : Bseq i ≤ ∑ j ∈ Finset.Icc 1 n, Bseq j :=
      Finset.single_le_sum (fun j hj => hBseq_nn j (Finset.mem_Icc.mp hj).2)
        (Finset.mem_Icc.mpr ⟨hi, hin⟩)
    dsimp [Cfin]
    linarith

section GeometricManifold

universe u

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold

private abbrev I3 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

private def leviCivitaFamily
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold I3 ∞ N]
    (g : ℝ → SmoothRiemannianMetric I3 N) :
    MetricConnectionFamily (I := I3) (M := N) ℝ where
  metric := g
  connection := fun t => Connection.leviCivitaConnection (I := I3) (g t)
  metricCompatible := fun t => Connection.leviCivitaConnection_isMetricCompatible (I := I3) (g t)

private lemma finite_energy_step_bound_manifold
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold I3 ∞ N] [T2Space N]
    {g : ℝ → SmoothRiemannianMetric I3 N}
    {h h1 a δ c Cprev Ccurr Bprev : ℝ}
    {Ωprev Ωnext : Set N}
    {Eprev Ecurr Enext ψ : ℝ → N → ℝ}
    (ha0 : 0 ≤ a) (hδ : 0 < δ) (hah : a + δ ≤ h) (hhh1 : h ≤ h1)
    (hc : 0 < c) (hCprev : 0 ≤ Cprev) (hCcurr : 0 ≤ Ccurr) (hBprev : 0 ≤ Bprev)
    (hΩopen : IsOpen Ωprev) (hΩcpt : IsCompact (closure Ωprev)) (hΩsub : Ωnext ⊆ Ωprev)
    (hEprev_nn : ∀ t x, 0 ≤ Eprev t x)
    (hEcurr_nn : ∀ t x, 0 ≤ Ecurr t x)
    (hEnext_nn : ∀ t x, 0 ≤ Enext t x)
    (hEprev_cd : ContMDiff (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × N => Eprev p.1 p.2))
    (hEcurr_cd : ContMDiff (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × N => Ecurr p.1 p.2))
    (hEprev_bd : ∀ t x, t ∈ Icc a h → x ∈ Ωprev → Eprev t x ≤ Bprev)
    (hpde_prev : ∀ t x, t ∈ Icc a h → x ∈ Ωprev →
      deriv (fun s => Eprev s x) t -
        Operator.laplacian (I := I3) (Connection.leviCivitaConnection (I := I3) (g t)) (g t)
          (Eprev t) x ≤
        -c * Ecurr t x + Cprev * (1 + Eprev t x))
    (hpde_curr : ∀ t x, t ∈ Icc a h → x ∈ Ωprev →
      deriv (fun s => Ecurr s x) t -
        Operator.laplacian (I := I3) (Connection.leviCivitaConnection (I := I3) (g t)) (g t)
          (Ecurr t) x ≤
        -c * Enext t x + Ccurr * (1 + Ecurr t x))
    (hgrad_curr : ∀ t x, t ∈ Icc a h → x ∈ Ωprev →
      Real.sqrt ((g t).inner x
        (Operator.gradientFun (I := I3) (g t) (Ecurr t) x)
        (Operator.gradientFun (I := I3) (g t) (Ecurr t) x)) ≤
        Ccurr * Real.sqrt (Ecurr t x * Enext t x))
    (hψ_cd : ContMDiff (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × N => ψ p.1 p.2))
    (hψ_rng : ∀ t x, t ∈ Icc a h → 0 ≤ ψ t x ∧ ψ t x ≤ 1)
    (hψ_one : ∀ t x, t ∈ Icc a h → x ∈ Ωnext → ψ t x = 1)
    (hψ_zero : ∀ t x, t ∈ Icc a h → x ∉ Ωprev → ψ t x = 0)
    (hψ_grad : ∀ t x, t ∈ Icc a h →
      (g t).inner x
        (Operator.gradientFun (I := I3) (g t) (ψ t) x)
        (Operator.gradientFun (I := I3) (g t) (ψ t) x) ≤ Cprev * ψ t x)
    (hψ_pde : ∀ t x, t ∈ Icc a h →
      |deriv (fun s => ψ s x) t -
        Operator.laplacian (I := I3) (Connection.leviCivitaConnection (I := I3) (g t)) (g t)
          (ψ t) x| ≤ Cprev) :
    ∀ t x, t ∈ Icc (a + δ) h → x ∈ Ωnext →
      Ecurr t x ≤ stepBound h1 δ c Cprev Ccurr Bprev := by
  by_cases hne : Ωprev.Nonempty
  · let G : MetricConnectionFamily (I := I3) (M := N) ℝ := leviCivitaFamily g
    have hh1_nn : 0 ≤ h1 := by linarith
    have hK_cpt : IsCompact (Icc a h ×ˢ closure Ωprev) := isCompact_Icc.prod hΩcpt
    have hK_ne : (Icc a h ×ˢ closure Ωprev).Nonempty :=
      ⟨(a, hne.some), ⟨le_rfl, by linarith⟩, subset_closure hne.some_mem⟩
    have hEprev_cl : ∀ t x, t ∈ Icc a h → x ∈ closure Ωprev → Eprev t x ≤ Bprev := by
      intro t x ht hx
      have hcont : Continuous (fun y : N => Eprev t y) :=
        hEprev_cd.continuous.comp (continuous_const.prodMk continuous_id)
      have hmem : closure Ωprev ⊆ {y : N | Eprev t y ≤ Bprev} :=
        closure_minimal (fun y hy => hEprev_bd t y ht hy)
          (isClosed_le hcont continuous_const)
      exact hmem hx
    let K : ℝ := stepK h1 c Cprev Ccurr
    have hK_nn : 0 ≤ K := stepK_nonneg hh1_nn hc hCprev hCcurr
    let M : ℝ := stepM h1 c Cprev Ccurr Bprev
    have hM_pos : 0 < M := stepM_pos hh1_nn hc hCprev hCcurr hBprev
    let F : ℝ × N → ℝ := fun p =>
      (p.1 - a) * ψ p.1 p.2 * Ecurr p.1 p.2 + K * Eprev p.1 p.2 - M * (p.1 - a)
    have hF_cont : Continuous F := by
      exact (((continuous_fst.sub continuous_const).mul hψ_cd.continuous).mul
        hEcurr_cd.continuous).add (continuous_const.mul hEprev_cd.continuous) |>.sub
        (continuous_const.mul (continuous_fst.sub continuous_const))
    obtain ⟨⟨t₀, x₀⟩, hmem₀, hmax₀⟩ := hK_cpt.exists_isMaxOn hK_ne hF_cont.continuousOn
    have hF_bd : F (t₀, x₀) ≤ K * Bprev := by
      by_cases hint : a < t₀ ∧ x₀ ∈ Ωprev
      · exfalso
        have ht₀_Icc : t₀ ∈ Icc a h := hmem₀.1
        have hτ_pos : 0 < t₀ - a := sub_pos.mpr hint.1
        have hτ_le : t₀ - a ≤ h1 := by linarith [hmem₀.1.2]
        have hψ0 : 0 ≤ ψ t₀ x₀ := (hψ_rng t₀ x₀ ht₀_Icc).1
        have hψ1 : ψ t₀ x₀ ≤ 1 := (hψ_rng t₀ x₀ ht₀_Icc).2
        have hEcurr0 : 0 ≤ Ecurr t₀ x₀ := hEcurr_nn t₀ x₀
        have hEnext0 : 0 ≤ Enext t₀ x₀ := hEnext_nn t₀ x₀
        have hEprev_le : Eprev t₀ x₀ ≤ Bprev := hEprev_bd t₀ x₀ hmem₀.1 hint.2
        have htime_max : IsMaxOn (fun t => F (t, x₀)) (Icc a h) t₀ := fun t ht =>
          hmax₀ ⟨ht, hmem₀.2⟩
        have hslice_time : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I3) ∞ (fun s : ℝ => (s, x₀)) :=
          contMDiff_id.prodMk contMDiff_const
        have hψ_t : DifferentiableAt ℝ (fun s => ψ s x₀) t₀ :=
          ((contMDiff_iff_contDiff.mp (hψ_cd.comp hslice_time)).differentiable
            (by simp)) t₀
        have hEc_t : DifferentiableAt ℝ (fun s => Ecurr s x₀) t₀ :=
          ((contMDiff_iff_contDiff.mp (hEcurr_cd.comp hslice_time)).differentiable
            (by simp)) t₀
        have hEp_t : DifferentiableAt ℝ (fun s => Eprev s x₀) t₀ :=
          ((contMDiff_iff_contDiff.mp (hEprev_cd.comp hslice_time)).differentiable
            (by simp)) t₀
        have hFt_hasDeriv : HasDerivAt (fun s => F (s, x₀))
            ((1 * ψ t₀ x₀ + (t₀ - a) * deriv (fun s => ψ s x₀) t₀) * Ecurr t₀ x₀ +
              ((t₀ - a) * ψ t₀ x₀) * deriv (fun s => Ecurr s x₀) t₀ +
              K * deriv (fun s => Eprev s x₀) t₀ - M * 1) t₀ := by
          have hd_sub : HasDerivAt (fun s : ℝ => s - a) 1 t₀ :=
            (hasDerivAt_id t₀).sub_const a
          have hd1 := (hd_sub.mul hψ_t.hasDerivAt).mul hEc_t.hasDerivAt
          have hd2 := hEp_t.hasDerivAt.const_mul K
          have hd3 := hd_sub.const_mul M
          exact (hd1.add hd2).sub hd3
        have hFt_nonneg : 0 ≤ deriv (fun s => F (s, x₀)) t₀ :=
          deriv_nonneg_of_isMaxOn_Icc hint.1 hmem₀.1.2 htime_max hFt_hasDeriv.differentiableAt
        rw [hFt_hasDeriv.deriv] at hFt_nonneg
        have hspace_max : IsLocalMax (fun y => F (t₀, y)) x₀ := by
          filter_upwards [hΩopen.mem_nhds hint.2] with y hy
          exact hmax₀ ⟨hmem₀.1, subset_closure hy⟩
        have hslice_sp : ContMDiff I3 (𝓘(ℝ, ℝ).prod I3) ∞ (fun y : N => (t₀, y)) :=
          contMDiff_const.prodMk contMDiff_id
        have hψ_x : ContMDiff I3 𝓘(ℝ, ℝ) ∞ (ψ t₀) := hψ_cd.comp hslice_sp
        have hEc_x : ContMDiff I3 𝓘(ℝ, ℝ) ∞ (Ecurr t₀) := hEcurr_cd.comp hslice_sp
        have hEp_x : ContMDiff I3 𝓘(ℝ, ℝ) ∞ (Eprev t₀) := hEprev_cd.comp hslice_sp
        have hψEc_x : ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun y => ψ t₀ y * Ecurr t₀ y) := hψ_x.mul hEc_x
        have h1_x : ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun y => (t₀ - a) * (ψ t₀ y * Ecurr t₀ y)) :=
          contMDiff_const.mul hψEc_x
        have h2_x : ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun y => K * Eprev t₀ y) :=
          contMDiff_const.mul hEp_x
        have h12_x : ContMDiff I3 𝓘(ℝ, ℝ) ∞
            (fun y => (t₀ - a) * (ψ t₀ y * Ecurr t₀ y) + K * Eprev t₀ y) := h1_x.add h2_x
        have hFx_cd : ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun y => F (t₀, y)) := by
          have heq : (fun y : N => F (t₀, y)) =
              fun y => ((t₀ - a) * (ψ t₀ y * Ecurr t₀ y) + K * Eprev t₀ y) -
                (fun _ => M * (t₀ - a)) y := by
            funext y; dsimp [F]; ring
          rw [heq]
          exact h12_x.sub contMDiff_const
        have hFx_lap_nonpos : laplacianAt (I := I3) G t₀ (fun y => F (t₀, y)) x₀ ≤ 0 :=
          laplacianAt_nonpos_at_spatial_max (I := I3) G t₀ hspace_max hFx_cd
        have hmd : ∀ {f : N → ℝ}, ContMDiff I3 𝓘(ℝ, ℝ) ∞ f →
            ∀ y : N, MDifferentiableAt I3 𝓘(ℝ, ℝ) f y := fun hf y =>
          hf.mdifferentiable (by simp) y
        have hgr : ∀ {f : N → ℝ}, ContMDiff I3 𝓘(ℝ, ℝ) ∞ f →
            ∀ y : N, MDiffAt (T% fun z : N => Operator.gradientFun (I := I3) (G.metric t₀) f z) y :=
          fun hf y => Operator.gradientFun_mdiffAt (I := I3) (G.metric t₀) hf y
        have hFx_lap_eq : laplacianAt (I := I3) G t₀ (fun y => F (t₀, y)) x₀ =
            (t₀ - a) * (ψ t₀ x₀ * laplacianAt (I := I3) G t₀ (Ecurr t₀) x₀ +
              Ecurr t₀ x₀ * laplacianAt (I := I3) G t₀ (ψ t₀) x₀ +
              2 * (g t₀).inner x₀
                (Operator.gradientFun (I := I3) (g t₀) (ψ t₀) x₀)
                (Operator.gradientFun (I := I3) (g t₀) (Ecurr t₀) x₀)) +
            K * laplacianAt (I := I3) G t₀ (Eprev t₀) x₀ := by
          have heq : (fun y : N => F (t₀, y)) =
              fun y => ((t₀ - a) * (ψ t₀ y * Ecurr t₀ y) + K * Eprev t₀ y) -
                (fun _ => M * (t₀ - a)) y := by
            funext y; dsimp [F]; ring
          rw [heq,
            laplacianAt_sub (I := I3) G t₀ (hmd h12_x) (hmd contMDiff_const)
              (hgr h12_x x₀) (hgr contMDiff_const x₀)]
          have hconst0 : laplacianAt (I := I3) G t₀ (fun _ : N => M * (t₀ - a)) x₀ = 0 :=
            Operator.laplacian_const (I := I3) (G.connection t₀) (G.metric t₀) (M * (t₀ - a)) x₀
          rw [hconst0, sub_zero,
            laplacianAt_add (I := I3) G t₀ (hmd h1_x) (hmd h2_x) (hgr h1_x x₀) (hgr h2_x x₀)]
          have hsm1 : (fun y : N => (t₀ - a) * (ψ t₀ y * Ecurr t₀ y)) =
              (t₀ - a) • (fun y : N => ψ t₀ y * Ecurr t₀ y) := rfl
          have hsm2 : (fun y : N => K * Eprev t₀ y) = K • (Eprev t₀) := rfl
          rw [hsm1, hsm2,
            laplacianAt_smul (I := I3) G t₀ (t₀ - a) (hmd hψEc_x) (hgr hψEc_x x₀),
            laplacianAt_smul (I := I3) G t₀ K (hmd hEp_x) (hgr hEp_x x₀),
            laplacianAt_mul_of_scalarRegular (I := I3) G t₀ (hmd hψ_x) (hmd hEc_x)
              (hgr hψ_x) (hgr hEc_x)]
          rfl
        rw [hFx_lap_eq] at hFx_lap_nonpos
        have hparab_nonneg :
            0 ≤ ψ t₀ x₀ * Ecurr t₀ x₀ +
              (t₀ - a) * Ecurr t₀ x₀ *
                (deriv (fun s => ψ s x₀) t₀ - laplacianAt (I := I3) G t₀ (ψ t₀) x₀) +
              (t₀ - a) * ψ t₀ x₀ *
                (deriv (fun s => Ecurr s x₀) t₀ - laplacianAt (I := I3) G t₀ (Ecurr t₀) x₀) -
              2 * (t₀ - a) *
                (g t₀).inner x₀
                  (Operator.gradientFun (I := I3) (g t₀) (ψ t₀) x₀)
                  (Operator.gradientFun (I := I3) (g t₀) (Ecurr t₀) x₀) +
              K * (deriv (fun s => Eprev s x₀) t₀ - laplacianAt (I := I3) G t₀ (Eprev t₀) x₀) -
              M := by
          linarith
        have hcs := Riemannian.abs_inner_le_sqrt_mul_sqrt (I := I3) (g t₀) x₀
          (Operator.gradientFun (I := I3) (g t₀) (ψ t₀) x₀)
          (Operator.gradientFun (I := I3) (g t₀) (Ecurr t₀) x₀)
        have hgradψ :
            Real.sqrt ((g t₀).inner x₀
              (Operator.gradientFun (I := I3) (g t₀) (ψ t₀) x₀)
              (Operator.gradientFun (I := I3) (g t₀) (ψ t₀) x₀)) ≤
            Real.sqrt (Cprev * ψ t₀ x₀) :=
          Real.sqrt_le_sqrt (hψ_grad t₀ x₀ ht₀_Icc)
        have habs_mix :
            -((g t₀).inner x₀
              (Operator.gradientFun (I := I3) (g t₀) (ψ t₀) x₀)
              (Operator.gradientFun (I := I3) (g t₀) (Ecurr t₀) x₀)) ≤
            Real.sqrt (Cprev * ψ t₀ x₀) * (Ccurr * Real.sqrt (Ecurr t₀ x₀ * Enext t₀ x₀)) := by
          calc -((g t₀).inner x₀ _ _) ≤ |(g t₀).inner x₀ _ _| := neg_le_abs _
            _ ≤ Real.sqrt ((g t₀).inner x₀ _ _) * Real.sqrt ((g t₀).inner x₀ _ _) := hcs
            _ ≤ Real.sqrt (Cprev * ψ t₀ x₀) * (Ccurr * Real.sqrt (Ecurr t₀ x₀ * Enext t₀ x₀)) :=
                mul_le_mul hgradψ (hgrad_curr t₀ x₀ ht₀_Icc hint.2)
                  (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hKc : K * c = 1 + h1 * (Cprev + Ccurr + 2 * Cprev * Ccurr ^ 2 / c) := by
          dsimp [K, stepK]
          exact div_mul_cancel₀ _ hc.ne'
        exact finite_energy_step_algebra (h := h1) hτ_pos hτ_le hc hCprev hCcurr hK_nn hψ0 hψ1
          hEcurr0 hEnext0 hEprev_le hKc rfl hparab_nonneg habs_mix
          (abs_le.mp (hψ_pde t₀ x₀ ht₀_Icc)).2
          (hpde_curr t₀ x₀ ht₀_Icc hint.2)
          (hpde_prev t₀ x₀ ht₀_Icc hint.2)
      · have hzero : (t₀ - a) * ψ t₀ x₀ * Ecurr t₀ x₀ = 0 := by
          by_cases ht : t₀ = a
          · rw [ht, sub_self, zero_mul, zero_mul]
          · have hlt : a < t₀ := lt_of_le_of_ne hmem₀.1.1 (Ne.symm ht)
            have hx : x₀ ∉ Ωprev := fun h => hint ⟨hlt, h⟩
            have ht₀_Icc : t₀ ∈ Icc a h := hmem₀.1
            rw [hψ_zero t₀ x₀ ht₀_Icc hx, mul_zero, zero_mul]
        have hEp0 : Eprev t₀ x₀ ≤ Bprev := hEprev_cl t₀ x₀ hmem₀.1 hmem₀.2
        have hMτ : 0 ≤ M * (t₀ - a) := mul_nonneg hM_pos.le (sub_nonneg.mpr hmem₀.1.1)
        have hKEp : K * Eprev t₀ x₀ ≤ K * Bprev := mul_le_mul_of_nonneg_left hEp0 hK_nn
        dsimp [F]
        linarith
    intro t x ht hx
    have ht_ah : t ∈ Icc a h := ⟨by linarith [ht.1], ht.2⟩
    have hF_le : F (t, x) ≤ K * Bprev :=
      le_trans (hmax₀ ⟨ht_ah, subset_closure (hΩsub hx)⟩) hF_bd
    have hψ1 : ψ t x = 1 := hψ_one t x ht_ah hx
    have hEp_nn : 0 ≤ K * Eprev t x := mul_nonneg hK_nn (hEprev_nn t x)
    have hM_le : M * (t - a) ≤ M * h1 := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM_pos.le
    have hprod : (t - a) * Ecurr t x ≤ K * Bprev + M * h1 := by
      dsimp [F] at hF_le
      rw [hψ1, mul_one] at hF_le
      linarith
    have hδ_le : δ * Ecurr t x ≤ (t - a) * Ecurr t x :=
      mul_le_mul_of_nonneg_right (by linarith [ht.1]) (hEcurr_nn t x)
    exact (le_div_iff₀' hδ).mpr (le_trans hδ_le hprod)
  · intro t x _ hx
    exact absurd ⟨x, hΩsub hx⟩ hne

/-- Unconditional proof of the fixed-constant geometric special case of the Section 9
stand-alone theorem (`Sec09FiniteEnergyInteriorBoundsFixedCStatement`). -/
theorem sec09_finite_energy_interior_bounds_fixedC :
    Sec09FiniteEnergyInteriorBoundsFixedCStatement.{u} := by
  intro h0 h1 hh0 hh01 n c C B hc hC
  have hh1_nn : 0 ≤ h1 := by linarith
  by_cases hn1 : n ≤ 1
  · refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left 1 B), ?_⟩
    intro N _ _ _ _ g h hh0h _ E Ω _ _ _ _ hE1_bd _ _ _ i hi hin t x ht hx
    have hi1 : i = 1 := by omega
    have hn_eq : n = 1 := by omega
    subst hi1
    subst hn_eq
    have ht0h : t ∈ Icc 0 h := ⟨by linarith [ht.1], ht.2⟩
    exact le_trans (hE1_bd t x ht0h hx) (le_max_right 1 B)
  · have hn2 : 2 ≤ n := by omega
    let δ : ℝ := h0 / (2 * ((n - 1 : ℕ) : ℝ))
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hδ_pos : 0 < δ := by positivity
    let Bseq : ℕ → ℝ := Nat.rec (max 0 B) fun m Bm =>
      if m = 0 then max 0 B else stepBound h1 δ c (C m) (C (m + 1)) Bm
    have hBseq_nn : ∀ k : ℕ, k ≤ n → 0 ≤ Bseq k := by
      intro k hk
      induction k with
      | zero => exact le_max_left 0 B
      | succ m ih =>
        dsimp [Bseq]
        split_ifs with hm0
        · exact le_max_left 0 B
        · exact stepBound_nonneg hh1_nn hδ_pos hc (hC m (by omega) (by omega))
            (hC (m + 1) (by omega) hk) (ih (by omega))
    let Cfin : ℝ := 1 + ∑ i ∈ Finset.Icc 1 n, Bseq i
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, Bseq i :=
      Finset.sum_nonneg fun i hi => hBseq_nn i (Finset.mem_Icc.mp hi).2
    refine ⟨Cfin, by linarith, ?_⟩
    intro N _ _ _ _ g h hh0h hhh1 E Ω hΩ_prop hΩ_sub hE_nn hE_cd hE1_bd hpde hgrad hcut
    have hΩ_mono : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ n → Ω j ⊆ Ω i := by
      intro i j hi hij hjn
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hkeq : i = k + 1
        · subst hkeq; exact Subset.rfl
        · exact Subset.trans (hΩ_sub k (by omega) (by omega)) (ih (by omega) (by omega))
    have hind : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ t x, t ∈ Icc (((k - 1 : ℕ) : ℝ) * δ) h → x ∈ Ω k → E k t x ≤ Bseq k := by
      intro k hk hkn
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          intro t x ht hx
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul] at ht
          exact le_trans (hE1_bd t x ht hx) (le_max_right 0 B)
        · have hm1 : 1 ≤ m := by omega
          have hmn : m < n := by omega
          have hBm := ih hm1 (le_of_lt hmn)
          obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_zero, hψ_grad, hψ_pde⟩ := hcut m hm1 hmn
          have ha_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) * δ := by positivity
          have ha_step : ((m - 1 : ℕ) : ℝ) * δ + δ = (m : ℝ) * δ := by
            have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              have : (m - 1) + 1 = m := by omega
              exact_mod_cast this
            rw [← hcast]
            ring
          have ha_le : ((m - 1 : ℕ) : ℝ) * δ + δ ≤ h := by
            rw [ha_step]
            have hm_le : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show m ≤ n - 1 by omega)
            have hprod : ((n - 1 : ℕ) : ℝ) * δ = h0 / 2 := by
              dsimp [δ]
              field_simp [hn1_pos.ne']
            calc (m : ℝ) * δ ≤ ((n - 1 : ℕ) : ℝ) * δ :=
                  mul_le_mul_of_nonneg_right hm_le hδ_pos.le
              _ = h0 / 2 := hprod
              _ ≤ h := by linarith
          have hsub_prev : Ω m ⊆ Ω (max 1 (m - 1)) :=
            hΩ_mono (le_max_left 1 (m - 1)) (by omega) (le_of_lt hmn)
          have hmax_m : max 1 (m + 1 - 1) = m := by omega
          have hstep := finite_energy_step_bound_manifold
            (g := g) (h := h) (h1 := h1) (a := ((m - 1 : ℕ) : ℝ) * δ) (δ := δ) (c := c)
            (Cprev := C m) (Ccurr := C (m + 1)) (Bprev := Bseq m)
            (Ωprev := Ω m) (Ωnext := Ω (m + 1))
            (Eprev := E m) (Ecurr := E (m + 1)) (Enext := E (m + 2)) (ψ := ψ)
            ha_nn hδ_pos ha_le hhh1 hc (hC m hm1 (le_of_lt hmn)) (hC (m + 1) (by omega) hkn)
            (hBseq_nn m (le_of_lt hmn))
            (hΩ_prop m hm1 (le_of_lt hmn)).1 (hΩ_prop m hm1 (le_of_lt hmn)).2 (hΩ_sub m hm1 hmn)
            (fun t x => hE_nn m t x hm1 (by omega))
            (fun t x => hE_nn (m + 1) t x (by omega) (by omega))
            (fun t x => hE_nn (m + 2) t x (by omega) (by omega))
            (hE_cd m hm1 (le_of_lt hmn))
            (hE_cd (m + 1) (by omega) hkn)
            hBm
            (fun t x ht hx =>
              hpde m hm1 (le_of_lt hmn) t x ⟨le_trans ha_nn ht.1, ht.2⟩ (hsub_prev hx))
            (fun t x ht hx => by
              have h1' := hpde (m + 1) (by omega) hkn t x ⟨le_trans ha_nn ht.1, ht.2⟩
              rw [hmax_m] at h1'
              exact h1' hx)
            (fun t x ht hx => by
              have h1' := hgrad (m + 1) (by omega) hkn t x ⟨le_trans ha_nn ht.1, ht.2⟩
              rw [hmax_m] at h1'
              exact h1' hx)
            hψ_cd
            (fun t x ht => hψ_rng t x ⟨le_trans ha_nn ht.1, ht.2⟩)
            (fun t x ht hx => hψ_one t x ⟨le_trans ha_nn ht.1, ht.2⟩ hx)
            (fun t x ht hx => hψ_zero t x ⟨le_trans ha_nn ht.1, ht.2⟩ hx)
            (fun t x ht => hψ_grad t x ⟨le_trans ha_nn ht.1, ht.2⟩)
            (fun t x ht => hψ_pde t x ⟨le_trans ha_nn ht.1, ht.2⟩)
          intro t x ht hx
          rw [Nat.add_sub_cancel, ← ha_step] at ht
          have hBseq_succ : Bseq (m + 1) = stepBound h1 δ c (C m) (C (m + 1)) (Bseq m) := by
            change (if m = 0 then max 0 B else stepBound h1 δ c (C m) (C (m + 1)) (Bseq m)) = _
            simp [hm0]
          rw [hBseq_succ]
          exact hstep t x ht hx
    intro i hi hin t x ht hx
    have hi_le_half : ((i - 1 : ℕ) : ℝ) * δ ≤ h / 2 := by
      have hm_le : ((i - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i - 1 ≤ n - 1 by omega)
      have hprod : ((n - 1 : ℕ) : ℝ) * δ = h0 / 2 := by
        dsimp [δ]
        field_simp [hn1_pos.ne']
      calc ((i - 1 : ℕ) : ℝ) * δ ≤ ((n - 1 : ℕ) : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hm_le hδ_pos.le
        _ = h0 / 2 := hprod
        _ ≤ h / 2 := by linarith
    have ht_i : t ∈ Icc (((i - 1 : ℕ) : ℝ) * δ) h := ⟨le_trans hi_le_half ht.1, ht.2⟩
    have hx_i : x ∈ Ω i := hΩ_mono hi hin le_rfl hx
    have hle_Bi : E i t x ≤ Bseq i := hind i hi hin t x ht_i hx_i
    have hBi_le_sum : Bseq i ≤ ∑ j ∈ Finset.Icc 1 n, Bseq j :=
      Finset.single_le_sum (fun j hj => hBseq_nn j (Finset.mem_Icc.mp hj).2)
        (Finset.mem_Icc.mpr ⟨hi, hin⟩)
    dsimp [Cfin]
    linarith

/-- Unconditional proof of the full inductive geometric Riemannian-manifold Section 9 stand-alone
theorem (`paper/generic-type-i.tex`, lines 5660–5715): at step `i`, the differential inequality
and gradient constants `C i M` may depend on the preceding energy bounds `M 1, ..., M (i - 1)`
obtained after positive time delays, and `Cfin` depends only on `(h0, h1, n, c, C, Ccut, B)`. -/
theorem sec09_finite_energy_interior_bounds : Sec09FiniteEnergyInteriorBoundsStatement.{u} := by
  intro h0 h1 hh0 hh01 n c C Ccut B hc hC hCcut
  have hh1_nn : 0 ≤ h1 := by linarith
  by_cases hn1 : n ≤ 1
  · refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left 1 B), ?_⟩
    intro N _ _ _ _ g h hh0h _ E Ω _ _ _ _ hE1_bd _ _ _ i hi hin t x ht hx
    have hi1 : i = 1 := by omega
    have hn_eq : n = 1 := by omega
    subst hi1
    subst hn_eq
    have ht0h : t ∈ Icc 0 h := ⟨by linarith [ht.1], ht.2⟩
    exact le_trans (hE1_bd t x ht0h hx) (le_max_right 1 B)
  · have hn2 : 2 ≤ n := by omega
    let δ : ℝ := h0 / (2 * ((n - 1 : ℕ) : ℝ))
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hδ_pos : 0 < δ := by positivity
    let prefixVec : ℕ → (ℕ → ℝ) := Nat.rec (fun _ => max 0 B) fun m vec =>
      if m = 0 then vec
      else
        let Cprev := max (C m vec) (Ccut m)
        let Ccurr := C (m + 1) vec
        Function.update vec (m + 1) (stepBound h1 δ c Cprev Ccurr (vec m))
    have hprefix_nn : ∀ m : ℕ, m ≤ n → ∀ k : ℕ, 0 ≤ prefixVec m k := by
      intro m hm
      induction m with
      | zero =>
        intro k
        exact le_max_left 0 B
      | succ m ih =>
        intro k
        dsimp [prefixVec]
        split_ifs with hm0
        · exact ih (by omega) k
        · have ihm := ih (by omega)
          have hCm : 0 ≤ C m (prefixVec m) :=
            hC m (prefixVec m) (by omega) (by omega) (fun j _ _ => ihm j)
          have hCm1 : 0 ≤ C (m + 1) (prefixVec m) :=
            hC (m + 1) (prefixVec m) (by omega) hm (fun j _ _ => ihm j)
          have hCprev : 0 ≤ max (C m (prefixVec m)) (Ccut m) :=
            le_trans hCm (le_max_left _ _)
          have hstep_nn :
              0 ≤ stepBound h1 δ c (max (C m (prefixVec m)) (Ccut m))
                (C (m + 1) (prefixVec m)) (prefixVec m m) :=
            stepBound_nonneg hh1_nn hδ_pos hc hCprev hCm1 (ihm m)
          by_cases hk : k = m + 1
          · rw [hk, Function.update_self]
            exact hstep_nn
          · rw [Function.update_of_ne hk]
            exact ihm k
    have hprefix_stable : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k ≤ m →
        prefixVec (m + 1) k = prefixVec m k := by
      intro m hm k hk
      have hm0 : m ≠ 0 := by omega
      have hkne : k ≠ m + 1 := by omega
      change (if m = 0 then prefixVec m else Function.update (prefixVec m) (m + 1) _) k = _
      simp [hm0, hkne]
    let Cfin : ℝ := 1 + ∑ i ∈ Finset.Icc 1 n, prefixVec n i
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, prefixVec n i :=
      Finset.sum_nonneg fun i _ => hprefix_nn n le_rfl i
    refine ⟨Cfin, by linarith, ?_⟩
    intro N _ _ _ _ g h hh0h hhh1 E Ω hΩ_prop hΩ_sub hE_nn hE_cd hE1_bd hpde hgrad hcut
    have hΩ_mono : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ n → Ω j ⊆ Ω i := by
      intro i j hi hij hjn
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hkeq : i = k + 1
        · subst hkeq; exact Subset.rfl
        · exact Subset.trans (hΩ_sub k (by omega) (by omega)) (ih (by omega) (by omega))
    have hind : ∀ m : ℕ, 1 ≤ m → m ≤ n →
        ∀ k : ℕ, 1 ≤ k → k ≤ m →
          ∀ t x, t ∈ Icc (((m - 1 : ℕ) : ℝ) * δ) h → x ∈ Ω m → E k t x ≤ prefixVec m k := by
      intro m hm hmn
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          intro k hk1 hk2 t x ht hx
          have hk : k = 1 := by omega
          subst hk
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul] at ht
          exact le_trans (hE1_bd t x ht hx) (le_max_right 0 B)
        · have hm1 : 1 ≤ m := by omega
          have hmlt : m < n := by omega
          have hprev := ih hm1 (le_of_lt hmlt)
          obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_zero, hψ_grad, hψ_pde⟩ := hcut m hm1 hmlt
          have ha_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) * δ := by positivity
          have ha_step : ((m - 1 : ℕ) : ℝ) * δ + δ = (m : ℝ) * δ := by
            have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              have : (m - 1) + 1 = m := by omega
              exact_mod_cast this
            rw [← hcast]
            ring
          have ha_le : ((m - 1 : ℕ) : ℝ) * δ + δ ≤ h := by
            rw [ha_step]
            have hm_le : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show m ≤ n - 1 by omega)
            have hprod : ((n - 1 : ℕ) : ℝ) * δ = h0 / 2 := by
              dsimp [δ]
              field_simp [hn1_pos.ne']
            calc (m : ℝ) * δ ≤ ((n - 1 : ℕ) : ℝ) * δ :=
                  mul_le_mul_of_nonneg_right hm_le hδ_pos.le
              _ = h0 / 2 := hprod
              _ ≤ h := by linarith
          have ha_le_h : ((m - 1 : ℕ) : ℝ) * δ ≤ h := by linarith
          have hΩm_sub : Ω m ⊆ Ω 1 := hΩ_mono le_rfl hm1 (le_of_lt hmlt)
          have hvec_nn := hprefix_nn m (le_of_lt hmlt)
          have hCm_nn : 0 ≤ C m (prefixVec m) :=
            hC m (prefixVec m) hm1 (le_of_lt hmlt) (fun j _ _ => hvec_nn j)
          have hCm1_nn : 0 ≤ C (m + 1) (prefixVec m) :=
            hC (m + 1) (prefixVec m) (by omega) hmn (fun j _ _ => hvec_nn j)
          let Cprev : ℝ := max (C m (prefixVec m)) (Ccut m)
          have hCprev_nn : 0 ≤ Cprev := le_trans hCm_nn (le_max_left _ _)
          have hstep := finite_energy_step_bound_manifold
            (g := g) (h := h) (h1 := h1) (a := ((m - 1 : ℕ) : ℝ) * δ) (δ := δ) (c := c)
            (Cprev := Cprev) (Ccurr := C (m + 1) (prefixVec m)) (Bprev := prefixVec m m)
            (Ωprev := Ω m) (Ωnext := Ω (m + 1))
            (Eprev := E m) (Ecurr := E (m + 1)) (Enext := E (m + 2)) (ψ := ψ)
            ha_nn hδ_pos ha_le hhh1 hc hCprev_nn hCm1_nn (hvec_nn m)
            (hΩ_prop m hm1 (le_of_lt hmlt)).1 (hΩ_prop m hm1 (le_of_lt hmlt)).2 (hΩ_sub m hm1 hmlt)
            (fun t x => hE_nn m t x hm1 (by omega))
            (fun t x => hE_nn (m + 1) t x (by omega) (by omega))
            (fun t x => hE_nn (m + 2) t x (by omega) (by omega))
            (hE_cd m hm1 (le_of_lt hmlt))
            (hE_cd (m + 1) (by omega) hmn)
            (hprev m hm1 le_rfl)
            (fun t x ht hx => by
              have h1' := hpde m (((m - 1 : ℕ) : ℝ) * δ) (Ω m) (prefixVec m)
                hm1 (le_of_lt hmlt) ha_nn ha_le_h hΩm_sub (fun j _ _ => hvec_nn j)
                (fun j hj1 hjm => hprev j hj1 (le_of_lt hjm)) t x ht hx
              have hE_nn' : 0 ≤ 1 + E m t x := by linarith [hE_nn m t x hm1 (by omega)]
              have hleC : C m (prefixVec m) ≤ Cprev := le_max_left _ _
              nlinarith)
            (fun t x ht hx =>
              hpde (m + 1) (((m - 1 : ℕ) : ℝ) * δ) (Ω m) (prefixVec m)
                (by omega) hmn ha_nn ha_le_h hΩm_sub (fun j _ _ => hvec_nn j)
                (fun j hj1 hjm => hprev j hj1 (Nat.lt_succ_iff.mp hjm)) t x ht hx)
            (fun t x ht hx =>
              hgrad (m + 1) (((m - 1 : ℕ) : ℝ) * δ) (Ω m) (prefixVec m)
                (by omega) hmn ha_nn ha_le_h hΩm_sub (fun j _ _ => hvec_nn j)
                (fun j hj1 hjm => hprev j hj1 (Nat.lt_succ_iff.mp hjm)) t x ht hx)
            hψ_cd
            (fun t x ht => hψ_rng t x ⟨le_trans ha_nn ht.1, ht.2⟩)
            (fun t x ht hx => hψ_one t x ⟨le_trans ha_nn ht.1, ht.2⟩ hx)
            (fun t x ht hx => hψ_zero t x ⟨le_trans ha_nn ht.1, ht.2⟩ hx)
            (fun t x ht => by
              have h1' := hψ_grad t x ⟨le_trans ha_nn ht.1, ht.2⟩
              have hψ0 : 0 ≤ ψ t x := (hψ_rng t x ⟨le_trans ha_nn ht.1, ht.2⟩).1
              have hleC : Ccut m ≤ Cprev := le_max_right _ _
              nlinarith)
            (fun t x ht => le_trans (hψ_pde t x ⟨le_trans ha_nn ht.1, ht.2⟩) (le_max_right _ _))
          intro k hk1 hk2 t x ht hx
          rw [Nat.add_sub_cancel] at ht
          by_cases hkeq : k = m + 1
          · subst hkeq
            rw [← ha_step] at ht
            have hupd : prefixVec (m + 1) (m + 1) =
                stepBound h1 δ c Cprev (C (m + 1) (prefixVec m)) (prefixVec m m) := by
              change (if m = 0 then prefixVec m else
                Function.update (prefixVec m) (m + 1) _) (m + 1) = _
              simp only [hm0, ↓reduceIte, Function.update_self]
              rfl
            rw [hupd]
            exact hstep t x ht hx
          · have hkm : k ≤ m := by omega
            rw [hprefix_stable m hm1 k hkm]
            have ht_prev : t ∈ Icc (((m - 1 : ℕ) : ℝ) * δ) h :=
              ⟨by linarith [ht.1, ha_step, hδ_pos], ht.2⟩
            exact hprev k hk1 hkm t x ht_prev (hΩ_sub m hm1 hmlt hx)
    intro i hi hin t x ht hx
    have hlast_le_half : ((n - 1 : ℕ) : ℝ) * δ ≤ h / 2 := by
      have hprod : ((n - 1 : ℕ) : ℝ) * δ = h0 / 2 := by
        dsimp [δ]
        field_simp [hn1_pos.ne']
      linarith
    have ht_n : t ∈ Icc (((n - 1 : ℕ) : ℝ) * δ) h := ⟨le_trans hlast_le_half ht.1, ht.2⟩
    have hle_Bi : E i t x ≤ prefixVec n i := hind n (by omega) le_rfl i hi hin t x ht_n hx
    have hBi_le_sum : prefixVec n i ≤ ∑ j ∈ Finset.Icc 1 n, prefixVec n j :=
      Finset.single_le_sum (fun j _ => hprefix_nn n le_rfl j) (Finset.mem_Icc.mpr ⟨hi, hin⟩)
    dsimp [Cfin]
    linarith

end GeometricManifold

end GenericTypeI
