/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import RicciFlow.Geometry.Flow.RicciFlow.NativeLeadingRoot

/-! # Uniform root displacement after a base perturbation -/
noncomputable section
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow
open Polynomial

open Filter Set

/-- The radius threshold precedes all approximate points. The degree
is measured before changing the base. -/
def nativeRootDisplacementContract : Prop :=
  ∀ {m : ℕ} (P : Polynomial (MvPolynomial (Fin m) ℂ)) (R : ℝ) (M k : ℕ),
    let K := M + k * P.natDegree + 1
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x y : Fin m → ℂ) (z : ℂ),
      ‖x‖ ≤ R → ‖z‖ ≤ R → dist y x ≤ r ^ K →
      r ^ M < ‖MvPolynomial.eval x P.leadingCoeff‖ →
      ‖(P.map (MvPolynomial.eval x)).eval z‖ ≤ r ^ K →
      MvPolynomial.eval y P.leadingCoeff ≠ 0 ∧
        ∃ w : ℂ, dist w z < r ^ k ∧ (P.map (MvPolynomial.eval y)).eval w = 0

private theorem near_complex_root (P : Polynomial ℂ) (z : ℂ) (s : ℝ) (hs : 0 ≤ s)
    (hp : ‖P.eval z‖ < ‖P.leadingCoeff‖ * s ^ P.natDegree) :
    ∃ w : ℂ, dist w z < s ∧ P.eval w = 0 := by
  by_contra he
  have hle (w : ℂ) (hw : w ∈ P.roots) : s ≤ ‖z - w‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact le_of_not_gt fun h => he ⟨w, h, (mem_roots'.mp hw).2⟩
  have h := Multiset.prod_map_le_prod_map₀ (s := P.roots) (fun _ => s)
    (fun w => ‖z - w‖) (fun _ _ => hs) hle
  rw [Multiset.map_const', Multiset.prod_replicate] at h
  have hsplit := IsAlgClosed.splits P
  apply hp.not_ge
  rw [hsplit.eval_eq_prod_roots, norm_mul, Multiset.norm_prod, Multiset.map_map,
    hsplit.natDegree_eq_card_roots]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private theorem base_eval_smooth {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) :
    ContDiff ℝ 1 (fun x : Fin m → ℂ => MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact contDiff_const
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ ℂ i)

private theorem coord_shift {m : ℕ} (P : Polynomial (MvPolynomial (Fin m) ℂ)) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x y : Fin m → ℂ) (z : ℂ) (t : ℝ),
      ‖x‖ ≤ R → ‖z‖ ≤ R → dist y x ≤ t → t ≤ 1 →
      dist ((P.map (MvPolynomial.eval y)).eval z) ((P.map (MvPolynomial.eval x)).eval z) ≤
        L * t := by
  let F := fun p : (Fin m → ℂ) × ℂ => (P.map (MvPolynomial.eval p.1)).eval p.2
  have hf : ContDiff ℝ 1 F := by
    unfold F
    induction P using Polynomial.induction_on' with
    | add P Q hp hq =>
      simp only [Polynomial.map_add, eval_add]
      exact hp.add hq
    | monomial n a =>
      simp only [map_monomial, eval_monomial]
      exact ((base_eval_smooth a).comp contDiff_fst).mul (contDiff_snd.pow n)
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : (Fin m → ℂ) × ℂ) (R + 1)) (isCompact_closedBall _ _)
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro x y z t hx hz hy ht
  have hy' : ‖y‖ ≤ R + 1 :=
    (norm_le_norm_add_const_of_dist_le hy).trans (add_le_add hx ht)
  have hm (v : Fin m → ℂ) (hv : ‖v‖ ≤ R + 1) :
      (v, z) ∈ Metric.closedBall (0 : (Fin m → ℂ) × ℂ) (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hv (hz.trans (le_add_of_nonneg_right zero_le_one))
  refine (hL.dist_le_mul _ (hm y hy') _ (hm x (hx.trans
    (le_add_of_nonneg_right zero_le_one)))).trans ?_
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  rw [Prod.dist_eq]
  exact max_le hy (by simpa using (dist_nonneg.trans hy : 0 ≤ t))

private theorem stable_ratio {a b u v D L r s t : ℝ}
    (hu : 0 < u) (hs : 0 < s) (hs' : s ≤ 1) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (ht' : t = u * s * r) (hr : (1 + L + D) * r < 1)
    (ha : u < a) (hv : a ≤ v + D * t) (hb : b ≤ t + L * t) :
    b < v * s := by
  have hsmall : (1 + L + D) * t < u * s := by
    rw [ht', mul_left_comm]
    exact mul_lt_of_lt_one_right (mul_pos hu hs) hr
  have he := mul_le_mul_of_nonneg_left hs' (mul_nonneg hD ht)
  have hlt := mul_lt_mul_of_pos_right (ha.trans_le hv) hs
  linarith only [he, hlt, hsmall, hb]

/-- Use a common box before choosing the radius. After the base change,
nonvanishing follows from the strict residual estimate itself. -/
theorem native_root_displacement : nativeRootDisplacementContract := by
  intro m P R M k K
  obtain ⟨L, _, hL⟩ := coord_shift P R
  obtain ⟨D, hD, hD'⟩ := coord_shift (C P.leadingCoeff) R
  have hlim : Tendsto (fun r : ℝ => (1 + L + D) * r) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.const_mul (1 + L + D)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    hlim.eventually (gt_mem_nhds zero_lt_one)] with r hr hsmall
  intro x y z hx hz hy ha hp
  have ht := pow_le_one₀ hr.1.le hr.2.le (n := K)
  have he := hD' x y z _ hx hz hy ht
  rw [map_C, map_C, eval_C, eval_C, dist_comm] at he
  have hq := norm_le_norm_add_const_of_dist_le (hL x y z _ hx hz hy ht)
  have hh : ‖(P.map (MvPolynomial.eval y)).eval z‖ <
      ‖MvPolynomial.eval y P.leadingCoeff‖ * (r ^ k) ^ P.natDegree := by
    refine stable_ratio (pow_pos hr.1 M) (pow_pos (pow_pos hr.1 k) _)
      (pow_le_one₀ (pow_nonneg hr.1.le k) (pow_le_one₀ hr.1.le hr.2.le))
      hD (pow_nonneg hr.1.le K) ?_ hsmall ha (norm_le_norm_add_const_of_dist_le he)
      (hq.trans (add_le_add_left hp _))
    rw [← pow_mul, ← pow_add, ← pow_succ]
  have hn : MvPolynomial.eval y P.leadingCoeff ≠ 0 := by
    intro heq
    rw [heq, norm_zero, zero_mul] at hh
    exact (norm_nonneg _).not_gt hh
  refine ⟨hn, near_complex_root _ z _ (pow_nonneg hr.1.le k) ?_⟩
  rw [natDegree_map_of_leadingCoeff_ne_zero _ hn, leadingCoeff_map_of_leadingCoeff_ne_zero _ hn]
  exact hh

end DifferentialGeometry.PDE.RicciFlow
end
