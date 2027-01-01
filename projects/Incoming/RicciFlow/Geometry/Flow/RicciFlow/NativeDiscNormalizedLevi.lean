/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartFactors

/-! # Quantitative Levi bound in normalized projective coordinates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

open scoped ComplexConjugate

/-- The full logarithmic Levi identity and its quantitative
lower bound on vectors tangent to a normalized patch. -/
def nativeDiscNormalizedLeviContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (x v : ι → ℂ),
    let S := fun y : ι → ℂ => ∑ i, ‖y i‖ ^ 2
    let L := nativeDiscLevi (Real.log ∘ S) x v
    0 < S x →
    (S x) ^ 2 * L = 2 * (S x * S v - ‖∑ i, conj (x i) * v i‖ ^ 2) ∧
    ∀ b, x b = 1 → v b = 0 → 2 * S v ≤ (S x) ^ 2 * L

private lemma normalized_log_second (a b c : ℝ) (ha : 0 < a) :
    let f := fun t : ℝ => Real.log (a + 2 * b * t + c * t ^ 2)
    a ^ 2 * fderiv ℝ (fderiv ℝ f) 0 1 1 = 2 * a * c - 4 * b ^ 2 := by
  intro f
  let q := fun t : ℝ => a + 2 * b * t + c * t ^ 2
  let d := fun t : ℝ => 2 * b + 2 * c * t
  have h₀ : q 0 = a := by simp [q]
  have hq (t) : HasDerivAt q (d t) t := by
    convert (((hasDerivAt_id' t).const_mul (2 * b)).const_add a).add
      (((hasDerivAt_id' t).pow 2).const_mul c) using 1
    dsimp [d]
    ring
  have he : deriv f =ᶠ[𝓝 0] d / q := by
    filter_upwards [(hq 0).continuousAt.eventually
      (eventually_ne_nhds (h₀.symm ▸ ha.ne' : q 0 ≠ 0))] with t ht
    exact ((hq t).log ht).deriv
  have hd : HasDerivAt d (2 * c) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)).const_add (2 * b))
  have hf : ContDiffAt ℝ 2 f 0 := by
    have h : ContDiff ℝ 2 q := by unfold q; fun_prop
    exact h.contDiffAt.log (by rw [h₀]; exact ha.ne')
  have hfd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let L : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have ht : deriv (deriv f) 0 = fderiv ℝ (fderiv ℝ f) 0 1 1 :=
    DFunLike.congr_fun (L.hasFDerivAt.comp 0 hfd.hasFDerivAt).fderiv 1
  rw [← ht, he.deriv_eq, (hd.div (hq 0) (by rw [h₀]; exact ha.ne')).deriv, h₀]
  dsimp only [d]
  field_simp
  ring

private lemma normalized_line {ι : Type*} [Fintype ι] (x v : ι → ℂ)
    (t : ℝ) : (∑ i, ‖(x + t • v) i‖ ^ 2) =
      (∑ i, ‖x i‖ ^ 2) + 2 * (∑ i, conj (x i) * v i).re * t +
        (∑ i, ‖v i‖ ^ 2) * t ^ 2 := by
  rw [Complex.re_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul]
  ring

private lemma normalized_direction {ι : Type*} [Fintype ι] (x v : ι → ℂ) :
    let S := fun y : ι → ℂ => ∑ i, ‖y i‖ ^ 2
    let f := Real.log ∘ S
    ContDiffAt ℝ 2 f x → 0 < S x →
      (S x) ^ 2 * fderiv ℝ (fderiv ℝ f) x v v =
        2 * S x * S v - 4 * (∑ i, conj (x i) * v i).re ^ 2 := by
  intro S f hf hp
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have h0 : x + L 0 = x := by simp
  have h1 : L 1 = v := one_smul ℝ v
  have he := (native_affine_hessian f x L 0 (by rw [h0]; exact hf)).2 1 1
  have eq : (fun t => f (x + L t)) = fun t =>
      Real.log (S x + 2 * (∑ i, conj (x i) * v i).re * t + S v * t ^ 2) :=
    funext fun t => congrArg Real.log (normalized_line x v t)
  rw [eq, h0, h1] at he
  rw [← he]
  exact normalized_log_second _ _ _ hp

private lemma normalized_gap {ι : Type*} [Fintype ι] (x v : ι → ℂ) (b : ι)
    (hx : x b = 1) (hv : v b = 0) :
    ‖∑ i, conj (x i) * v i‖ ^ 2 ≤ ((∑ i, ‖x i‖ ^ 2) - 1) * (∑ i, ‖v i‖ ^ 2) := by
  classical
  let s := Finset.univ.erase b
  have h (f : ι → ℝ) : ∑ i, f i = ∑ i ∈ s, f i + f b :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ b)).symm
  have he : ∑ i, conj (x i) * v i = ∑ i ∈ s, conj (x i) * v i := by
    simp [s, hv]
  have hk : ‖∑ i ∈ s, conj (x i) * v i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖v i‖ := by
    simpa [norm_mul] using norm_sum_le s (fun i => conj (x i) * v i)
  rw [he, h (fun i => ‖x i‖ ^ 2), h (fun i => ‖v i‖ ^ 2), hx, hv]
  simp only [norm_one, one_pow, add_sub_cancel_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖x i‖) (fun i => ‖v i‖))

/-- Compute the second derivatives on the two real axes.
The missing term in Cauchy–Schwarz is retained explicitly. -/
theorem native_disc_normalized_levi : nativeDiscNormalizedLeviContract := by
  intro ι _ x v S L hs
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! he
    simp [S, he] at hs
  have hf : ContDiffAt ℝ 2 (Real.log ∘ S) x :=
    (native_disc_log_sum (fun i (y : ι → ℂ) => y i) x
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).contDiff.contDiffAt)
      hn).1
  have h := normalized_direction x v hf hs
  have hi := normalized_direction x (Complex.I • v) hf hs
  dsimp only at hi h
  have hI : (∑ i, ‖(Complex.I • v) i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by simp
  have he : ∑ i, conj (x i) * (Complex.I • v) i =
      Complex.I * ∑ i, conj (x i) * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [hI, he, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    neg_sq] at hi
  have heq : (S x) ^ 2 * L = 2 * (S x * S v - ‖∑ i, conj (x i) * v i‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [S, L, nativeDiscLevi]
    linarith only [h, hi]
  refine ⟨heq, ?_⟩
  intro b hx hv
  rw [heq]
  have hg : ‖∑ i, conj (x i) * v i‖ ^ 2 ≤ (S x - 1) * S v := normalized_gap x v b hx hv
  linarith only [hg]

end DifferentialGeometry.PDE.RicciFlow
end
