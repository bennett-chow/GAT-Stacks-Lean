/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.DirichletIdentity
import RicciFlow.Analysis.Gaussian.MehlerEntropyLimit
import RicciFlow.Analysis.Gaussian.MehlerFisher
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Gaussian variance with its mean retained

The variance-one estimate follows from the actual Mehler evolution and Gaussian
Dirichlet identity. Positive dilation gives variance two. The complex form keeps
the squared norm of the signed mean and is obtained from real and imaginary parts.
All integrability in the conclusions is produced from bounded C2 data. In
particular, the input need not have compact support or a positive lower bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace RicciFlow.Analysis.Gaussian

private theorem integrable_norm_sq_of_bound {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → F} (hf : AEStronglyMeasurable f μ) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  apply (integrable_const (B ^ 2)).mono' (hf.norm.pow 2)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hB x))).mpr (hB x)

section Standard
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_mehler_energy_le {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => ‖fderiv ℝ (mehler h t) x‖ ^ 2) (stdGaussian E) ∧
      (∫ x, ‖fderiv ℝ (mehler h t) x‖ ^ 2 ∂stdGaussian E) ≤
        Real.exp (-2 * t) * ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂stdGaussian E := by
  have hdc := hh.continuous_fderiv (by simp)
  have hi := integrable_norm_sq_of_bound (μ := stdGaussian E) hdc.aestronglyMeasurable hD
  have hpoint (x : E) : ‖fderiv ℝ (mehler h t) x‖ ^ 2 ≤
      Real.exp (-2 * t) * mehler (fun y => ‖fderiv ℝ h y‖ ^ 2) t x := by
    have hj := norm_mehler_sq_le_weighted (w := fun _ : E => (1 : ℝ)) (B := 1)
      continuous_const hdc (by norm_num : (0 : ℝ) < 1) (fun _ => le_rfl)
      (fun _ => by norm_num) hD t x
    simp only [mehler_const, div_one, one_mul] at hj
    rw [fderiv_mehler hh hB hD, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow]
    have he : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le
  have hm := (integrable_mehler hi ht).const_mul (Real.exp (-2 * t))
  have hcont : Continuous (fun x => fderiv ℝ (mehler h t) x) := by
    have heq : fderiv ℝ (mehler h t) = fun x =>
        Real.exp (-t) • mehler (fderiv ℝ h) t x := funext (fderiv_mehler hh hB hD t)
    rw [heq]
    exact (continuous_mehler hdc hD t).const_smul (Real.exp (-t))
  have hout : Integrable (fun x => ‖fderiv ℝ (mehler h t) x‖ ^ 2)
      (stdGaussian E) := by
    apply hm.mono' (hcont.norm.pow 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨hout, ?_⟩
  have hle := integral_mono hout hm hpoint
  rwa [integral_const_mul, integral_mehler hi ht] at hle

private theorem hasDerivAt_integral_mehler_sq {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, mehler h s x ^ 2 ∂stdGaussian E)
      (-2 * ∫ x, ‖fderiv ℝ (mehler h t) x‖ ^ 2 ∂stdGaussian E) t := by
  let P := mehler h
  let G (x : E) := (Module.finrank ℝ E : ℝ) * H + D * ‖x‖
  let d (s : ℝ) (x : E) := 2 * ornsteinUhlenbeck (P s) x * P s x
  have h1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ h 0)).trans (hD 0)
  have hH0 : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ h) 0)).trans (hH 0)
  have hpb (s : ℝ) (x : E) : ‖P s x‖ ≤ B := norm_mehler_le hB s x
  have hpc (s : ℝ) : ContDiff ℝ 2 (P s) := contDiff_two_mehler hh hB hD hH s
  have hpd {s : ℝ} (hs : 0 ≤ s) (x : E) : ‖fderiv ℝ (P s) x‖ ≤ D := by
    apply (norm_fderiv_mehler_le h1 hB hD s x).trans
    exact mul_le_of_le_one_left hD0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hph {s : ℝ} (hs : 0 ≤ s) (x : E) :
      ‖fderiv ℝ (fderiv ℝ (P s)) x‖ ≤ H := by
    apply (norm_fderiv_fderiv_mehler_le hh hB hD hH s x).trans
    exact mul_le_of_le_one_left hH0 (Real.exp_le_one_iff.mpr (by linarith))
  have hd {s : ℝ} (hs : 0 < s) (x : E) :
      HasDerivAt (fun u => P u x ^ 2) (d s x) s := by
    convert (hasDerivAt_mehler_generator hh hB hD hH hs x).pow 2 using 1
    simp only [d, P, Nat.cast_ofNat]
    ring
  have hdi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian E) (s := Ioi 0) (x₀ := t)
    (F := fun s x => P s x ^ 2) (F' := d)
    (bound := fun x => G x * (2 * B)) (Ioi_mem_nhds ht)
    (Eventually.of_forall fun s => ((hpc s).continuous.pow 2).aestronglyMeasurable)
    (integrable_comp_mehler hh.continuous hB (continuous_id.pow 2) t)
    (((continuous_const.mul (continuous_ornsteinUhlenbeck (hpc t))).mul
      (hpc t).continuous).aestronglyMeasurable)
    (Eventually.of_forall fun x s hs => by
      have hG := norm_ornsteinUhlenbeck_le (hpd hs.le) (hph hs.le) x
      dsimp only [d]
      rw [norm_mul, norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
      calc
        2 * ‖ornsteinUhlenbeck (P s) x‖ * ‖P s x‖ ≤ 2 * G x * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) (hpb s x)
            (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hG))
        _ = G x * (2 * B) := by ring)
    (((integrable_const _).add (IsGaussian.integrable_id.norm.const_mul D)).mul_const (2 * B))
    (Eventually.of_forall fun x s hs => hd hs x)
  have hdir := integral_ornsteinUhlenbeck_mul (hpc t)
    ((hpc t).of_le (by norm_num)) (hpb t) (hpd ht.le) (hph ht.le) (hpd ht.le)
  have he : (∫ x, d t x ∂stdGaussian E) =
      -2 * ∫ x, ‖fderiv ℝ (P t) x‖ ^ 2 ∂stdGaussian E := by
    have heq : d t = fun x => 2 * (ornsteinUhlenbeck (P t) x * P t x) := by
      funext x
      dsimp [d]
      ring
    rw [heq, integral_const_mul, hdir.2]
    have he' : (∫ x, ∑ i, fderiv ℝ (P t) x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ (P t) x (stdOrthonormalBasis ℝ E i) ∂stdGaussian E) =
        ∫ x, ‖fderiv ℝ (P t) x‖ ^ 2 ∂stdGaussian E := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [(stdOrthonormalBasis ℝ E).norm_dual]
        simp only [pow_two]
    rw [he']
    ring
  exact he ▸ hdi.2

/-- The actual variance-one Gaussian Poincare inequality for bounded real C2
functions with bounded differentials. All three displayed integrals are genuine;
the function may have either sign and need not have compact support. -/
theorem gaussian_variance_le_integral_norm_fderiv_sq {h : E → ℝ}
    (hh : ContDiff ℝ 2 h) {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B)
    (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) :
    Integrable h (stdGaussian E) ∧
      Integrable (fun x => h x ^ 2) (stdGaussian E) ∧
      Integrable (fun x => ‖fderiv ℝ h x‖ ^ 2) (stdGaussian E) ∧
      (∫ x, h x ^ 2 ∂stdGaussian E) - (∫ x, h x ∂stdGaussian E) ^ 2 ≤
        ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂stdGaussian E := by
  have hi : Integrable h (stdGaussian E) :=
    (integrable_const B).mono' hh.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hi2 : Integrable (fun x => h x ^ 2) (stdGaussian E) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_norm_sq_of_bound hh.continuous.aestronglyMeasurable hB
  have hE := integrable_norm_sq_of_bound (μ := stdGaussian E)
    (hh.continuous_fderiv (by norm_num)).aestronglyMeasurable hD
  refine ⟨hi, hi2, hE, ?_⟩
  let E0 := ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂stdGaussian E
  let J (t : ℝ) := ∫ x, mehler h t x ^ 2 ∂stdGaussian E
  let q (t : ℝ) := J t + (1 - Real.exp (-2 * t)) * E0
  have hq : Continuous q :=
    (continuous_integral_comp_mehler hh.continuous hB (continuous_id.pow 2)).add
      (by fun_prop)
  have hder {t : ℝ} (ht : 0 < t) : HasDerivAt q
      (-2 * (∫ x, ‖fderiv ℝ (mehler h t) x‖ ^ 2 ∂stdGaussian E) +
        2 * Real.exp (-2 * t) * E0) t := by
    have hd := hasDerivAt_integral_mehler_sq hh hB hD hH ht
    have he := ((((hasDerivAt_id t).const_mul (-2)).exp).const_sub 1).mul_const E0
    convert hd.add he using 1
    · rfl
    · dsimp only [id_eq]
      ring
  have hm : MonotoneOn q (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hq.continuousOn
      (f' := fun t => -2 * (∫ x, ‖fderiv ℝ (mehler h t) x‖ ^ 2 ∂stdGaussian E) +
        2 * Real.exp (-2 * t) * E0)
    · intro t ht
      exact (hder (by simpa only [interior_Ici, mem_Ioi] using ht)).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (by
        simpa only [interior_Ici, mem_Ioi] using ht : 0 < t).le
      have hle := (integral_mehler_energy_le (hh.of_le (by norm_num)) hB hD ht0).2
      change _ ≤ Real.exp (-2 * t) * E0 at hle
      linarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).pow 2
    convert h using 1
    · funext t
      simp only [Function.comp_def]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    · simp
  have hlim : Tendsto q atTop (𝓝 ((∫ x, h x ∂stdGaussian E) ^ 2 + E0)) := by
    have h := (tendsto_integral_comp_mehler_atTop hh.continuous hB
      (continuous_id.pow 2)).add ((hexp.const_sub 1).mul_const E0)
    simpa only [q, J, Pi.pow_apply, id_eq, sub_zero, one_mul] using h
  have hle : q 0 ≤ (∫ x, h x ∂stdGaussian E) ^ 2 + E0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
  simpa only [q, J, mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero, zero_add,
    mehler_zero, E0, sub_le_iff_le_add, add_comm] using hle

end Standard

/-- The one-dimensional canonical Gaussian is the actual centered Gaussian of
variance one. This is a measure identity, not a definitional identification. -/
theorem stdGaussian_real_eq_gaussianReal : stdGaussian ℝ = gaussianReal 0 1 := by
  have h := IsGaussian.eq_gaussianReal (stdGaussian ℝ) inferInstance
  have hv : Var[id; stdGaussian ℝ] = 1 := by
    simpa using variance_dual_stdGaussian (ContinuousLinearMap.id ℝ ℝ)
  simpa only [hv, id_eq, integral_id_stdGaussian, Real.toNNReal_one] using h

private theorem fderiv_comp_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {c x : ℝ} (hf : DifferentiableAt ℝ f (c * x)) :
    fderiv ℝ (fun y => f (c * y)) x = c • fderiv ℝ f (c * x) := by
  have hd := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  convert hd.fderiv using 1
  · simp only [Function.comp_def]
  · ext
    simp

/-- Variance two retains the exact signed mean, with coefficient two on the
derivative energy and coefficient one on the squared mean. -/
theorem gaussianReal_two_integral_sq_le_mean_sq_add_energy {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B)
    (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) :
    Integrable h (gaussianReal 0 2) ∧
      Integrable (fun x => h x ^ 2) (gaussianReal 0 2) ∧
      Integrable (fun x => deriv h x ^ 2) (gaussianReal 0 2) ∧
      (∫ x, h x ^ 2 ∂gaussianReal 0 2) ≤
        2 * (∫ x, deriv h x ^ 2 ∂gaussianReal 0 2) +
          (∫ x, h x ∂gaussianReal 0 2) ^ 2 := by
  let c := Real.sqrt 2
  let u (x : ℝ) := h (c * x)
  have hc : 0 ≤ c := Real.sqrt_nonneg 2
  have hc2 : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : ContDiff ℝ 2 u := hh.comp (contDiff_const.mul contDiff_id)
  have hdu : fderiv ℝ u = fun x => c • fderiv ℝ h (c * x) :=
    funext fun x => fderiv_comp_mul (hh.differentiable (by norm_num) (c * x))
  have hdd (x : ℝ) : fderiv ℝ (fderiv ℝ u) x =
      c ^ 2 • fderiv ℝ (fderiv ℝ h) (c * x) := by
    rw [hdu, fderiv_fun_const_smul (f := fun y => fderiv ℝ h (c * y))
      (((hh.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (c * x)).comp x
        ((differentiableAt_const c).mul differentiableAt_id))]
    rw [fderiv_comp_mul
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (c * x)),
      smul_smul, ← pow_two]
  have huD (x : ℝ) : ‖fderiv ℝ u x‖ ≤ c * D := by
    rw [hdu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hD _) hc
  have huH (x : ℝ) : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * H := by
    rw [hdd, hc2, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hH _) (by norm_num)
  have hvar := gaussian_variance_le_integral_norm_fderiv_sq hu
    (fun x => hB (c * x)) huD huH
  have hmap : (stdGaussian ℝ).map (fun x => c * x) = gaussianReal 0 2 := by
    rw [stdGaussian_real_eq_gaussianReal, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [hc2]
  have hi : Integrable h (gaussianReal 0 2) :=
    (integrable_const B).mono' hh.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hi2 : Integrable (fun x => h x ^ 2) (gaussianReal 0 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_norm_sq_of_bound hh.continuous.aestronglyMeasurable hB
  have hd : Integrable (fun x => deriv h x ^ 2) (gaussianReal 0 2) := by
    simpa only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] using
      integrable_norm_sq_of_bound (μ := gaussianReal 0 2)
        (hh.continuous_fderiv (by norm_num)).aestronglyMeasurable hD
  have hm : (∫ x, u x ∂stdGaussian ℝ) = ∫ x, h x ∂gaussianReal 0 2 := by
    rw [← hmap, integral_map (by fun_prop) hh.continuous.aestronglyMeasurable]
  have hm2 : (∫ x, u x ^ 2 ∂stdGaussian ℝ) =
      ∫ x, h x ^ 2 ∂gaussianReal 0 2 := by
    rw [← hmap, integral_map (f := fun x => h x ^ 2) (by fun_prop)
      (hh.continuous.pow 2).aestronglyMeasurable]
  have he : (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂stdGaussian ℝ) =
      2 * ∫ x, deriv h x ^ 2 ∂gaussianReal 0 2 := by
    simp_rw [hdu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow, hc2]
    rw [integral_const_mul, ← hmap,
      integral_map (f := fun x => deriv h x ^ 2) (by fun_prop)
        ((hh.continuous_deriv (by norm_num)).pow 2).aestronglyMeasurable]
    simp only [Real.norm_eq_abs, ← norm_deriv_eq_norm_fderiv, sq_abs]
  refine ⟨hi, hi2, hd, ?_⟩
  have hle := hvar.2.2.2
  rw [hm, hm2, he] at hle
  linarith

private theorem linear_part_bounds {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) (L : ℂ →L[ℝ] ℝ) :
    ∃ B' D' H' : ℝ, (∀ x, ‖L (h x)‖ ≤ B') ∧
      (∀ x, ‖fderiv ℝ (fun y => L (h y)) x‖ ≤ D') ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun y => L (h y))) x‖ ≤ H') := by
  let A := ContinuousLinearMap.compL ℝ ℝ ℂ ℝ L
  have hd : fderiv ℝ (fun y => L (h y)) = fun x => A (fderiv ℝ h x) := by
    funext x
    exact (L.hasFDerivAt.comp x (hh.differentiable (by norm_num) x).hasFDerivAt).fderiv
  refine ⟨‖L‖ * B, ‖A‖ * D, ‖A‖ * H, ?_, ?_, ?_⟩
  · intro x
    exact (L.le_opNorm (h x)).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
  · intro x
    rw [hd]
    exact (A.le_opNorm (fderiv ℝ h x)).trans
      (mul_le_mul_of_nonneg_left (hD x) (norm_nonneg _))
  · intro x
    rw [hd]
    change ‖fderiv ℝ (A ∘ fderiv ℝ h) x‖ ≤ _
    rw [(A.hasFDerivAt.comp x
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x).hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hH x) (norm_nonneg _))

/-- The same variance-two estimate for complex data retains the actual complex
mean. Real and imaginary energies add exactly, so no complexification loss occurs. -/
theorem gaussianReal_two_integral_norm_sq_le_mean_sq_add_energy {h : ℝ → ℂ}
    (hh : ContDiff ℝ 2 h) {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B)
    (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) :
    Integrable h (gaussianReal 0 2) ∧
      Integrable (fun x => ‖h x‖ ^ 2) (gaussianReal 0 2) ∧
      Integrable (fun x => ‖deriv h x‖ ^ 2) (gaussianReal 0 2) ∧
      (∫ x, ‖h x‖ ^ 2 ∂gaussianReal 0 2) ≤
        2 * (∫ x, ‖deriv h x‖ ^ 2 ∂gaussianReal 0 2) +
          ‖∫ x, h x ∂gaussianReal 0 2‖ ^ 2 := by
  obtain ⟨Br, Dr, Hr, hrB, hrD, hrH⟩ := linear_part_bounds hh hB hD hH Complex.reCLM
  obtain ⟨Bi, Di, Hi, hiB, hiD, hiH⟩ := linear_part_bounds hh hB hD hH Complex.imCLM
  have hr := gaussianReal_two_integral_sq_le_mean_sq_add_energy
    (Complex.reCLM.contDiff.comp hh) hrB hrD hrH
  have him := gaussianReal_two_integral_sq_le_mean_sq_add_energy
    (Complex.imCLM.contDiff.comp hh) hiB hiD hiH
  have hi : Integrable h (gaussianReal 0 2) :=
    (integrable_const B).mono' hh.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hi2 := integrable_norm_sq_of_bound (μ := gaussianReal 0 2)
    hh.continuous.aestronglyMeasurable hB
  have hd : Integrable (fun x => ‖deriv h x‖ ^ 2) (gaussianReal 0 2) := by
    simpa only [norm_deriv_eq_norm_fderiv] using
      integrable_norm_sq_of_bound
        (hh.continuous_fderiv (by norm_num)).aestronglyMeasurable hD
  have hdr (x : ℝ) : deriv (fun y => (h y).re) x = (deriv h x).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hh.differentiable (by norm_num) x).hasDerivAt).deriv
  have hdi (x : ℝ) : deriv (fun y => (h y).im) x = (deriv h x).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      (hh.differentiable (by norm_num) x).hasDerivAt).deriv
  have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  refine ⟨hi, hi2, hd, ?_⟩
  simp only [Function.comp_def, Complex.reCLM_apply] at hr
  simp only [Function.comp_def, Complex.imCLM_apply] at him
  have hde : (∫ x, ‖deriv h x‖ ^ 2 ∂gaussianReal 0 2) =
      (∫ x, deriv (fun y => (h y).re) x ^ 2 ∂gaussianReal 0 2) +
        ∫ x, deriv (fun y => (h y).im) x ^ 2 ∂gaussianReal 0 2 := by
    rw [← integral_add hr.2.2.1 him.2.2.1]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only
      rw [hdr, hdi, hn])
  have hre : (∫ x, (h x).re ∂gaussianReal 0 2) =
      (∫ x, h x ∂gaussianReal 0 2).re := Complex.reCLM.integral_comp_comm hi
  have himg : (∫ x, (h x).im ∂gaussianReal 0 2) =
      (∫ x, h x ∂gaussianReal 0 2).im := Complex.imCLM.integral_comp_comm hi
  rw [hn (∫ x, h x ∂gaussianReal 0 2), ← hre, ← himg]
  have he : (∫ x, ‖h x‖ ^ 2 ∂gaussianReal 0 2) =
      (∫ x, (h x).re ^ 2 ∂gaussianReal 0 2) + ∫ x, (h x).im ^ 2 ∂gaussianReal 0 2 := by
    simp_rw [hn]
    exact integral_add hr.2.1 him.2.1
  rw [he, hde]
  linarith [hr.2.2.2, him.2.2.2]

end RicciFlow.Analysis.Gaussian
