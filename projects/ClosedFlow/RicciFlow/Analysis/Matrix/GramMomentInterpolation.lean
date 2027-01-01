/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.WeightedInterpolation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Order.Group.Lattice

/-! # Gram determinant moment interpolation

Finite matrix estimates underlying the normalized probability argument in Bamler,
arXiv:2009.03243v2, `Lem_transformation_estimates`. The source's geometric
realization of the Gram field is separate from this matrix and measure argument.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace RicciFlow.Analysis.Matrix

private def radius {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  1 + ∑ i, A i i

private def error {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m,
    |A i.castSucc j.castSucc - (if i = j then 1 else 0)|) +
    ∑ i : Fin m, |A i.castSucc (Fin.last m)|

private lemma error_nonneg {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    0 ≤ error A := by
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma radius_one_le {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) : 1 ≤ radius A := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hA.diag_nonneg)

private lemma entry_le_radius {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (i j : Fin k) : |A i j| ≤ radius A := by
  have hsym : A j i = A i j := hA.isHermitian.isSymm.apply i j
  have hi : A i i ≤ ∑ l, A l l :=
    Finset.single_le_sum (fun l _ => (hA.diag_nonneg : 0 ≤ A l l)) (Finset.mem_univ i)
  have hj : A j j ≤ ∑ l, A l l :=
    Finset.single_le_sum (fun l _ => (hA.diag_nonneg : 0 ≤ A l l)) (Finset.mem_univ j)
  have hp := hA.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hn := hA.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, Matrix.mulVec_single, hsym] at hp hn
  apply abs_le.mpr
  constructor <;> dsimp [radius] <;> linarith

private lemma norm_le_radius {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) : ‖A‖ ≤ radius A := by
  apply (pi_norm_le_iff_of_nonneg (by linarith [radius_one_le hA] : 0 ≤ radius A)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by linarith [radius_one_le hA] : 0 ≤ radius A)).mpr
  intro j
  exact (Real.norm_eq_abs _).symm ▸ entry_le_radius hA i j

private def reference {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
  Matrix.diagonal (fun i => if i = Fin.last m then A i i else 1)

private lemma reference_det {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (reference A).det = A (Fin.last m) (Fin.last m) := by
  simp [reference, Matrix.det_diagonal]

private lemma reference_norm_le {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosSemidef) :
    ‖reference A‖ ≤ radius A := by
  have hR : 0 ≤ radius A := le_trans zero_le_one (radius_one_le hA)
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro j
  by_cases hij : i = j
  · subst j
    by_cases hil : i = Fin.last m
    · simpa [reference, Matrix.diagonal_apply, hil, Real.norm_eq_abs] using
        entry_le_radius hA i i
    · simpa [reference, Matrix.diagonal_apply, hil] using radius_one_le hA
  · simp [reference, hij, hR]

private lemma difference_norm_le {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosSemidef) :
    ‖A - reference A‖ ≤ error A := by
  have he := error_nonneg A
  have hpre (i j : Fin m) :
      |A i.castSucc j.castSucc - (if i = j then 1 else 0)| ≤ error A := by
    have h₁ := Finset.single_le_sum (fun j _ => abs_nonneg
      (A i.castSucc j.castSucc - (if i = j then 1 else 0))) (Finset.mem_univ j)
    have h₂ : (∑ j : Fin m, |A i.castSucc j.castSucc - (if i = j then 1 else 0)|) ≤
        ∑ i : Fin m, ∑ j : Fin m,
          |A i.castSucc j.castSucc - (if i = j then 1 else 0)| :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg
        (A i.castSucc j.castSucc - (if i = j then 1 else 0))) (Finset.mem_univ i)
    have h₃ : 0 ≤ ∑ i : Fin m, |A i.castSucc (Fin.last m)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [error]
    linarith
  have hcross (i : Fin m) : |A i.castSucc (Fin.last m)| ≤ error A := by
    have h₁ := Finset.single_le_sum (fun i _ => abs_nonneg
      (A i.castSucc (Fin.last m))) (Finset.mem_univ i)
    have h₂ : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        |A i.castSucc j.castSucc - (if i = j then 1 else 0)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [error]
    linarith
  apply (pi_norm_le_iff_of_nonneg he).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg he).mpr
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [reference, Matrix.diagonal_apply] using he
    · have hs := hA.isHermitian.isSymm.apply j.castSucc (Fin.last m)
      simpa [reference, Matrix.diagonal_apply, Real.norm_eq_abs,
        Ne.symm (Fin.castSucc_ne_last j), ← hs] using hcross j
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [reference, Matrix.diagonal_apply, Real.norm_eq_abs] using hcross i
    · simpa [reference, Matrix.diagonal_apply, Real.norm_eq_abs] using hpre i j

private lemma error_le_radius {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosSemidef) :
    error A ≤ (2 * (m : ℝ) * m + m) * radius A := by
  have hR := radius_one_le hA
  have hp (i j : Fin m) :
      |A i.castSucc j.castSucc - (if i = j then 1 else 0)| ≤ 2 * radius A := by
    have hh := abs_sub (A i.castSucc j.castSucc) (if i = j then 1 else 0)
    have hd : |(if i = j then 1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
    have hb := entry_le_radius hA i.castSucc j.castSucc
    linarith
  calc
    error A ≤ (∑ _i : Fin m, ∑ _j : Fin m, 2 * radius A) +
        ∑ _i : Fin m, radius A := by
      exact add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j)
        (Finset.sum_le_sum fun i _ => entry_le_radius hA i.castSucc (Fin.last m))
    _ = _ := by simp; ring

private lemma determinant_bounds (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, A.PosSemidef →
      |A.det| ≤ c * radius A ^ (m + 1) ∧
      |A.det - A (Fin.last m) (Fin.last m)| ≤
        c * (m + 1) * error A * radius A ^ m := by
  let f := (Matrix.detRowAlternating :
    (Fin (m + 1) → ℝ) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ).toMultilinearMap
  have hf : Continuous f := continuous_id.matrix_det
  obtain ⟨c, hc, hbound⟩ := f.exists_bound_of_continuous hf
  refine ⟨c, hc, fun A hA => ⟨?_, ?_⟩⟩
  · have hb := hbound A
    change ‖A.det‖ ≤ _ at hb
    rw [Real.norm_eq_abs] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    calc
      (∏ i, ‖A i‖) ≤ ∏ _i : Fin (m + 1), radius A := by
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
          (norm_le_pi_norm A i).trans (norm_le_radius hA))
      _ = _ := by simp
  · have hb := f.norm_image_sub_le_of_bound hc.le hbound A (reference A)
    change ‖A.det - (reference A).det‖ ≤ _ at hb
    rw [reference_det, Real.norm_eq_abs] at hb
    simp only [Fintype.card_fin, Nat.add_sub_cancel] at hb
    have hr : 0 ≤ radius A := le_trans zero_le_one (radius_one_le hA)
    calc
      _ ≤ c * (↑(m + 1) : ℝ) * max ‖A‖ ‖reference A‖ ^ m *
          ‖A - reference A‖ := hb
      _ ≤ c * (↑(m + 1) : ℝ) * radius A ^ m * error A := by
        gcongr
        · exact max_le (norm_le_radius hA) (reference_norm_le hA)
        · exact difference_norm_le hA
      _ = _ := by push_cast; ring

private lemma power_le_one_add {t : ℝ} (ht : 0 ≤ t) {q p : ℕ} (hqp : q ≤ p) :
    t ^ q ≤ 1 + t ^ p := by
  by_cases ht1 : t ≤ 1
  · exact (pow_le_one₀ ht ht1).trans (le_add_of_nonneg_right (pow_nonneg ht p))
  · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge ht1)) hqp).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma radius_moment_bound (m : ℕ)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosSemidef) :
    radius A ^ (2 * (m + 1)) ≤
      (2 ^ (2 * m + 1) * (1 + (m + 1 : ℝ) ^ (2 * m + 1))) *
        (1 + ∑ i, |A i i| ^ (2 * (m + 1))) := by
  have hs : 0 ≤ ∑ i, A i i := Finset.sum_nonneg fun _ _ => hA.diag_nonneg
  have hsum := pow_sum_le_card_mul_sum_pow
    (s := Finset.univ) (f := fun i : Fin (m + 1) => A i i)
    (fun i _ => hA.diag_nonneg) (2 * m + 1)
  have he : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  simp only [Finset.card_univ, Fintype.card_fin, he] at hsum
  have habs : (∑ i, A i i ^ (2 * (m + 1))) =
      ∑ i, |A i i| ^ (2 * (m + 1)) := by
    exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg hA.diag_nonneg]
  rw [habs] at hsum
  have hadd := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) hs (2 * (m + 1))
  have he' : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  simp only [one_pow, he'] at hadd
  have hp : 0 ≤ (m + 1 : ℝ) ^ (2 * m + 1) := by positivity
  have hq : 0 ≤ ∑ i, |A i i| ^ (2 * (m + 1)) :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
  dsimp [radius]
  calc
    _ ≤ 2 ^ (2 * m + 1) * (1 + (∑ i, A i i) ^ (2 * (m + 1))) := hadd
    _ ≤ 2 ^ (2 * m + 1) * (1 + (m + 1 : ℝ) ^ (2 * m + 1) *
        ∑ i, |A i i| ^ (2 * (m + 1))) := by
      gcongr
      simpa only [Nat.cast_add, Nat.cast_one] using hsum
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      nlinarith

private lemma measurable_radius {X : Type*} [MeasurableSpace X] {m : ℕ}
    {G : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : ∀ i j, Measurable fun x => G x i j) : Measurable fun x => radius (G x) := by
  exact measurable_const.add (Finset.measurable_sum _ fun i _ => hG i i)

private lemma measurable_error {X : Type*} [MeasurableSpace X] {m : ℕ}
    {G : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : ∀ i j, Measurable fun x => G x i j) : Measurable fun x => error (G x) := by
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hG i.castSucc j.castSucc).sub measurable_const).abs).add
      (Finset.measurable_sum _ fun i _ => (hG i.castSucc (Fin.last m)).abs)

private lemma radius_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ) (B : ℝ)
    (G : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hG : ∀ i j, Measurable fun x => G x i j)
    (hP : ∀ x, (G x).PosSemidef)
    (hI : ∀ i, Integrable (fun x => |G x i i| ^ (2 * (m + 1))) μ)
    (hB : (∑ i, ∫ x, |G x i i| ^ (2 * (m + 1)) ∂μ) ≤ B) :
    Integrable (fun x => radius (G x) ^ (2 * (m + 1))) μ ∧
      (∫ x, radius (G x) ^ (2 * (m + 1)) ∂μ) ≤
        (2 ^ (2 * m + 1) * (1 + (m + 1 : ℝ) ^ (2 * m + 1))) * (1 + B) := by
  let K : ℝ := 2 ^ (2 * m + 1) * (1 + (m + 1 : ℝ) ^ (2 * m + 1))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum : Integrable (fun x => ∑ i, |G x i i| ^ (2 * (m + 1))) μ :=
    integrable_finsetSum _ fun i _ => hI i
  have henv : Integrable (fun x => K * (1 + ∑ i,
      |G x i i| ^ (2 * (m + 1)))) μ :=
    ((integrable_const 1).add hsum).const_mul K
  have hpow : Integrable (fun x => radius (G x) ^ (2 * (m + 1))) μ := by
    refine henv.mono' ((measurable_radius hG).pow_const _).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg
      (pow_nonneg (le_trans zero_le_one (radius_one_le (hP x))) _)]
    exact radius_moment_bound m (hP x)
  refine ⟨hpow, (integral_mono hpow henv (fun x => radius_moment_bound m (hP x))).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const 1) hsum,
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_finsetSum _ (fun i _ => hI i)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hB 1) hK

private lemma domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F f : X → ℝ} {c H : ℝ} (hF : Integrable F μ) (hf : Measurable f)
    (hc : 0 ≤ c) (hH : (∫ x, F x ∂μ) ≤ H)
    (hb : ∀ x, |f x| ≤ c * F x) :
    Integrable f μ ∧ (∫ x, |f x| ∂μ) ≤ c * H := by
  have hi : Integrable f μ := (hF.const_mul c).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  refine ⟨hi, (integral_mono hi.abs (hF.const_mul c) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hH hc

private lemma square_oscillation (K : ℝ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → ℝ) (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw4 : Integrable (fun x => w x ^ 4) μ)
    (hK4 : (∫ x, w x ^ 4 ∂μ) ≤ K) :
    let a := ∫ x, w x ∂μ
    Integrable w μ ∧ Integrable (fun x => |w x - a|) μ ∧
      Integrable (fun x => |w x ^ 2 - a ^ 2|) μ ∧ 0 ≤ a ∧
      (∫ x, |w x ^ 2 - a ^ 2| ∂μ) ≤
        Real.sqrt (4 * (1 + K + (1 + K) ^ 3)) *
          Real.sqrt (∫ x, |w x - a| ∂μ) := by
  dsimp only
  let a := ∫ x, w x ∂μ
  have henv : Integrable (fun x => 1 + w x ^ 4) μ := (integrable_const 1).add hw4
  have henvb : (∫ x, (1 + w x ^ 4) ∂μ) ≤ 1 + K := by
    rw [integral_add (integrable_const 1) hw4]
    simpa using add_le_add_right hK4 1
  obtain ⟨hwi, hwb⟩ := domination henv hwm zero_le_one henvb (fun x => by
    simpa [abs_of_nonneg (hw0 x)] using power_le_one_add (hw0 x) (show 1 ≤ 4 by omega))
  have ha0 : 0 ≤ a := integral_nonneg hw0
  have hab : a ≤ 1 + K := by
    calc
      a ≤ |a| := le_abs_self _
      _ ≤ ∫ x, |w x| ∂μ := abs_integral_le_integral_abs
      _ ≤ 1 * (1 + K) := hwb
      _ = _ := one_mul _
  have hoi : Integrable (fun x => |w x - a|) μ := (hwi.sub (integrable_const a)).abs
  have hfm : Measurable (fun x => |w x - a| * (w x + a) ^ 2) :=
    (hwm.sub measurable_const).abs.mul ((hwm.add measurable_const).pow_const 2)
  have hpos (x : X) : 0 ≤ |w x - a| * (w x + a) ^ 2 := by positivity
  have hp (x : X) : |w x - a| * (w x + a) ^ 2 ≤
      4 * (1 + w x ^ 4 + (1 + K) ^ 3) := by
    have hf : |w x - a| ≤ w x + a := abs_le.mpr ⟨by linarith [hw0 x], by linarith⟩
    have h₁ : |w x - a| * (w x + a) ^ 2 ≤ (w x + a) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hf (sq_nonneg (w x + a))]
    have h₂ := add_pow_le (hw0 x) ha0 3
    have h₃ := power_le_one_add (hw0 x) (show 3 ≤ 4 by omega)
    have h₄ := pow_le_pow_left₀ ha0 hab 3
    norm_num only [Nat.reduceSub, pow_succ, pow_zero, mul_one] at h₂
    nlinarith
  have hE : Integrable (fun x => 4 * (1 + w x ^ 4 + (1 + K) ^ 3)) μ :=
    (henv.add (integrable_const _)).const_mul 4
  have hfi : Integrable (fun x => |w x - a| * (w x + a) ^ 2) μ := by
    apply hE.mono' hfm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hpos x)] using hp x
  have hfb : (∫ x, |w x - a| * (w x + a) ^ 2 ∂μ) ≤
      4 * (1 + K + (1 + K) ^ 3) := by
    calc
      _ ≤ ∫ x, 4 * (1 + w x ^ 4 + (1 + K) ^ 3) ∂μ := integral_mono hfi hE hp
      _ = 4 * ((∫ x, (1 + w x ^ 4) ∂μ) + (1 + K) ^ 3) := by
        rw [integral_const_mul, integral_add henv (integrable_const _)]
        simp
      _ ≤ _ := by gcongr
  obtain ⟨hsi, hsb⟩ := integrable_mul_and_integral_le_sqrt hoi hfi
    (fun x => abs_nonneg (w x - a)) (fun x => add_nonneg (hw0 x) ha0)
  have heq (x : X) : |w x - a| * (w x + a) = |w x ^ 2 - a ^ 2| := by
    rw [← abs_of_nonneg (add_nonneg (hw0 x) ha0), ← abs_mul]
    congr 1
    ring
  simp only [heq] at hsi hsb
  refine ⟨hwi, hoi, hsi, ha0, hsb.trans ?_⟩
  calc
    _ ≤ Real.sqrt (∫ x, |w x - a| ∂μ) *
        Real.sqrt (4 * (1 + K + (1 + K) ^ 3)) := by gcongr
    _ = _ := mul_comm _ _

private lemma mean_centering {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (q b : X → ℝ) (c : ℝ)
    (hq : Integrable q μ) (hmean : (∫ x, q x ∂μ) = 1)
    (h₁ : Integrable (fun x => |b x - q x|) μ)
    (h₂ : Integrable (fun x => |b x - c|) μ) :
    (∫ x, |q x - 1| ∂μ) ≤
      2 * ((∫ x, |b x - q x| ∂μ) + ∫ x, |b x - c| ∂μ) := by
  have hqc : Integrable (fun x => |q x - c|) μ := (hq.sub (integrable_const c)).abs
  have hq1 : Integrable (fun x => |q x - 1|) μ := (hq.sub (integrable_const 1)).abs
  have hp (x : X) : |q x - c| ≤ |b x - q x| + |b x - c| := by
    simpa only [abs_sub_comm (q x) (b x)] using abs_sub_le (q x) (b x) c
  have hL : (∫ x, |q x - c| ∂μ) ≤
      (∫ x, |b x - q x| ∂μ) + ∫ x, |b x - c| ∂μ := by
    have hh := integral_mono hqc (h₁.add h₂) hp
    change (∫ x, |q x - c| ∂μ) ≤ ∫ x, (|b x - q x| + |b x - c|) ∂μ at hh
    rwa [integral_add h₁ h₂] at hh
  have hc : |1 - c| ≤ ∫ x, |q x - c| ∂μ := by
    have hh : |∫ x, (q x - c) ∂μ| ≤ ∫ x, |q x - c| ∂μ :=
      abs_integral_le_integral_abs
    simpa [integral_sub hq (integrable_const c), hmean] using hh
  have hh : (∫ x, |q x - 1| ∂μ) ≤ (∫ x, |q x - c| ∂μ) + |1 - c| := by
    calc
      _ ≤ ∫ x, (|q x - c| + |c - 1|) ∂μ :=
        integral_mono hq1 (hqc.add (integrable_const _)) (fun x => abs_sub_le (q x) c 1)
      _ = _ := by rw [integral_add hqc (integrable_const _)]; simp [abs_sub_comm c 1]
  linarith

private def Estimates {X : Type*} [MeasurableSpace X] (μ : Measure X) {m : ℕ}
    (G : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (C : ℝ) : Prop :=
  let w := fun x => Real.sqrt ((G x).det)
  let a := ∫ x, w x ∂μ
  let e := fun x => error (G x)
  let D := ∫ x, e x ∂μ
  let O := ∫ x, |w x - a| ∂μ
  Integrable w μ ∧ Integrable e μ ∧
    Integrable (fun x => |w x - a|) μ ∧
    Integrable (fun x => |(G x).det - G x (Fin.last m) (Fin.last m)|) μ ∧
    Integrable (fun x => |w x ^ 2 - a ^ 2|) μ ∧ 0 ≤ a ∧
    (∫ x, |(G x).det - G x (Fin.last m) (Fin.last m)| ∂μ) ≤ C * Real.sqrt D ∧
    (∫ x, |w x ^ 2 - a ^ 2| ∂μ) ≤ C * Real.sqrt O ∧
    (∫ x, |G x (Fin.last m) (Fin.last m) - 1| ∂μ) ≤
      2 * C * (Real.sqrt D + Real.sqrt O)

private lemma Estimates.mono {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {G : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {C C' : ℝ}
    (h : Estimates μ G C) (hC : C ≤ C') : Estimates μ G C' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, ha, h₆, h₇, h₈⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, h₅, ha, h₆.trans ?_, h₇.trans ?_, h₈.trans ?_⟩ <;> gcongr

private lemma rank_constant (m : ℕ) (B : ℝ) (hB1 : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (G : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
        (∀ i j, Measurable (fun x => G x i j)) →
        (∀ x, (G x).PosSemidef) →
        (∀ i, Integrable (fun x => |G x i i| ^ (2 * (m + 1))) μ) →
        (∑ i, ∫ x, |G x i i| ^ (2 * (m + 1)) ∂μ) ≤ B →
        (∫ x, G x (Fin.last m) (Fin.last m) ∂μ) = 1 → Estimates μ G C := by
  obtain ⟨c, hc, hdet⟩ := determinant_bounds m
  let L : ℝ := 2 * (m : ℝ) * m + m
  let H : ℝ := (2 ^ (2 * m + 1) * (1 + (m + 1 : ℝ) ^ (2 * m + 1))) * (1 + B)
  let K : ℝ := c ^ 2 * H
  let P : ℝ := c * (m + 1) * Real.sqrt (L * H)
  let Q : ℝ := Real.sqrt (4 * (1 + K + (1 + K) ^ 3))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  refine ⟨1 + P + Q, by linarith, ?_⟩
  intro X _ μ _ G hG hPSD hI hB hmean
  let R := fun x => radius (G x)
  let e := fun x => error (G x)
  let w := fun x => Real.sqrt ((G x).det)
  let a := ∫ x, w x ∂μ
  have hR1 (x : X) : 1 ≤ R x := radius_one_le (hPSD x)
  have hR0 (x : X) : 0 ≤ R x := le_trans zero_le_one (hR1 x)
  have hRm : Measurable R := measurable_radius hG
  have hem : Measurable e := measurable_error hG
  have he0 (x : X) : 0 ≤ e x := error_nonneg _
  have heR (x : X) : e x ≤ L * R x := error_le_radius (hPSD x)
  have hdm : Measurable (fun x => (G x).det) := by
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      (Finset.measurable_prod _ fun i _ => hG (σ i) i).const_mul _
  have hwm : Measurable w := Real.continuous_sqrt.measurable.comp hdm
  have hw0 (x : X) : 0 ≤ w x := Real.sqrt_nonneg _
  have hw2 (x : X) : w x ^ 2 = (G x).det := Real.sq_sqrt (hPSD x).det_nonneg
  obtain ⟨hRi, hRb⟩ := radius_moment μ m B G hG hPSD hI hB
  change Integrable (fun x => R x ^ (2 * (m + 1))) μ at hRi
  change (∫ x, R x ^ (2 * (m + 1)) ∂μ) ≤ H at hRb
  have hRp (x : X) (q : ℕ) (hq : q ≤ 2 * (m + 1)) :
      R x ^ q ≤ R x ^ (2 * (m + 1)) := pow_le_pow_right₀ (hR1 x) hq
  have hei : Integrable e μ := (domination hRi hem hL hRb (fun x => by
    rw [abs_of_nonneg (he0 x)]
    exact (heR x).trans (mul_le_mul_of_nonneg_left
      (by simpa using hRp x 1 (by omega)) hL))).1
  have hw4bound (x : X) : w x ^ 4 ≤ c ^ 2 * R x ^ (2 * (m + 1)) := by
    calc
      w x ^ 4 = |(G x).det| ^ 2 := by rw [sq_abs, ← hw2 x]; ring
      _ ≤ (c * R x ^ (m + 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hdet (G x) (hPSD x)).1 2
      _ = _ := by rw [mul_pow, ← pow_mul]; congr 2; omega
  obtain ⟨hw4i, hw4b⟩ := domination hRi (hwm.pow_const 4) (sq_nonneg c) hRb
    (fun x => by rw [abs_of_nonneg (pow_nonneg (hw0 x) 4)]; exact hw4bound x)
  have hw4b' : (∫ x, w x ^ 4 ∂μ) ≤ K := by
    simpa only [abs_of_nonneg (pow_nonneg (hw0 _) 4)] using hw4b
  obtain ⟨hwi, hoi, hsi, ha0, hsb⟩ := square_oscillation K μ w hwm hw0 hw4i hw4b'
  have hEm : Measurable (fun x => e x * (R x ^ m) ^ 2) :=
    hem.mul ((hRm.pow_const m).pow_const 2)
  have hEb (x : X) : e x * (R x ^ m) ^ 2 ≤ L * R x ^ (2 * (m + 1)) := by
    calc
      _ ≤ (L * R x) * (R x ^ m) ^ 2 :=
        mul_le_mul_of_nonneg_right (heR x) (sq_nonneg _)
      _ = L * R x ^ (2 * m + 1) := by rw [← pow_mul]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRp x (2 * m + 1) (by omega)) hL
  obtain ⟨hEi, hEb'⟩ := domination hRi hEm hL hRb (fun x => by
    rw [abs_of_nonneg (mul_nonneg (he0 x) (sq_nonneg _))]
    exact hEb x)
  have hEb'' : (∫ x, e x * (R x ^ m) ^ 2 ∂μ) ≤ L * H := by
    simpa only [abs_of_nonneg (mul_nonneg (he0 _) (sq_nonneg _))] using hEb'
  obtain ⟨hewi, hewb⟩ := integrable_mul_and_integral_le_sqrt hei hEi he0
    (fun x => pow_nonneg (hR0 x) m)
  have hΔm : Measurable (fun x => |(G x).det - G x (Fin.last m) (Fin.last m)|) :=
    (hdm.sub (hG _ _)).abs
  have hck : 0 ≤ c * (m + 1 : ℝ) := by positivity
  have hΔb (x : X) : |(G x).det - G x (Fin.last m) (Fin.last m)| ≤
      (c * (m + 1 : ℝ)) * (e x * R x ^ m) := by
    simpa only [mul_assoc] using (hdet (G x) (hPSD x)).2
  have hΔi : Integrable (fun x => |(G x).det - G x (Fin.last m) (Fin.last m)|) μ := by
    apply (hewi.const_mul (c * (m + 1 : ℝ))).mono' hΔm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_abs] using hΔb x
  have hΔ : (∫ x, |(G x).det - G x (Fin.last m) (Fin.last m)| ∂μ) ≤
      P * Real.sqrt (∫ x, e x ∂μ) := by
    calc
      _ ≤ ∫ x, (c * (m + 1 : ℝ)) * (e x * R x ^ m) ∂μ :=
        integral_mono hΔi (hewi.const_mul _) hΔb
      _ = (c * (m + 1 : ℝ)) * ∫ x, e x * R x ^ m ∂μ := integral_const_mul _ _
      _ ≤ (c * (m + 1 : ℝ)) * (Real.sqrt (∫ x, e x ∂μ) *
          Real.sqrt (∫ x, e x * (R x ^ m) ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hewb hck
      _ ≤ (c * (m + 1 : ℝ)) * (Real.sqrt (∫ x, e x ∂μ) *
          Real.sqrt (L * H)) := by gcongr
      _ = _ := by dsimp [P]; ring
  have hqi : Integrable (fun x => G x (Fin.last m) (Fin.last m)) μ := by
    apply (domination hRi (hG _ _) zero_le_one hRb (fun x => ?_)).1
    simpa only [one_mul] using (entry_le_radius (hPSD x) _ _).trans
      (by simpa using hRp x 1 (by omega))
  have hcenter := mean_centering μ (fun x => G x (Fin.last m) (Fin.last m))
    (fun x => w x ^ 2) (a ^ 2) hqi hmean
    (by simpa only [hw2] using hΔi) hsi
  change Estimates μ G (1 + P + Q)
  refine ⟨hwi, hei, hoi, hΔi, hsi, ha0, hΔ.trans ?_, hsb.trans ?_, hcenter.trans ?_⟩
  · gcongr; linarith
  · change Q * _ ≤ _
    gcongr
    linarith
  · have hh := add_le_add (by simpa only [hw2] using hΔ) hsb
    calc
      2 * ((∫ x, |w x ^ 2 - G x (Fin.last m) (Fin.last m)| ∂μ) +
          ∫ x, |w x ^ 2 - a ^ 2| ∂μ) ≤
          2 * (P * Real.sqrt (∫ x, e x ∂μ) + Q * Real.sqrt (∫ x, |w x - a| ∂μ)) :=
        by simpa only [hw2] using
          (mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num))
      _ ≤ _ := by
        have hd0 := Real.sqrt_nonneg (∫ x, e x ∂μ)
        have ho0 := Real.sqrt_nonneg (∫ x, |w x - a| ∂μ)
        dsimp only [Estimates]
        nlinarith

/-- Uniform determinant and square-oscillation interpolation from diagonal moments
of a measurable positive semidefinite matrix field on a probability space. -/
theorem exists_gramMomentInterpolation_constant :
  ∀ (N : ℕ) (B : ℝ), 1 ≤ N → 1 ≤ B →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (m : ℕ), m + 1 ≤ N →
        ∀ G : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        (∀ i j, Measurable (fun x => G x i j)) →
        (∀ x, (G x).PosSemidef) →
        (∀ i, Integrable (fun x => |G x i i| ^ (2 * (m + 1))) μ) →
        (∑ i, ∫ x, |G x i i| ^ (2 * (m + 1)) ∂μ) ≤ B →
        (∫ x, G x (Fin.last m) (Fin.last m) ∂μ) = 1 →
        let w := fun x => Real.sqrt ((G x).det)
        let a := ∫ x, w x ∂μ
        let e := fun x =>
          (∑ i : Fin m, ∑ j : Fin m,
            |G x i.castSucc j.castSucc - (if i = j then 1 else 0)|) +
          ∑ i : Fin m, |G x i.castSucc (Fin.last m)|
        let D := ∫ x, e x ∂μ
        let O := ∫ x, |w x - a| ∂μ
        Integrable w μ ∧ Integrable e μ ∧
        Integrable (fun x => |w x - a|) μ ∧
        Integrable (fun x => |(G x).det - G x (Fin.last m) (Fin.last m)|) μ ∧
        Integrable (fun x => |w x ^ 2 - a ^ 2|) μ ∧
        0 ≤ a ∧
        (∫ x, |(G x).det - G x (Fin.last m) (Fin.last m)| ∂μ) ≤ C * Real.sqrt D ∧
        (∫ x, |w x ^ 2 - a ^ 2| ∂μ) ≤ C * Real.sqrt O ∧
        (∫ x, |G x (Fin.last m) (Fin.last m) - 1| ∂μ) ≤
          2 * C * (Real.sqrt D + Real.sqrt O) := by
  classical
  intro N B hN hB
  choose c hc using fun i : Fin N => rank_constant (i : ℕ) B hB
  have hs : 0 ≤ ∑ i : Fin N, c i :=
    Finset.sum_nonneg fun i _ => le_trans zero_le_one (hc i).1
  refine ⟨1 + ∑ i : Fin N, c i, by linarith, ?_⟩
  intro X _ μ _ m hm G hG hP hI hM hmean
  let i : Fin N := ⟨m, by omega⟩
  have hi : c i ≤ ∑ j : Fin N, c j :=
    Finset.single_le_sum (fun j _ => le_trans zero_le_one (hc j).1) (Finset.mem_univ i)
  change Estimates μ G (1 + ∑ i : Fin N, c i)
  exact ((hc i).2 X μ G hG hP hI hM hmean).mono (by linarith)

end RicciFlow.Analysis.Matrix
