/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.JetBounds
import Mathlib.Analysis.Distribution.TemperateGrowth

/-! # Polynomial growth of derivatives under exterior coordinate operations -/

open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
namespace BryantBlueprint
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The global Mathlib bounds imply the exterior bounds, with constants absorbed in a power. -/
theorem polynomialJetGrowth_of_temperate {f : E → F} (h : Function.HasTemperateGrowth f) :
    PolynomialJetGrowth f := by
  intro n
  obtain ⟨k, C, hC, hbound⟩ := h.norm_iteratedFDeriv_le_uniform n
  refine ⟨k + 1, ?_⟩
  have hnorm : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  filter_upwards [hnorm.eventually (eventually_ge_atTop (max 1 (C * 2 ^ k)))] with x hx
  intro j hj
  have h₁ : 1 ≤ ‖x‖ := (le_max_left ..).trans hx
  calc
    _ ≤ C * (1 + ‖x‖) ^ k := hbound j hj x
    _ ≤ C * (2 * ‖x‖) ^ k := by gcongr; linarith
    _ = (C * 2 ^ k) * ‖x‖ ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ ‖x‖ * ‖x‖ ^ k := mul_le_mul_of_nonneg_right ((le_max_right ..).trans hx) (by positivity)
    _ = _ := by ring

/-- Faà di Bruno with polynomially bounded derivatives along the image. -/
theorem PolynomialJetGrowth.comp_of_bounds {U : Set E} {V : Set F} (hU : IsOpen U)
    (hV : IsOpen V) (hU_tail : U ∈ comap (norm : E → ℝ) atTop) {f : E → F} {g : F → G}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V) (hm : MapsTo f U V)
    (hF : PolynomialJetGrowth f)
    (hG : ∀ n : ℕ, ∃ m : ℕ, ∀ᶠ x in comap (norm : E → ℝ) atTop,
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ ‖x‖ ^ m) : PolynomialJetGrowth (g ∘ f) := by
  intro n
  obtain ⟨m, hm'⟩ := hG n
  obtain ⟨l, hl⟩ := hF n
  refine ⟨m + l * n + 1, ?_⟩
  have hnorm : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  filter_upwards [hm', hl, hU_tail, hnorm.eventually
    (eventually_ge_atTop (max 1 (n.factorial : ℝ)))] with x hGx hFx hx hr
  intro j hj
  have h₁ : 1 ≤ ‖x‖ := (le_max_left ..).trans hr
  have hD : 1 ≤ ‖x‖ ^ l := one_le_pow₀ h₁
  rw [← iteratedFDerivWithin_of_isOpen j hU hx]
  apply (norm_iteratedFDerivWithin_comp_le hg hf (by simp : (j : ℕ∞ω) ≤ ∞)
    hV.uniqueDiffOn hU.uniqueDiffOn hm hx (C := ‖x‖ ^ m) (D := ‖x‖ ^ l) ?_ ?_).trans
  · have hj' : (j.factorial : ℝ) ≤ ‖x‖ :=
      (show (j.factorial : ℝ) ≤ n.factorial by exact_mod_cast Nat.factorial_le hj).trans
        ((le_max_right ..).trans hr)
    rw [pow_add, pow_add, pow_mul, pow_one]
    calc
      _ ≤ ‖x‖ * ‖x‖ ^ m * (‖x‖ ^ l) ^ n := by gcongr
      _ = _ := by ring
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hV (hm hx)]
    exact hGx i (hi.trans hj)
  · intro i hi hij
    rw [iteratedFDerivWithin_of_isOpen i hU hx]
    exact (hFx i (hij.trans hj)).trans (le_self_pow₀ hD (by omega))

/-- The one-variable estimates needed for a smooth radial coefficient on the positive ray. -/
def PolynomialDerivativesAtTop (σ : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ m : ℕ, ∀ᶠ r : ℝ in atTop, ‖iteratedDeriv j σ r‖ ≤ r ^ m

/-- Finitely many derivative bounds can be taken with one exponent and tail. -/
theorem PolynomialDerivativesAtTop.uniform {σ : ℝ → ℝ} (h : PolynomialDerivativesAtTop σ) (n : ℕ) :
    ∃ m : ℕ, ∀ᶠ r : ℝ in atTop, ∀ j ≤ n, ‖iteratedFDeriv ℝ j σ r‖ ≤ r ^ m := by
  choose p hp using h
  let m := ∑ i ∈ Finset.range (n + 1), p i
  refine ⟨m, ?_⟩
  have hall := (Filter.eventually_all_finset (Finset.range (n + 1))).2 fun i _ => hp i
  filter_upwards [hall, eventually_ge_atTop (1 : ℝ)] with r hr hr₁
  intro j hj
  have hj' := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hr j hj').trans (pow_le_pow_right₀ hr₁
    (Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hj'))

/-- Positive real powers and their derivatives have polynomial growth on the positive tail. -/
theorem polynomialDerivativesAtTop_rpow (a : ℝ) :
    PolynomialDerivativesAtTop (fun r : ℝ => r ^ a) := by
  intro j
  obtain ⟨k, hk⟩ := exists_nat_ge (a - j)
  let C := ‖Polynomial.eval a (descPochhammer ℝ j)‖
  refine ⟨k + 1, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 C)] with r hr
  have h₁ : 1 ≤ r := (le_max_left ..).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le h₁
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, norm_mul, Real.norm_of_nonneg
    (Real.rpow_nonneg hr₀.le _)]
  have hb : r ^ (a - j) ≤ r ^ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hk
  calc
    _ ≤ r * r ^ k := mul_le_mul ((le_max_right 1 C).trans hr) hb
      (Real.rpow_nonneg hr₀.le _) hr₀.le
    _ = _ := by ring

/-- Scalar composition along a positive escaping coordinate with polynomial jets. -/
theorem PolynomialJetGrowth.comp_positive_tail {U : Set E} {a : ℝ} {f : E → ℝ} {σ : ℝ → F}
    (hU : IsOpen U) (hU_tail : U ∈ comap (norm : E → ℝ) atTop)
    (hf : ContDiffOn ℝ ∞ f U) (hσ : ContDiffOn ℝ ∞ σ (Ioi a)) (hmap : MapsTo f U (Ioi a))
    (hF : PolynomialJetGrowth f) (hlim : Tendsto f (comap (norm : E → ℝ) atTop) atTop)
    (hσjets : ∀ n : ℕ, ∃ k : ℕ, ∀ᶠ s : ℝ in atTop,
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i σ s‖ ≤ s ^ k) : PolynomialJetGrowth (σ ∘ f) := by
  apply hF.comp_of_bounds hU isOpen_Ioi hU_tail hf hσ hmap
  intro n
  obtain ⟨k, hk⟩ := hσjets n
  obtain ⟨m, hm⟩ := hF 0
  refine ⟨m * k, ?_⟩
  filter_upwards [hlim.eventually hk, hm, hlim.eventually (eventually_ge_atTop 0)]
    with x hx hx' hpos
  intro i hi
  have hbase := hx' 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hpos] at hbase
  exact (hx i hi).trans (by rw [pow_mul]; gcongr)

section Inner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Euclidean norm has polynomially bounded jets at infinity. -/
theorem polynomialJetGrowth_norm : PolynomialJetGrowth (norm : H → ℝ) := by
  let U := {x : H | 0 < ‖x‖}
  let f := fun x : H => ‖x‖ ^ 2
  let σ := fun s : ℝ => s ^ (1 / 2 : ℝ)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hnorm : Tendsto (norm : H → ℝ) (comap norm atTop) atTop := tendsto_comap
  have hσ : ContDiffOn ℝ ∞ σ (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun x (hx : 0 < x) => hx.ne'
  have hF := polynomialJetGrowth_of_temperate (Function.hasTemperateGrowth_norm_sq H)
  have hlim : Tendsto f (comap (norm : H → ℝ) atTop) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hnorm
  have h := hF.comp_positive_tail hU (hnorm.eventually (eventually_gt_atTop 0))
    (contDiff_norm_sq ℝ).contDiffOn hσ (fun x hx => show 0 < ‖x‖ ^ 2 from sq_pos_of_pos hx) hlim
    (polynomialDerivativesAtTop_rpow (1 / 2)).uniform
  have he : σ ∘ f = (norm : H → ℝ) := by
    funext x
    exact (Real.sqrt_eq_rpow _).symm.trans (Real.sqrt_sq (norm_nonneg x))
  exact he ▸ h

/-- Transfer one-variable derivative estimates to a Cartesian radial coefficient on an end. -/
theorem polynomialJetGrowth_radial {a : ℝ} {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ ∞ σ (Ioi a))
    (hσjets : PolynomialDerivativesAtTop σ) : PolynomialJetGrowth (fun x : H => σ ‖x‖) := by
  let U := {x : H | max 0 a < ‖x‖}
  have hN : Tendsto (norm : H → ℝ) (comap norm atTop) atTop := tendsto_comap
  apply polynomialJetGrowth_norm.comp_positive_tail (U := U) (a := a)
    (isOpen_lt continuous_const continuous_norm) (hN.eventually (eventually_gt_atTop _)) _ hσ
    (fun x hx => show a < ‖x‖ from (le_max_right 0 a).trans_lt hx) hN hσjets.uniform
  intro x hx
  exact (contDiffAt_norm ℝ (norm_pos_iff.mp ((le_max_left ..).trans_lt hx))).contDiffWithinAt

end Inner

/-- Local multiplication by a scalar with polynomial jets preserves polynomial growth. -/
theorem PolynomialJetGrowth.smul_on {U : Set E} (hU : IsOpen U)
    (hU_tail : U ∈ comap (norm : E → ℝ) atTop) {a : E → ℝ} {f : E → F}
    (ha : ContDiffOn ℝ ∞ a U) (hf : ContDiffOn ℝ ∞ f U)
    (hA : PolynomialJetGrowth a) (hF : PolynomialJetGrowth f) :
    PolynomialJetGrowth (fun x => a x • f x) := by
  intro n
  obtain ⟨k, hk⟩ := hA n
  obtain ⟨l, hl⟩ := hF n
  refine ⟨k + l + 1, ?_⟩
  have hN : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  filter_upwards [hk, hl, hU_tail, hN.eventually (eventually_ge_atTop ((2 : ℝ) ^ n))]
    with x hax hfx hx hr
  intro j hj
  rw [← iteratedFDerivWithin_of_isOpen j hU hx]
  apply (norm_iteratedFDerivWithin_smul_le ha hf hU.uniqueDiffOn hx
    (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖x‖ ^ k * ‖x‖ ^ l := by
      apply Finset.sum_le_sum
      intro i hi
      rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (j - i) hU hx]
      gcongr
      · exact hax i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
      · exact hfx _ ((Nat.sub_le j i).trans hj)
    _ = (2 : ℝ) ^ j * ‖x‖ ^ k * ‖x‖ ^ l := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ ‖x‖ * ‖x‖ ^ k * ‖x‖ ^ l := by
      gcongr
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans hr
    _ = _ := by ring

/-- One derivative leaves the class of functions with polynomially bounded jets invariant. -/
theorem PolynomialJetGrowth.fderiv {f : E → F} (h : PolynomialJetGrowth f) :
    PolynomialJetGrowth (fderiv ℝ f) := by
  intro n
  obtain ⟨m, hm⟩ := h (n + 1)
  exact ⟨m, hm.mono fun x hx i hi => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hx _ (by omega)⟩

end BryantBlueprint
