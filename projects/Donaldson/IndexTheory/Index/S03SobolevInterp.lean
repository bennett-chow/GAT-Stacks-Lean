import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IndexTheory.Index.FiniteMixedProducts
import Mathlib.Tactic.Linter

/-!
# S03 products: Gagliardo–Nirenberg interpolation `‖∂u‖²_{L⁴} ≤ C sup|u| ‖∂²u‖_{L²}`

The one-direction interpolation inequality used by Π1 (`S03Products.CliffordH1Bound`), for smooth
compactly supported functions on `ℝᵈ` (any `d`), by a single integration by parts.

* Scalar (`Scalar` section): `integral_pow_four_eq` (`∫ (∂ᵥf)⁴ = -3 ∫ f (∂ᵥf)² ∂ᵥ∂ᵥf`) and
  `sqrt_integral_pow_four_le`: `√∫(∂ᵥf)⁴ ≤ 3 S √∫(∂ᵥ∂ᵥf)²` whenever `|f| ≤ S`.
* Codex word form (`Words` section): `eLpNorm_four_dir_le` (scalar `L⁴` form) and
  `exists_eLpNorm_four_word_le`: for finite-dimensional `F`, one constant `C` with
  `‖∂ᵢu‖_{L⁴} ≤ C √(S ‖∂ᵢ∂ᵢu‖_{L²})` (ordered words `orderedPartial 1 ![i]`,
  `orderedPartial 2 ![i, i]`) whenever `‖u‖ ≤ S`.

Transplanted from the pi-products scout probes `scoutpi-2g` and `scoutpi-4e`.
-/

noncomputable section

namespace IndexTheory.Index.S03SobolevInterp

section Scalar
open MeasureTheory
open scoped ContDiff

variable {d : ℕ}
local notation "E4" => EuclideanSpace ℝ (Fin d)

theorem dir_contDiff {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (v : E4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_cube {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g) (v x : E4) :
    fderiv ℝ (fun y => g y ^ 3) x v = 3 * (g x ^ 2 * fderiv ℝ g x v) := by
  rw [((hg.differentiable (by simp) x).hasFDerivAt.pow 3).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  norm_num
  ring

theorem hasCompactSupport_sq {a : E4 → ℝ} (ha : HasCompactSupport a) :
    HasCompactSupport (fun x => a x ^ 2) :=
  ha.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

theorem integrable_mul {a b : E4 → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : HasCompactSupport a) : Integrable (fun x => a x * b x) volume :=
  (ha.mul hb).integrable_of_hasCompactSupport (hc.mul_right (f' := b))

/-- Integration by parts with `g = ∂ᵥf`: `∫ g⁴ = -3 ∫ f g² ∂ᵥg`. -/
theorem integral_pow_four_eq {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : E4) :
    ∫ x, (fderiv ℝ f x v) ^ 4 =
      -(3 * ∫ x, f x * ((fderiv ℝ f x v) ^ 2 *
        fderiv ℝ (fun y => fderiv ℝ f y v) x v)) := by
  have hg := dir_contDiff hf v
  have hgc : HasCompactSupport (fun x => fderiv ℝ f x v) := hc.fderiv_apply ℝ v
  have hg3 : ContDiff ℝ ∞ (fun x => (fderiv ℝ f x v) ^ 3) := hg.pow 3
  have hdg3 : Continuous (fun x => fderiv ℝ (fun y => (fderiv ℝ f y v) ^ 3) x v) :=
    (hg3.continuous_fderiv (by simp)).clm_apply continuous_const
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := f) (g := fun y => (fderiv ℝ f y v) ^ 3) (v := v)
    (integrable_mul hg.continuous (hg.continuous.pow 3) hgc)
    (integrable_mul hf.continuous hdg3 hc)
    (integrable_mul hf.continuous (hg.continuous.pow 3) hc)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg3.differentiable (by simp) x)
  have hl : (∫ x, f x * fderiv ℝ (fun y => (fderiv ℝ f y v) ^ 3) x v) =
      3 * ∫ x, f x * ((fderiv ℝ f x v) ^ 2 * fderiv ℝ (fun y => fderiv ℝ f y v) x v) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change f x * fderiv ℝ (fun y => (fderiv ℝ f y v) ^ 3) x v =
      3 * (f x * ((fderiv ℝ f x v) ^ 2 * fderiv ℝ (fun y => fderiv ℝ f y v) x v))
    rw [fderiv_cube hg v x]
    ring
  have hr : (∫ x, fderiv ℝ f x v * (fderiv ℝ f x v) ^ 3) = ∫ x, (fderiv ℝ f x v) ^ 4 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change fderiv ℝ f x v * (fderiv ℝ f x v) ^ 3 = (fderiv ℝ f x v) ^ 4
    ring
  rw [hl, hr] at hibp
  linarith

/-- The interpolation inequality, in Bochner-integral form:
`(∫ (∂ᵥf)⁴)^{1/2} ≤ 3 S (∫ (∂ᵥ∂ᵥf)²)^{1/2}` whenever `|f| ≤ S`. -/
theorem sqrt_integral_pow_four_le {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (v : E4) {S : ℝ} (hS : ∀ x, |f x| ≤ S) :
    √(∫ x, (fderiv ℝ f x v) ^ 4) ≤
      3 * S * √(∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2) := by
  have hg := dir_contDiff hf v
  have hgc : HasCompactSupport (fun x => fderiv ℝ f x v) := hc.fderiv_apply ℝ v
  have hh := dir_contDiff hg v
  have hhc : HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) :=
    hgc.fderiv_apply ℝ v
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have hibp := integral_pow_four_eq hf hc v
  have hA : Integrable (fun x => f x * ((fderiv ℝ f x v) ^ 2 *
      fderiv ℝ (fun y => fderiv ℝ f y v) x v)) volume :=
    integrable_mul hf.continuous ((hg.continuous.pow 2).mul hh.continuous) hc
  have hB : Integrable (fun x => (fderiv ℝ f x v) ^ 2 *
      |fderiv ℝ (fun y => fderiv ℝ f y v) x v|) volume :=
    integrable_mul (hg.continuous.pow 2) hh.continuous.abs (hasCompactSupport_sq hgc)
  have habs : |∫ x, f x * ((fderiv ℝ f x v) ^ 2 * fderiv ℝ (fun y => fderiv ℝ f y v) x v)| ≤
      S * ∫ x, (fderiv ℝ f x v) ^ 2 * |fderiv ℝ (fun y => fderiv ℝ f y v) x v| := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono hA.abs (hB.const_mul S) ?_)
    intro x
    change |f x * ((fderiv ℝ f x v) ^ 2 * fderiv ℝ (fun y => fderiv ℝ f y v) x v)| ≤
      S * ((fderiv ℝ f x v) ^ 2 * |fderiv ℝ (fun y => fderiv ℝ f y v) x v|)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (fderiv ℝ f x v))]
    exact mul_le_mul_of_nonneg_right (hS x) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hg2 : MemLp (fun x => (fderiv ℝ f x v) ^ 2) (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = (2 : ENNReal) by norm_num]
    exact (hg.continuous.pow 2).memLp_of_hasCompactSupport (hasCompactSupport_sq hgc)
  have hh2 : MemLp (fun x => |fderiv ℝ (fun y => fderiv ℝ f y v) x v|) (ENNReal.ofReal 2)
      volume := by
    rw [show ENNReal.ofReal 2 = (2 : ENNReal) by norm_num]
    exact hh.continuous.abs.memLp_of_hasCompactSupport hhc.abs
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => sq_nonneg (fderiv ℝ f x v))
    (Filter.Eventually.of_forall fun x => abs_nonneg (fderiv ℝ (fun y => fderiv ℝ f y v) x v))
    hg2 hh2
  have e1 : (∫ x, ((fderiv ℝ f x v) ^ 2) ^ (2 : ℝ)) = ∫ x, (fderiv ℝ f x v) ^ 4 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ((fderiv ℝ f x v) ^ 2) ^ (2 : ℝ) = (fderiv ℝ f x v) ^ 4
    rw [Real.rpow_two, ← pow_mul]
  have e2 : (∫ x, |fderiv ℝ (fun y => fderiv ℝ f y v) x v| ^ (2 : ℝ)) =
      ∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change |fderiv ℝ (fun y => fderiv ℝ f y v) x v| ^ (2 : ℝ) =
      (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2
    rw [Real.rpow_two, sq_abs]
  rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  have hI4 : 0 ≤ ∫ x, (fderiv ℝ f x v) ^ 4 := integral_nonneg fun x => by positivity
  have hXX := Real.mul_self_sqrt hI4
  have hX0 := Real.sqrt_nonneg (∫ x, (fderiv ℝ f x v) ^ 4)
  have hY0 := Real.sqrt_nonneg (∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2)
  have h1 := neg_abs_le
    (∫ x, f x * ((fderiv ℝ f x v) ^ 2 * fderiv ℝ (fun y => fderiv ℝ f y v) x v))
  have h2 := mul_le_mul_of_nonneg_left hCS hS0
  have hmain : √(∫ x, (fderiv ℝ f x v) ^ 4) * √(∫ x, (fderiv ℝ f x v) ^ 4) ≤
      3 * S * (√(∫ x, (fderiv ℝ f x v) ^ 4) *
        √(∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2)) := by
    rw [hXX]
    linarith
  rcases hX0.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]
    positivity

end Scalar

section Words
open MeasureTheory IndexTheory.Index OrderedWordNorm
open scoped ContDiff ENNReal

variable {d : ℕ}
local notation "E4" => EuclideanSpace ℝ (Fin d)
local notation "e" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- Scalar `L⁴` form: `‖∂ᵥf‖_{L⁴} ≤ √(3 S ‖∂ᵥ∂ᵥf‖_{L²})`. -/
theorem eLpNorm_four_dir_le {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : E4) {S : ℝ} (hS : ∀ x, |f x| ≤ S) :
    eLpNorm (fun x => fderiv ℝ f x v) 4 volume ≤
      ENNReal.ofReal (√(3 * S * (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v)
        2 volume).toReal)) := by
  have hg := dir_contDiff hf v
  have hgc : HasCompactSupport (fun x => fderiv ℝ f x v) := hc.fderiv_apply ℝ v
  have hh := dir_contDiff hg v
  have hhc : HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) :=
    hgc.fderiv_apply ℝ v
  have hg4 : MemLp (fun x => fderiv ℝ f x v) 4 volume :=
    hg.continuous.memLp_of_hasCompactSupport hgc
  have hh2 : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) 2 volume :=
    hh.continuous.memLp_of_hasCompactSupport hhc
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have hmain := sqrt_integral_pow_four_le hf hc v hS
  rw [hg4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [hh2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have e4 : (∫ x, ‖fderiv ℝ f x v‖ ^ ((4 : ℝ≥0∞).toReal)) = ∫ x, (fderiv ℝ f x v) ^ 4 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ‖fderiv ℝ f x v‖ ^ ((4 : ℝ≥0∞).toReal) = (fderiv ℝ f x v) ^ 4
    rw [show ((4 : ℝ≥0∞).toReal) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, Even.pow_abs (by decide)]
  have e2 : (∫ x, ‖fderiv ℝ (fun y => fderiv ℝ f y v) x v‖ ^ ((2 : ℝ≥0∞).toReal)) =
      ∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ‖fderiv ℝ (fun y => fderiv ℝ f y v) x v‖ ^ ((2 : ℝ≥0∞).toReal) =
      (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2
    rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, sq_abs]
  rw [e4, e2]
  have hI4 : 0 ≤ ∫ x, (fderiv ℝ f x v) ^ 4 := integral_nonneg fun x => by positivity
  have hI2 : 0 ≤ ∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2 :=
    integral_nonneg fun x => by positivity
  have hq4 : (∫ x, (fderiv ℝ f x v) ^ 4) ^ ((4 : ℝ≥0∞).toReal⁻¹) =
      √(√(∫ x, (fderiv ℝ f x v) ^ 4)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hI4]
    norm_num
  have hq2 : (∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2) ^ ((2 : ℝ≥0∞).toReal⁻¹) =
      √(∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hq4, hq2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  calc √(∫ x, (fderiv ℝ f x v) ^ 4)
      ≤ 3 * S * √(∫ x, (fderiv ℝ (fun y => fderiv ℝ f y v) x v) ^ 2) := hmain
    _ = _ := by ring

theorem dirV_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E4 → F}
    (hu : ContDiff ℝ ∞ u) (v : E4) : ContDiff ℝ ∞ (fun x => fderiv ℝ u x v) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A continuous linear functional commutes with a directional derivative. -/
theorem fderiv_clm_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] ℝ) {u : E4 → F} (hu : ContDiff ℝ ∞ u) (v x : E4) :
    fderiv ℝ (fun y => L (u y)) x v = L (fderiv ℝ u x v) := by
  have h := (L.hasFDerivAt.comp x ((hu.differentiable (by simp)) x).hasFDerivAt).fderiv
  exact congrArg (fun T : E4 →L[ℝ] ℝ => T v) h

/-- **Vector-valued interpolation in Codex word form.** One constant (depending only on `F`)
with `‖∂ᵢu‖_{L⁴} ≤ C √(S ‖∂ᵢ∂ᵢu‖_{L²})` whenever `‖u‖ ≤ S`. -/
theorem exists_eLpNorm_four_word_le (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E4 → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ (S : ℝ), (∀ x, ‖u x‖ ≤ S) → ∀ i : Fin d,
        eLpNorm (orderedPartial 1 ![i] u) 4 volume ≤
          ENNReal.ofReal (C * √(S * (eLpNorm (orderedPartial 2 ![i, i] u) 2 volume).toReal)) := by
  classical
  let b := Module.finBasis ℝ F
  let L (k : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (b.coord k)
  refine ⟨∑ k, ‖b k‖ * (√3 * ‖L k‖), Finset.sum_nonneg fun k _ => by positivity, ?_⟩
  intro u hu hc S hS i
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  -- the first and second words, unfolded
  have w1 : orderedPartial 1 ![i] u = fun x => fderiv ℝ u x (e i) := rfl
  have w2 : orderedPartial 2 ![i, i] u =
      fun x => fderiv ℝ (fun y => fderiv ℝ u y (e i)) x (e i) := rfl
  rw [w1, w2]
  have hdu := dirV_contDiff hu (e i)
  -- coordinates
  let f (k : Fin (Module.finrank ℝ F)) : E4 → ℝ := fun x => L k (u x)
  have hf (k) : ContDiff ℝ ∞ (f k) := (L k).contDiff.comp hu
  have hfc (k) : HasCompactSupport (f k) := hc.comp_left (L k).map_zero
  have hfS (k) (x : E4) : |f k x| ≤ ‖L k‖ * S := by
    rw [← Real.norm_eq_abs]
    exact ((L k).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hS x) (norm_nonneg _))
  have hd1 (k) (x : E4) : fderiv ℝ (f k) x (e i) = L k (fderiv ℝ u x (e i)) :=
    fderiv_clm_dir (L k) hu (e i) x
  have hd2 (k) (x : E4) : fderiv ℝ (fun y => fderiv ℝ (f k) y (e i)) x (e i) =
      L k (fderiv ℝ (fun y => fderiv ℝ u y (e i)) x (e i)) := by
    have : (fun y => fderiv ℝ (f k) y (e i)) = fun y => L k (fderiv ℝ u y (e i)) :=
      funext (hd1 k)
    rw [this]
    exact fderiv_clm_dir (L k) hdu (e i) x
  -- pointwise reconstruction
  have hsum : (fun x => fderiv ℝ u x (e i)) =
      ∑ k, fun x => fderiv ℝ (f k) x (e i) • b k := by
    funext x
    rw [Finset.sum_apply]
    simp_rw [hd1]
    exact (b.sum_repr (fderiv ℝ u x (e i))).symm
  rw [congrArg (fun φ : E4 → F => eLpNorm φ 4 volume) hsum]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  set N := (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (e i)) x (e i)) 2 volume).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hpiece (k) : eLpNorm (fun x => fderiv ℝ (f k) x (e i) • b k) 4 volume ≤
      ENNReal.ofReal (‖b k‖ * (√3 * ‖L k‖) * √(S * N)) := by
    have hsm : eLpNorm (fun x => fderiv ℝ (f k) x (e i) • b k) 4 volume ≤
        ENNReal.ofReal ‖b k‖ * eLpNorm (fun x => fderiv ℝ (f k) x (e i)) 4 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (((dir_contDiff (hf k) (e i)).continuous.smul
          continuous_const).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => (norm_smul _ _).trans_le (le_of_eq (mul_comm _ _)))
        4
    have hsc := eLpNorm_four_dir_le (hf k) (hfc k) (e i) (hfS k)
    have h2 : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (f k) y (e i)) x (e i)) 2
        volume).toReal ≤ ‖L k‖ * N := by
      have hmem : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ u y (e i)) x (e i)) 2 volume :=
        (dirV_contDiff hdu (e i)).continuous.memLp_of_hasCompactSupport
          ((hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i))
      have hle : eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (f k) y (e i)) x (e i)) 2
          volume ≤ ENNReal.ofReal ‖L k‖ *
            eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (e i)) x (e i)) 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((dir_contDiff (dir_contDiff (hf k) (e i)) (e i)).continuous.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by rw [hd2]; exact (L k).le_opNorm _) 2
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hmem.eLpNorm_ne_top) hle
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] using this
    have hsq : √(3 * (‖L k‖ * S) *
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (f k) y (e i)) x (e i)) 2
          volume).toReal) ≤ √3 * ‖L k‖ * √(S * N) := by
      have hL := norm_nonneg (L k)
      calc _ ≤ √(3 * (‖L k‖ * S) * (‖L k‖ * N)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = √3 * ‖L k‖ * √(S * N) := by
            rw [show 3 * (‖L k‖ * S) * (‖L k‖ * N) = 3 * ‖L k‖ ^ 2 * (S * N) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_sq hL]
    calc _ ≤ ENNReal.ofReal ‖b k‖ * eLpNorm (fun x => fderiv ℝ (f k) x (e i)) 4 volume := hsm
      _ ≤ ENNReal.ofReal ‖b k‖ * ENNReal.ofReal (√3 * ‖L k‖ * √(S * N)) :=
          by gcongr; exact hsc.trans (ENNReal.ofReal_le_ofReal hsq)
      _ = _ := by rw [← ENNReal.ofReal_mul (norm_nonneg _)]; ring_nf
  calc ∑ k, eLpNorm (fun x => fderiv ℝ (f k) x (e i) • b k) 4 volume
      ≤ ∑ k, ENNReal.ofReal (‖b k‖ * (√3 * ‖L k‖) * √(S * N)) :=
        Finset.sum_le_sum fun k _ => hpiece k
    _ = ENNReal.ofReal (∑ k, ‖b k‖ * (√3 * ‖L k‖) * √(S * N)) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
    _ = _ := by rw [Finset.sum_mul]

end Words

end IndexTheory.Index.S03SobolevInterp
#lint- only unusedArguments simpNF checkType synTaut
