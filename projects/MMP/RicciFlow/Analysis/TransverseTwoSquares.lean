/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Good lags and the squared transverse error with the final scalar norm retained -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow

/-- Near preservation of the rotated input bounds the action by the lost target mass. -/
theorem transverse_action_bound :
    ∀ {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      {w z : U} {M a : ℝ}, ‖w‖ ^ 2 ≤ 1 → ⟪w, z⟫_ℝ = M →
    ‖z‖ ^ 2 + 2 * a ≤ M → 2 * a ≤ 1 - M ∧ M - ‖z‖ ^ 2 ≤ 1 - M := by
  intro U _ _ w z M a hw hp ha
  have h := sq_nonneg ‖w - z‖
  rw [norm_sub_sq_real, hp] at h
  constructor <;> linarith only [h, hw, ha]

private lemma trial_square {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ D : X) (x : ℝ) :
    ‖φ + (2 * x) • D‖ ^ 2 = ‖φ‖ ^ 2 + 4 * x * ⟪φ, D⟫_ℝ + 4 * x ^ 2 * ‖D‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- Estimate the transverse error using the nonnegative square at the second lag. -/
theorem transverse_two_squares :
    ∀ {X Y V : Type*}
      [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {x y l η θ : ℝ} {φ D : X} {u B : Y} {v w : V},
    0 < l → 0 ≤ θ → 0 ≤ x → 0 ≤ y → l / 8 ≤ x - y → x + y ≤ 21 * l / 16 →
    ⟪v, w⟫_ℝ = -⟪φ, D⟫_ℝ → ⟪v, w⟫_ℝ = -⟪u, B⟫_ℝ →
    2 * (x - y) * ‖v‖ ^ 2 + ‖u‖ ^ 2 ≤ ‖φ‖ ^ 2 →
    ‖w‖ ^ 2 - 2 * x * ‖D‖ ^ 2 ≤ 16 * θ → 2 * y * ‖B‖ ^ 2 - ‖w‖ ^ 2 ≤ 16 * θ →
    ‖φ + (2 * x) • D‖ ^ 2 ≤ l * η →
    ‖v - w‖ ^ 2 ≤ 4 * η + 168 * θ := by
  intro X Y V _ _ _ _ _ _ x y l η θ φ D u B v w hl ht hx hy hgap hsum hp hq he hs hb hφ
  have hsq :
      2 * (x - y) * ‖v - w‖ ^ 2 + ‖u + (2 * y) • B‖ ^ 2 ≤
        ‖φ + (2 * x) • D‖ ^ 2 + 2 * x * (‖w‖ ^ 2 - 2 * x * ‖D‖ ^ 2) +
          2 * y * (2 * y * ‖B‖ ^ 2 - ‖w‖ ^ 2) := by
    rw [norm_sub_sq_real, trial_square, trial_square, neg_eq_iff_eq_neg.mp hp.symm,
      neg_eq_iff_eq_neg.mp hq.symm]
    linarith only [he]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hsq, sq_nonneg ‖u + (2 * y) • B‖, hφ,
    mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖v - w‖),
    mul_le_mul_of_nonneg_left hs hx, mul_le_mul_of_nonneg_left hb hy,
    mul_le_mul_of_nonneg_right hsum ht]

private lemma rms {S : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hi : IntegrableOn (fun q => S q ^ 2) (Icc (l / 2) (3 * l / 4)))
    (hp : ∀ᵐ q ∂volume.restrict (Icc (l / 2) (3 * l / 4)), 0 ≤ S q) :
    let I := Icc (l / 2) (3 * l / 4)
    IntegrableOn S I ∧
    2 * (∫ q in I, S q) ≤ Real.sqrt (l * ∫ q in I, S q ^ 2) := by
  intro I
  let μ : Measure ℝ := volume.restrict I
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hs : AEStronglyMeasurable S μ := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable).congr
    exact hp.mono fun q hq => Real.sqrt_sq hq
  have h : Integrable S μ :=
    ((memLp_two_iff_integrable_sq hs).mpr hi).integrable (by norm_num)
  refine ⟨h, ?_⟩
  have hm : μ.real univ = l / 4 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
      Real.volume_real_Icc_of_le (by linarith : l / 2 ≤ 3 * l / 4)]
    ring
  have hquad (r : ℝ) :
      0 ≤ l / 4 * (r * r) + (2 * ∫ q, S q ∂μ) * r + ∫ q, S q ^ 2 ∂μ := by
    have hx : 0 ≤ ∫ q, (r * r + S q * (2 * r) + S q ^ 2) ∂μ :=
      integral_nonneg fun q => by
        change (0 : ℝ) ≤ r * r + S q * (2 * r) + S q ^ 2
        linarith only [sq_nonneg (r + S q)]
    have hsum : Integrable (fun q => r * r + S q * (2 * r)) μ :=
      (integrable_const _).add (h.mul_const _)
    rw [integral_add hsum hi, integral_add (integrable_const (r * r)) (h.mul_const _),
      integral_const, hm, smul_eq_mul, integral_mul_const] at hx
    linarith only [hx]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  apply Real.le_sqrt_of_sq_le
  linarith only [hd]

private lemma select_lag {I good : Set ℝ} {e : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ I)
    (hi : IntegrableOn e I) (hp : ∀ᵐ q ∂volume.restrict I, 0 ≤ e q ∧ q ∈ good)
    (hb : (∫ q in I, e q) ≤ (b - a) * c) :
    ∃ q ∈ Icc a b, q ∈ good ∧ e q ≤ c := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hm : μ.real univ = b - a := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
      Real.volume_real_Icc_of_le hab.le]
  have : NeZero μ := ⟨fun h => by rw [h] at hm; simp at hm; linarith⟩
  have he : Integrable e μ := hi.mono_set hsub
  have ht : (∫ q, e q ∂μ) ≤ (b - a) * c :=
    (setIntegral_mono_set hi (hp.mono fun _ h => h.1) (Eventually.of_forall hsub)).trans hb
  by_contra! hbad
  have hg : ∀ᵐ q ∂μ, 0 ≤ e q ∧ q ∈ good :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hp
  have hpos : ∀ᵐ q ∂μ, 0 < e q - c := by
    filter_upwards [hg, ae_restrict_mem measurableSet_Icc] with q hq hmem
    exact sub_pos.mpr (hbad q hmem hq.2)
  have hn := hpos.mono fun q hq => hq.le
  have hz : (∫ q, e q - c ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn)
    rw [integral_sub he (integrable_const c), integral_const, hm, smul_eq_mul]
    exact sub_nonpos.mpr ht
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn (he.sub (integrable_const c))).mp hz
  obtain ⟨q, hq, hzero⟩ := (hpos.and heq).exists
  exact hq.ne' hzero

/-- Choose separated lags in a prescribed good set before choosing any scalar test. -/
theorem transverse_good_lags :
    ∀ {l M α : ℝ} {G S σ : ℝ → ℝ} {good : Set ℝ},
    let I := Icc (l / 2) (3 * l / 4)
    let A := l * ∫ q in I, S q ^ 2
    let θ := α + Real.sqrt A
    0 < l → 0 ≤ α →
    IntegrableOn G I → IntegrableOn (fun q => S q ^ 2) I →
    (∀ᵐ q ∂volume.restrict I, 0 ≤ G q ∧ 0 ≤ S q ∧ q ∈ good ∧
      |σ q - M| ≤ α + 2 * q * (G q + S q)) →
    2 * (∫ q in I, G q) ≤ α →
    ∃ x ∈ Icc (11 * l / 16) (12 * l / 16), ∃ y ∈ Icc (8 * l / 16) (9 * l / 16),
      x ∈ good ∧ y ∈ good ∧ l / 8 ≤ x - y ∧ x + y ≤ 21 * l / 16 ∧
      |σ x - M| ≤ 16 * θ ∧ |σ y - M| ≤ 16 * θ := by
  intro l M α G S σ good I A θ hl ha hG hS hgood hb
  obtain ⟨hi, hdef⟩ := rms hl hS (hgood.mono fun _ h => h.2.1)
  let μ : Measure ℝ := volume.restrict I
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let e := fun q => α + (3 * l / 2) * (G q + S q)
  let J := {q | q ∈ good ∧ |σ q - M| ≤ e q}
  have hj : ∀ᵐ q ∂μ, 0 ≤ e q ∧ q ∈ J := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with q hq hI
    have hu := add_nonneg hq.1 hq.2.1
    refine ⟨add_nonneg ha (mul_nonneg (by positivity) hu), hq.2.2.1, hq.2.2.2.trans ?_⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith [hI.2]) hu) _
  have hsum : Integrable (fun q => G q + S q) μ := hG.add hi
  have he : IntegrableOn e I := (integrable_const (μ := μ) α).add (hsum.const_mul _)
  have hm : μ.real univ = l / 4 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
      Real.volume_real_Icc_of_le (by linarith : l / 2 ≤ 3 * l / 4)]
    ring
  have he' : (∫ q in I, e q) ≤ l * θ := by
    change (∫ q, α + (3 * l / 2) * (G q + S q) ∂μ) ≤ l * (α + Real.sqrt A)
    rw [integral_add (integrable_const _) (hsum.const_mul _), integral_const_mul,
      integral_add hG hi, integral_const, hm, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hb hl.le, mul_le_mul_of_nonneg_left hdef hl.le,
      mul_nonneg hl.le (Real.sqrt_nonneg A)]
  have hsub (a b : ℝ) (h : l / 2 ≤ a) (h' : b ≤ 3 * l / 4) : Icc a b ⊆ I :=
    Icc_subset_Icc h h'
  obtain ⟨x, hx, hxJ, hxe⟩ := select_lag (c := 16 * θ) (by linarith)
    (hsub (11 * l / 16) (12 * l / 16) (by linarith) (by linarith)) he hj (by linarith only [he'])
  obtain ⟨y, hy, hyJ, hye⟩ := select_lag (c := 16 * θ) (by linarith)
    (hsub (8 * l / 16) (9 * l / 16) (by linarith) (by linarith)) he hj (by linarith only [he'])
  exact ⟨x, hx, y, hy, hxJ.1, hyJ.1, by linarith only [hx.1, hy.2],
    by linarith only [hx.2, hy.2], hxJ.2.trans hxe, hyJ.2.trans hye⟩

end DifferentialGeometry.PDE.RicciFlow
end
