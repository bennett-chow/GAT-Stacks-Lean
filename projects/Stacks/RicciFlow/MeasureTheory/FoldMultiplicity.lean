/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Folding a square: area of the image versus the multiplicity integral

Source: Differential Geometry Stacks, *geometric-measure-theory/fold* (sections `#count`,
`#number` and `#arrival`), the simplest instance of the area formula.

Take a sheet of paper `D = [-1, 1] × [0, 1]` in the plane and fold it along the hinge
`{0} × [0, 1]`. The right piece `R = [0, 1] × [0, 1]` stays put. The left piece
`L = [-1, 0) × [0, 1]` is rotated about the hinge through an angle `α` and then projected back to
the plane; in coordinates this is the map
`F (u, v) = (c u, v)` for `u < 0`, and `F (u, v) = (u, v)` for `u ≥ 0`, with `c = cos α`.
The fold angle `α = 0` gives `c = 1` (the flat paper), and `α = 180°` gives `c = -1` (the
paper folded flat onto itself).

The **multiplicity** `N(y)` of a point `y` is the number of points of the paper that land on `y`,
`N(y) = #{p ∈ D : F p = y}`. We count in `ℕ∞`, so an infinite fibre has `N = ⊤` rather than a
junk value. The Jacobian determinant of `F` is `c` for `u < 0` and `1` for `u > 0`. On the
hinge `u = 0` the map is not differentiable when `c ≠ 1` (the two horizontal difference
quotients tend to `c` and `1`), but the hinge has area zero, so the area formula predicts
`∫ N = ∫_D |det DF| = |c| + 1`. This file checks that prediction
directly, with no area formula, and shows how it differs from the area of the image.

* (a) `fold_image_leftPiece`, `fold_image_rightPiece`: `F(L) = (c · [-1, 0)) × [0, 1]` and
  `F(R) = R`; hence `volume_fold_image_leftPiece`: `|F(L)| = |c|`, and
  `volume_fold_image_rightPiece`: `|F(R)| = 1`.
* (b) `fibreCount_eq_indicator`: for `c ≠ 0`, `F` is injective on each piece, so
  `N = 1_{F(L)} + 1_{F(R)}`; integrating, `lintegral_fibreCount`: `∫⁻ N = 1 + |c|`.
* (c) `volume_image_add_volume_overlap`: `|F(D)| + |F(L) ∩ F(R)| = 1 + |c|` for every `c`.
  The multiplicity integral counts the overlap of the two sheets twice; the area of the image
  counts it once. For `c ≥ 0` the sheets meet only along the hinge, the overlap is null and
  `|F(D)| = 1 + c` (`volume_image_of_nonneg`). For `-1 ≤ c < 0` the folded sheet lies on top
  of the fixed one: `F(D) = R`, `|F(D)| = 1`, and the overlap has area `|c|`
  (`volume_image_of_neg`). At `c = -1` the image has area `1` while `∫ N = 2`. The signed
  integral `∫_D det DF = c + 1` vanishes there, which is why the area formula uses `|det DF|`.
* (d) `half_mem_fold_image_leftPiece_iff`: the point `(1/2, 1/2)` acquires a second preimage
  exactly when `c ≤ -1/2`, that is `α ≥ 120°`; `fibreCount_half` gives `N(1/2, 1/2) = 2` then
  and `N(1/2, 1/2) = 1` otherwise (for `c ≠ 0`).
* (e) `lintegral_fibreCount_zero`: at `c = 0` (`α = 90°`) the whole left piece collapses onto
  the hinge, where `N = ⊤`. The hinge is a null set, so `∫⁻ N = 1 = 1 + |0|` still holds.

The integrals are lower Lebesgue integrals for Lebesgue measure `volume` on `ℝ × ℝ`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RicciFlow.MeasureTheory.FoldMultiplicity

/-- The paper `D = [-1, 1] × [0, 1]`. -/
def paper : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

/-- The left piece `[-1, 0) × [0, 1]` of the paper, the part that is folded. -/
def leftPiece : Set (ℝ × ℝ) := Ico (-1) 0 ×ˢ Icc 0 1

/-- The right piece `[0, 1] × [0, 1]` of the paper, the part that stays fixed. -/
def rightPiece : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The fold with parameter `c`: `F (u, v) = (c u, v)` for `u < 0` and `F (u, v) = (u, v)` for
`u ≥ 0`. -/
noncomputable def fold (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := if p.1 < 0 then (c * p.1, p.2) else p

/-- The multiplicity `N(y) = #{p ∈ D : F p = y}`, valued in `ℕ∞`. -/
noncomputable def fibreCount (c : ℝ) (y : ℝ × ℝ) : ℕ∞ := {p ∈ paper | fold c p = y}.encard

/-! ### Elementary facts about the pieces -/

/-- The paper is the union of the left and the right piece. -/
theorem paper_eq_union : paper = leftPiece ∪ rightPiece := by
  ext ⟨u, v⟩
  simp only [paper, leftPiece, rightPiece, mem_union, mem_prod, mem_Icc, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hv⟩
    rcases lt_or_ge u 0 with h | h
    · exact Or.inl ⟨⟨h1, h⟩, hv⟩
    · exact Or.inr ⟨⟨h, h2⟩, hv⟩
  · rintro (⟨⟨h1, h2⟩, hv⟩ | ⟨⟨h1, h2⟩, hv⟩)
    · exact ⟨⟨h1, by linarith⟩, hv⟩
    · exact ⟨⟨by linarith, h2⟩, hv⟩

/-- The left and the right piece are disjoint: they are separated by the sign of `u`. -/
theorem disjoint_leftPiece_rightPiece : Disjoint leftPiece rightPiece := by
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ hl hr
  simp only [leftPiece, rightPiece, mem_prod, mem_Icc, mem_Ico] at hl hr
  linarith [hl.1.2, hr.1.1]

/-- For `c ≠ 0` the fold is injective on the left piece: `c u = c u'` forces `u = u'`. -/
theorem injOn_fold_leftPiece {c : ℝ} (hc : c ≠ 0) : InjOn (fold c) leftPiece := by
  rintro ⟨u, v⟩ hp ⟨u', v'⟩ hq h
  simp only [leftPiece, mem_prod, mem_Icc, mem_Ico] at hp hq
  simp only [fold, hp.1.2, hq.1.2, ite_true, Prod.mk.injEq] at h
  rw [mul_right_inj' hc] at h
  rw [h.1, h.2]

/-- The fold is the identity on the right piece. -/
theorem fold_eqOn_rightPiece (c : ℝ) : EqOn (fold c) id rightPiece := by
  rintro ⟨u, v⟩ hp
  simp only [rightPiece, mem_prod, mem_Icc] at hp
  simp [fold, not_lt.2 hp.1.1]

/-- A point `y` has at most one preimage in a set `s` on which `f` is injective, and it has one
exactly when `y ∈ f '' s`. -/
private lemma encard_inter_preimage {α β : Type*} {f : α → β} {s : Set α} (hf : InjOn f s)
    (y : β) : (s ∩ f ⁻¹' {y}).encard = (f '' s).indicator 1 y := by
  by_cases hy : y ∈ f '' s
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [indicator_of_mem (mem_image_of_mem f hx), Pi.one_apply, encard_eq_one]
    refine ⟨x, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨fun h => hf h.1 hx h.2, ?_⟩
    rintro rfl
    exact ⟨hx, rfl⟩
  · rw [indicator_of_notMem hy, encard_eq_zero]
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and]
    rintro hz rfl
    exact hy (mem_image_of_mem f hz)

/-- The cast `ℕ∞ → ℝ≥0∞` commutes with the indicator of a set. -/
private lemma toENNReal_indicator_one (s : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    ((s.indicator (1 : ℝ × ℝ → ℕ∞) y : ℕ∞) : ℝ≥0∞) = s.indicator 1 y := by
  by_cases hy : y ∈ s <;> simp [hy]

/-! ### (a) The two images and their areas -/

/-- The image of the left piece is the strip `(c · [-1, 0)) × [0, 1]`: the fold scales the
first coordinate by `c` and keeps the second. -/
theorem fold_image_leftPiece (c : ℝ) :
    fold c '' leftPiece = ((c * ·) '' Ico (-1 : ℝ) 0) ×ˢ Icc 0 1 := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨u, v⟩, hp, h⟩
    simp only [leftPiece, mem_prod, mem_Icc, mem_Ico] at hp
    simp only [fold, hp.1.2, ite_true, Prod.mk.injEq] at h
    exact ⟨⟨u, hp.1, h.1⟩, h.2 ▸ hp.2⟩
  · rintro ⟨⟨u, hu, hx⟩, hy⟩
    refine ⟨(u, y), ⟨hu, hy⟩, ?_⟩
    simp only [fold, (mem_Ico.1 hu).2, ite_true]
    exact Prod.ext hx rfl

/-- The fold fixes the right piece pointwise, so its image is the right piece itself. -/
theorem fold_image_rightPiece (c : ℝ) : fold c '' rightPiece = rightPiece := by
  rw [(fold_eqOn_rightPiece c).image_eq, image_id]

open scoped Pointwise in
/-- The area of the folded left piece is `|c|`: scaling `[-1, 0)` by `c` multiplies its
length `1` by `|c|`. For `c = 0` the image is a segment of area `0 = |0|`. -/
theorem volume_fold_image_leftPiece (c : ℝ) :
    volume (fold c '' leftPiece) = ENNReal.ofReal |c| := by
  rw [fold_image_leftPiece, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  have h : (c * ·) '' Ico (-1 : ℝ) 0 = c • Ico (-1 : ℝ) 0 := by
    simp only [← smul_eq_mul]
    exact image_smul
  rw [h, Measure.addHaar_smul, Module.finrank_self, pow_one, Real.volume_Ico]
  norm_num

/-- The area of the image of the right piece is `1`. -/
theorem volume_fold_image_rightPiece (c : ℝ) : volume (fold c '' rightPiece) = 1 := by
  rw [fold_image_rightPiece, rightPiece, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  norm_num

/-! ### (b) The multiplicity function -/

/-- For `c ≠ 0` the multiplicity is the sum of the indicators of the two image sheets. The
hypothesis `c ≠ 0` makes `F` injective on the left piece, so each sheet contributes at most one
preimage; the pieces are disjoint, so the counts add. -/
theorem fibreCount_eq_indicator {c : ℝ} (hc : c ≠ 0) :
    fibreCount c = (fold c '' leftPiece).indicator 1 + (fold c '' rightPiece).indicator 1 := by
  funext y
  have hset : {p ∈ paper | fold c p = y} =
      (leftPiece ∩ fold c ⁻¹' {y}) ∪ (rightPiece ∩ fold c ⁻¹' {y}) := by
    rw [← union_inter_distrib_right, ← paper_eq_union]
    rfl
  have hdisj : Disjoint (leftPiece ∩ fold c ⁻¹' {y}) (rightPiece ∩ fold c ⁻¹' {y}) :=
    disjoint_leftPiece_rightPiece.mono inter_subset_left inter_subset_left
  have hR : InjOn (fold c) rightPiece := (fold_eqOn_rightPiece c).injOn_iff.2 (injOn_id _)
  rw [fibreCount, hset, encard_union_eq hdisj, encard_inter_preimage (injOn_fold_leftPiece hc),
    encard_inter_preimage hR, Pi.add_apply]

/-- Measurability of the image of the left piece, for `c ≠ 0`. -/
private lemma measurableSet_fold_image_leftPiece {c : ℝ} (hc : c ≠ 0) :
    MeasurableSet (fold c '' leftPiece) := by
  rw [fold_image_leftPiece]
  exact ((measurableEmbedding_mulLeft₀ hc).measurableSet_image.2 measurableSet_Ico).prod
    measurableSet_Icc

private lemma measurableSet_rightPiece : MeasurableSet rightPiece :=
  measurableSet_Icc.prod measurableSet_Icc

/-- **The multiplicity integral.** For `c ≠ 0`, `∫⁻ N = 1 + |c|`, the integral of the absolute
Jacobian `|det DF|` (equal to `|c|` for `u < 0` and `1` for `u > 0`; the hinge has area zero)
over the paper. The proof computes the two image measures and counts directly. The hypothesis
`c ≠ 0` enters through `fibreCount_eq_indicator`. -/
theorem lintegral_fibreCount {c : ℝ} (hc : c ≠ 0) :
    ∫⁻ y, (fibreCount c y : ℝ≥0∞) = 1 + ENNReal.ofReal |c| := by
  simp only [fibreCount_eq_indicator hc, Pi.add_apply, ENat.toENNReal_add,
    toENNReal_indicator_one]
  rw [lintegral_add_left ((measurable_one.indicator (measurableSet_fold_image_leftPiece hc))),
    lintegral_indicator_one (measurableSet_fold_image_leftPiece hc),
    lintegral_indicator_one (by rw [fold_image_rightPiece]; exact measurableSet_rightPiece),
    volume_fold_image_leftPiece, volume_fold_image_rightPiece, add_comm]

/-! ### (c) Area of the union versus the multiplicity integral -/

/-- **Union versus multiplicity.** For every `c`, the area of the image plus the area of the
overlap of the two sheets is `1 + |c|`, the multiplicity integral. -/
theorem volume_image_add_volume_overlap (c : ℝ) :
    volume (fold c '' paper) + volume (fold c '' leftPiece ∩ fold c '' rightPiece) =
      1 + ENNReal.ofReal |c| := by
  rw [paper_eq_union, image_union, measure_union_add_inter _
    (by rw [fold_image_rightPiece]; exact measurableSet_rightPiece),
    volume_fold_image_leftPiece, volume_fold_image_rightPiece, add_comm]

/-- For `c ≥ 0` (fold angle at most `90°`) the two sheets meet only along the hinge: the
overlap is null and the image has area `1 + c`. The sign hypothesis puts the folded sheet in
`u ≤ 0`. -/
theorem volume_image_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    volume (fold c '' leftPiece ∩ fold c '' rightPiece) = 0 ∧
      volume (fold c '' paper) = 1 + ENNReal.ofReal c := by
  have h0 : volume (fold c '' leftPiece ∩ fold c '' rightPiece) = 0 := by
    have hsub : fold c '' leftPiece ∩ fold c '' rightPiece ⊆ ({0} : Set ℝ) ×ˢ univ := by
      rw [fold_image_leftPiece, fold_image_rightPiece]
      rintro ⟨x, y⟩ ⟨⟨⟨u, hu, hx⟩, -⟩, hr⟩
      simp only [rightPiece, mem_prod, mem_Icc] at hr
      have : c * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (mem_Ico.1 hu).2.le
      simp only [mem_prod, mem_singleton_iff, mem_univ, and_true]
      linarith [hr.1.1]
    refine measure_mono_null hsub ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  refine ⟨h0, ?_⟩
  have h := volume_image_add_volume_overlap c
  rwa [h0, add_zero, abs_of_nonneg hc] at h

/-- For `-1 ≤ c < 0` (fold angle between `90°` and `180°`) the folded sheet lands inside the
fixed one. Then `F(D) = R` has area `1`, and the overlap is the folded sheet, of area `|c|`.
The hypothesis `c < 0` puts `c u > 0`, and `-1 ≤ c` keeps `c u ≤ 1`. -/
theorem volume_image_of_neg {c : ℝ} (hc : c < 0) (hc1 : -1 ≤ c) :
    fold c '' paper = rightPiece ∧ volume (fold c '' paper) = 1 ∧
      volume (fold c '' leftPiece ∩ fold c '' rightPiece) = ENNReal.ofReal |c| := by
  have hsub : fold c '' leftPiece ⊆ rightPiece := by
    rw [fold_image_leftPiece]
    rintro ⟨x, y⟩ ⟨⟨u, hu, hx⟩, hy⟩
    obtain ⟨hu1, hu2⟩ := mem_Ico.1 hu
    obtain rfl : c * u = x := hx
    simp only [rightPiece, mem_prod, mem_Icc]
    refine ⟨⟨(mul_pos_of_neg_of_neg hc hu2).le, ?_⟩, hy⟩
    nlinarith
  have himage : fold c '' paper = rightPiece := by
    rw [paper_eq_union, image_union, fold_image_rightPiece, union_eq_right.2 hsub]
  refine ⟨himage, ?_, ?_⟩
  · rw [himage, ← fold_image_rightPiece c, volume_fold_image_rightPiece]
  · rw [fold_image_rightPiece, inter_eq_left.2 hsub, volume_fold_image_leftPiece]

/-! ### (d) Arrival of the second sheet at the point `(1/2, 1/2)` -/

/-- **Arrival of the second sheet.** The folded sheet covers `(1/2, 1/2)` exactly when
`c ≤ -1/2`, that is, when the fold angle is at least `120°`: the preimage would be
`u = 1 / (2c)`, which lies in `[-1, 0)` exactly when `c ≤ -1/2`. -/
theorem half_mem_fold_image_leftPiece_iff (c : ℝ) :
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ fold c '' leftPiece ↔ c ≤ -1 / 2 := by
  rw [fold_image_leftPiece]
  simp only [mem_prod, mem_image, mem_Ico, mem_Icc]
  constructor
  · rintro ⟨⟨u, ⟨hu1, hu2⟩, hx⟩, -⟩
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < c + 1 / 2) hu2]
  · intro h
    have hc : c < 0 := by linarith
    refine ⟨⟨1 / (2 * c), ⟨?_, ?_⟩, ?_⟩, by norm_num, by norm_num⟩
    · rw [le_div_iff_of_neg (by linarith)]
      linarith
    · exact div_neg_of_pos_of_neg one_pos (by linarith)
    · have hc0 : c ≠ 0 := hc.ne
      field_simp

/-- For `c ≠ 0`, the multiplicity at `(1/2, 1/2)` is `2` once the second sheet has arrived
(`c ≤ -1/2`) and `1` before. -/
theorem fibreCount_half {c : ℝ} (hc : c ≠ 0) :
    fibreCount c ((1 / 2 : ℝ), (1 / 2 : ℝ)) = if c ≤ -1 / 2 then 2 else 1 := by
  have hR : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ fold c '' rightPiece := by
    rw [fold_image_rightPiece]
    simp only [rightPiece, mem_prod, mem_Icc]
    norm_num
  rw [fibreCount_eq_indicator hc, Pi.add_apply, indicator_of_mem hR, Pi.one_apply]
  split_ifs with h
  · rw [indicator_of_mem ((half_mem_fold_image_leftPiece_iff c).2 h), Pi.one_apply,
      one_add_one_eq_two]
  · rw [indicator_of_notMem (fun h' => h ((half_mem_fold_image_leftPiece_iff c).1 h')),
      zero_add]

/-! ### (e) The degenerate fold `c = 0` -/

/-- **The degenerate fold `c = 0`.** The left piece collapses onto the hinge, where the
multiplicity is infinite. The hinge is a null set, so `∫⁻ N = 1`, again `1 + |c|`. -/
theorem lintegral_fibreCount_zero :
    ∫⁻ y, (fibreCount 0 y : ℝ≥0∞) = 1 := by
  have hae : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0 := by
    rw [ae_iff]
    have : {a : ℝ × ℝ | ¬a.1 ≠ 0} = ({0} : Set ℝ) ×ˢ univ := by
      ext ⟨x, y⟩
      simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hcongr : (fun y => (fibreCount 0 y : ℝ≥0∞)) =ᵐ[volume] rightPiece.indicator 1 := by
    filter_upwards [hae] with y hy
    have hset : {p ∈ paper | fold 0 p = y} = rightPiece ∩ id ⁻¹' {y} := by
      ext ⟨u, v⟩
      simp only [paper, rightPiece, fold, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc,
        mem_preimage, id, mem_singleton_iff]
      by_cases hu : u < 0
      · simp only [hu, ite_true, zero_mul]
        constructor
        · rintro ⟨-, rfl⟩
          exact absurd rfl hy
        · rintro ⟨⟨⟨h, -⟩, -⟩, -⟩
          linarith
      · simp only [hu, ite_false]
        constructor
        · rintro ⟨⟨⟨-, h1⟩, hv⟩, rfl⟩
          exact ⟨⟨⟨not_lt.1 hu, h1⟩, hv⟩, rfl⟩
        · rintro ⟨⟨⟨h0, h1⟩, hv⟩, rfl⟩
          exact ⟨⟨⟨by linarith, h1⟩, hv⟩, rfl⟩
    rw [fibreCount, hset, encard_inter_preimage (injOn_id _), image_id, toENNReal_indicator_one]
  rw [lintegral_congr_ae hcongr, lintegral_indicator_one measurableSet_rightPiece,
    ← fold_image_rightPiece 0, volume_fold_image_rightPiece]

end RicciFlow.MeasureTheory.FoldMultiplicity
