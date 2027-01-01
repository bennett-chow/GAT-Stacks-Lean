/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.StoppingRadius
import HarmonicMaps.Topology.MetricSpace.McShaneExtension

/-!
# Witness-radius envelopes with a geometric fallback

The fallback is one member of a nonempty
family of distance-cone costs. The exact truncation identity preserves the old
cutoff below the cap, without infimum attainment or closed witness balls.
-/
open Set Metric
open scoped NNReal
noncomputable section

namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

private def witnessRadiusCost (τ : ℝ≥0) (R : ℝ) (Good : X → ℝ → Prop) (s : Set X)
    (i : Option {p : X × ℝ // 0 < p.2 ∧ p.2 ≤ R ∧ Good p.1 p.2}) (x : X) : ℝ :=
  match i with
  | none => max R ((τ : ℝ)⁻¹ * infDist x s)
  | some p => max p.val.2 ((τ : ℝ)⁻¹ * dist x p.val.1)

/-- The infimum of genuine witness-cone costs together with a distance-to-set
fallback. The option index keeps the cost family nonempty even with no witnesses. -/
def witnessRadiusEnvelope (τ : ℝ≥0) (R : ℝ) (Good : X → ℝ → Prop)
    (s : Set X) (x : X) : ℝ :=
  ⨅ i, witnessRadiusCost τ R Good s i x

private theorem witnessRadiusCost_nonneg (τ : ℝ≥0) (R : ℝ)
    (Good : X → ℝ → Prop) (s : Set X)
    (i : Option {p : X × ℝ // 0 < p.2 ∧ p.2 ≤ R ∧ Good p.1 p.2}) (x : X) :
    0 ≤ witnessRadiusCost τ R Good s i x := by
  cases i with
  | none =>
    exact (mul_nonneg (inv_nonneg.mpr τ.coe_nonneg) infDist_nonneg).trans
      (le_max_right _ _)
  | some p => exact p.property.1.le.trans (le_max_left _ _)

private theorem witnessRadiusCosts_bddBelow (τ : ℝ≥0) (R : ℝ)
    (Good : X → ℝ → Prop) (s : Set X) (x : X) :
    BddBelow (range fun i => witnessRadiusCost τ R Good s i x) := by
  refine ⟨0, ?_⟩
  rintro y ⟨i, rfl⟩
  exact witnessRadiusCost_nonneg τ R Good s i x

/-- Nonnegativity does not require any certified center or a nonempty fallback set. -/
theorem witnessRadiusEnvelope_nonneg (τ : ℝ≥0) (R : ℝ)
    (Good : X → ℝ → Prop) (s : Set X) (x : X) :
    0 ≤ witnessRadiusEnvelope τ R Good s x := by
  exact le_ciInf fun i => witnessRadiusCost_nonneg τ R Good s i x

/-- The fallback is an upper bound on the entire envelope. -/
theorem witnessRadiusEnvelope_le_fallback (τ : ℝ≥0) (R : ℝ)
    (Good : X → ℝ → Prop) (s : Set X) (x : X) :
    witnessRadiusEnvelope τ R Good s x ≤ max R ((τ : ℝ)⁻¹ * infDist x s) :=
  ciInf_le (witnessRadiusCosts_bddBelow τ R Good s x) none

/-- Each genuine witness gives an upper distance-cone bound on the envelope. -/
theorem witnessRadiusEnvelope_le_of_witness (τ : ℝ≥0) (R : ℝ)
    (Good : X → ℝ → Prop) (s : Set X) (x : X) {z : X} {q : ℝ}
    (hq : 0 < q) (hqR : q ≤ R) (hgood : Good z q) :
    witnessRadiusEnvelope τ R Good s x ≤ max q ((τ : ℝ)⁻¹ * dist x z) :=
  ciInf_le (witnessRadiusCosts_bddBelow τ R Good s x) (some ⟨(z, q), hq, hqR, hgood⟩)

/-- The envelope retains the uniform Lipschitz constant of its distance-cone costs. -/
theorem lipschitzWith_witnessRadiusEnvelope (τ : ℝ≥0) (R : ℝ)
    (Good : X → ℝ → Prop) (s : Set X) :
    LipschitzWith τ⁻¹ (witnessRadiusEnvelope τ R Good s) := by
  apply LipschitzWith.ciInf
  · intro i
    cases i with
    | none =>
      have h : LipschitzWith τ⁻¹ (fun x => (τ : ℝ)⁻¹ * infDist x s) := by
        apply LipschitzWith.of_le_add_mul τ⁻¹
        intro x y
        have hd := mul_le_mul_of_nonneg_left
          (infDist_le_infDist_add_dist (x := x) (y := y) (s := s))
          (inv_nonneg.mpr τ.coe_nonneg)
        simpa only [mul_add, NNReal.coe_inv] using hd
      exact h.const_max R
    | some p =>
      have h : LipschitzWith τ⁻¹ (fun x => (τ : ℝ)⁻¹ * dist x p.val.1) := by
        apply LipschitzWith.of_le_add_mul τ⁻¹
        intro x y
        have hd := mul_le_mul_of_nonneg_left (dist_triangle x y p.val.1)
          (inv_nonneg.mpr τ.coe_nonneg)
        simpa only [mul_add, NNReal.coe_inv, add_comm] using hd
      exact h.const_max p.val.2
  · exact witnessRadiusCosts_bddBelow τ R Good s

/-- Truncating the unified envelope gives exactly the original stopping radius.
The proof uses strict enlargement of cone costs, not attainment of either infimum. -/
theorem min_witnessRadiusEnvelope (τ : ℝ≥0) (hτ : 0 < τ) {R : ℝ} (hR : 0 ≤ R)
    (Good : X → ℝ → Prop) (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R))
    (s : Set X) (x : X) :
    min R (witnessRadiusEnvelope τ R Good s x) =
      truncatedWitnessRadius τ R Good x := by
  have hτreal : 0 < (τ : ℝ) := hτ
  have hcap := truncatedWitnessRadius_mem_Icc τ hR Good x
  apply le_antisymm
  · apply le_csInf (insert_nonempty R _)
    intro r hr
    rcases hr with rfl | ⟨hr0, hrR, z, hz, hgood⟩
    · exact min_le_left _ _
    · have hd : (τ : ℝ)⁻¹ * dist x z ≤ r := by
        apply (inv_mul_le_iff₀ hτreal).mpr
        simpa only [dist_comm] using hz.le
      exact (min_le_right _ _).trans
        ((witnessRadiusEnvelope_le_of_witness τ R Good s x hr0 hrR hgood).trans
          (max_le le_rfl hd))
  · apply le_min hcap.2
    apply le_ciInf
    intro i
    cases i with
    | none => exact hcap.2.trans (le_max_left _ _)
    | some p =>
      change truncatedWitnessRadius τ R Good x ≤
        max p.val.2 ((τ : ℝ)⁻¹ * dist x p.val.1)
      by_contra h
      have hc : max p.val.2 ((τ : ℝ)⁻¹ * dist x p.val.1) <
          truncatedWitnessRadius τ R Good x := lt_of_not_ge h
      obtain ⟨r, hcostr, hrc⟩ := exists_between hc
      have hqr : p.val.2 < r := (le_max_left _ _).trans_lt hcostr
      have hr0 : 0 < r := p.property.1.trans hqr
      have hrR : r ≤ R := hrc.le.trans hcap.2
      have hdr : dist p.val.1 x < (τ : ℝ) * r := by
        rw [dist_comm]
        exact (inv_mul_lt_iff₀ hτreal).mp ((le_max_right _ _).trans_lt hcostr)
      have hgoodr := hmono p.val.1 ⟨p.property.1, p.property.2.1⟩
        ⟨hr0, hrR⟩ hqr.le p.property.2.2
      have hle : truncatedWitnessRadius τ R Good x ≤ r := by
        apply csInf_le
        · refine ⟨0, ?_⟩
          intro t ht
          rcases ht with rfl | ht
          · exact hR
          · exact ht.1.le
        · exact mem_insert_of_mem _ ⟨hr0, hrR, p.val.1, hdr, hgoodr⟩
      exact hrc.not_ge hle

/-- A strict subcap query has an actual good center in the original open ball. -/
theorem exists_witness_of_witnessRadiusEnvelope_lt
    (τ : ℝ≥0) (hτ : 0 < τ) (R : ℝ) (Good : X → ℝ → Prop)
    (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R)) (s : Set X)
    {x : X} {r : ℝ} (her : witnessRadiusEnvelope τ R Good s x < r) (hrR : r ≤ R) :
    ∃ z, dist z x < (τ : ℝ) * r ∧ Good z r := by
  have hR : 0 ≤ R := (witnessRadiusEnvelope_nonneg τ R Good s x).trans (her.le.trans hrR)
  apply exists_witness_of_truncatedWitnessRadius_lt τ R Good hmono _ hrR
  rw [← min_witnessRadiusEnvelope τ hτ hR Good hmono s x]
  exact (min_le_right _ _).trans_lt her

/-- Localization of every genuine center gives a distance bound on the envelope.
The fallback set need not be closed, and no minimizing center is selected. -/
theorem infDist_le_mul_witnessRadiusEnvelope_add
    (τ : ℝ≥0) (hτ : 0 < τ) (R : ℝ) (Good : X → ℝ → Prop) (s : Set X)
    {a : ℝ} (ha : 0 ≤ a)
    (hloc : ∀ z q, 0 < q → q ≤ R → Good z q → infDist z s ≤ a) (x : X) :
    infDist x s ≤ (τ : ℝ) * witnessRadiusEnvelope τ R Good s x + a := by
  have hτreal : 0 < (τ : ℝ) := hτ
  have hlow : (τ : ℝ)⁻¹ * (infDist x s - a) ≤
      witnessRadiusEnvelope τ R Good s x := by
    apply le_ciInf
    intro i
    cases i with
    | none =>
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ ha)
        (inv_nonneg.mpr τ.coe_nonneg)).trans (le_max_right _ _)
    | some p =>
      have htri := infDist_le_infDist_add_dist (x := x) (y := p.val.1) (s := s)
      have hp := hloc p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2
      have hd : infDist x s - a ≤ dist x p.val.1 := by linarith only [htri, hp]
      exact (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr τ.coe_nonneg)).trans
        (le_max_right _ _)
  have h := (inv_mul_le_iff₀ hτreal).mp hlow
  linarith only [h]

/-- A localized witness family guarantees that the fallback set meets every
admissible ball at or above the cap, including both radius endpoints. -/
theorem witnessRadiusEnvelope_inter_ball_nonempty
    (τ : ℝ≥0) (hτ : 0 < τ) (hτ1 : τ < 1) (R : ℝ)
    (Good : X → ℝ → Prop) {s : Set X} (hs : s.Nonempty)
    {a : ℝ} (ha : 0 ≤ a) (hmargin : a < (1 - (τ : ℝ)) * R)
    (hloc : ∀ z q, 0 < q → q ≤ R → Good z q → infDist z s ≤ a)
    {x : X} {r : ℝ} (hRr : R ≤ r) (her : witnessRadiusEnvelope τ R Good s x ≤ r) :
    (s ∩ ball x r).Nonempty := by
  have hτ1real : (τ : ℝ) < 1 := hτ1
  have hdist := infDist_le_mul_witnessRadiusEnvelope_add τ hτ R Good s ha hloc x
  have hscale := mul_le_mul_of_nonneg_left her τ.coe_nonneg
  have hmarginr := hmargin.trans_le
    (mul_le_mul_of_nonneg_left hRr (sub_nonneg.mpr hτ1real.le))
  have hlt : infDist x s < r := by nlinarith only [hdist, hscale, hmarginr]
  obtain ⟨z, hzs, hxz⟩ := (infDist_lt_iff hs).mp hlt
  exact ⟨z, hzs, by simpa only [mem_ball, dist_comm] using hxz⟩

/-- A witness whose radius and distance-cone cost are both below the envelope
cannot exist. No radial monotonicity, nonempty fallback set, or infimum
attainment is required. -/
theorem not_good_of_mem_ball_witnessRadiusEnvelope
    (τ : ℝ≥0) (hτ : 0 < τ) (R : ℝ) (Good : X → ℝ → Prop)
    (s : Set X) (x : X) {z : X} {q : ℝ}
    (hq : 0 < q) (hqR : q ≤ R)
    (hqc : q < witnessRadiusEnvelope τ R Good s x)
    (hz : z ∈ ball x ((τ : ℝ) * witnessRadiusEnvelope τ R Good s x)) :
    ¬ Good z q := by
  intro hgood
  have hτreal : 0 < (τ : ℝ) := hτ
  have hdist : dist x z < (τ : ℝ) * witnessRadiusEnvelope τ R Good s x := by
    simpa only [mem_ball, dist_comm] using hz
  have hcost : (τ : ℝ)⁻¹ * dist x z < witnessRadiusEnvelope τ R Good s x :=
    (inv_mul_lt_iff₀ hτreal).mpr hdist
  have hupper := witnessRadiusEnvelope_le_of_witness τ R Good s x hq hqR hgood
  exact (lt_irrefl _ (hupper.trans_lt (max_lt hqc hcost)))

/-- A nonstrict query below the cap has a genuine witness after a controlled
radius enlargement. At a strict query the radius is unchanged. -/
theorem exists_witness_of_witnessRadiusEnvelope_le
    (τ : ℝ≥0) (hτ : 0 < τ) (R : ℝ) (Good : X → ℝ → Prop)
    (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R)) (s : Set X)
    {x : X} {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (her : witnessRadiusEnvelope τ R Good s x ≤ r) :
    let c := witnessRadiusEnvelope τ R Good s x
    let q := if c < r then r else min (3 * r / 2) ((r + R) / 2)
    r ≤ q ∧ q < R ∧ q ≤ 3 * r / 2 ∧
      ∃ z, dist z x < (τ : ℝ) * q ∧ Good z q := by
  let c := witnessRadiusEnvelope τ R Good s x
  let q := if c < r then r else min (3 * r / 2) ((r + R) / 2)
  change r ≤ q ∧ q < R ∧ q ≤ 3 * r / 2 ∧
    ∃ z, dist z x < (τ : ℝ) * q ∧ Good z q
  have hrq : r ≤ q := by
    dsimp only [q]
    split_ifs
    · exact le_rfl
    · exact le_min (by linarith only [hr]) (by linarith only [hrR])
  have hqR : q < R := by
    dsimp only [q]
    split_ifs
    · exact hrR
    · exact (min_le_right _ _).trans_lt (by linarith only [hrR])
  have hqbound : q ≤ 3 * r / 2 := by
    dsimp only [q]
    split_ifs
    · linarith only [hr]
    · exact min_le_left _ _
  have hcq : c < q := by
    dsimp only [q]
    split_ifs with hc
    · exact hc
    · have hceq : c = r := le_antisymm her (le_of_not_gt hc)
      rw [hceq]
      apply lt_min <;> linarith only [hr, hrR]
  exact ⟨hrq, hqR, hqbound,
    exists_witness_of_witnessRadiusEnvelope_lt τ hτ R Good hmono s hcq hqR.le⟩


end Metric
