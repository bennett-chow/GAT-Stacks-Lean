/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Analysis
import Mathlib.Topology.NhdsSet

/-! # The compactness argument for the high-scalar weight in §3

The functions D, H and G represent the three normalized quantities in
equation (high-power). Compact limiting data with D ≤ 0 and a strict H
margin on D = 0 suffice. The potential threshold may depend on the chosen
power p, as in the last paragraph of the proof of the power lemma.
-/

open Set Filter Topology
namespace RicciFlow.VolumeDichotomy

/-- Normalized reaction from the manuscript's equation (high-power). -/
def highPowerReaction (p D H G : ℝ) : ℝ := D - p*H + p*(p+1)*G

/-- A nonnegative three-dimensional limiting curvature operator with normalized
scalar one has zero defect exactly when a single eigenvalue is positive. -/
theorem zero_defect_normalized_eigenvalues {u z w : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hscale : 2 * (u + z + w) = 1) :
    2*((u+z)^2 + (u+w)^2 + (z+w)^2) - (2*(u+z+w))^2 = 0 ↔
      (u=1/2 ∧ z=0 ∧ w=0) ∨ (z=1/2 ∧ u=0 ∧ w=0) ∨ (w=1/2 ∧ u=0 ∧ z=0) := by
  rw [curvature_defect_identity]
  constructor
  · intro hd
    have h₁ : u*z = 0 := by nlinarith [mul_nonneg hu hz, mul_nonneg hu hw, mul_nonneg hz hw]
    have h₂ : u*w = 0 := by nlinarith [mul_nonneg hu hz, mul_nonneg hu hw, mul_nonneg hz hw]
    have h₃ : z*w = 0 := by nlinarith [mul_nonneg hu hz, mul_nonneg hu hw, mul_nonneg hz hw]
    by_cases h : u=0
    · rcases mul_eq_zero.mp h₃ with k|k
      · exact Or.inr (Or.inr ⟨by linarith, h, k⟩)
      · exact Or.inr (Or.inl ⟨by linarith, h, k⟩)
    · have hz' := (mul_eq_zero.mp h₁).resolve_left h
      have hw' := (mul_eq_zero.mp h₂).resolve_left h
      exact Or.inl ⟨by linarith, hz', hw'⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num

/-- One range of powers and one absolute bound work on a compact family
of limit data. For each fixed positive power the strict reaction estimate
extends to a neighborhood of the whole family. -/
theorem highPowerReaction_near_compact_limits {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (D H G : X → ℝ)
    (hD : Continuous D) (hH : Continuous H) (hG : Continuous G)
    (hnonpos : ∀ x ∈ K, D x ≤ 0)
    (hrank : ∀ x ∈ K, D x = 0 → 3 / 8 ≤ H x ∧ G x = 0) :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∀ᶠ x in 𝓝ˢ K, highPowerReaction p (D x) (H x) (G x) ≤ -p/8 ∧
        |highPowerReaction p (D x) (H x) (G x)| ≤ C := by
  let q := fun x => |D x| + |H x| + 2*|G x| + 1
  have hq : Continuous q := by dsimp [q]; fun_prop
  obtain ⟨B', hB'⟩ := hK.bddAbove_image hq.continuousOn
  let B := max 1 B'
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (x : X) (hx : x ∈ K) : q x ≤ B :=
    (hB' (mem_image_of_mem q hx)).trans (le_max_right _ _)
  let bad := K ∩ {x | H x - 2*|G x| ≤ 1/4}
  have hbad : IsCompact bad := hK.inter_right (isClosed_le (hH.sub
    (continuous_const.mul hG.abs)) continuous_const)
  obtain ⟨δ, hδ, hgap⟩ := hbad.exists_forall_le' hD.neg.continuousOn
    (a := (0 : ℝ)) (by
      intro x hx
      have hn := hnonpos x hx.1
      have hb := hx.2
      change H x - 2*|G x| ≤ 1/4 at hb
      by_contra! h
      change -D x ≤ 0 at h
      have hDx : D x = 0 := by linarith
      obtain ⟨hm, hg⟩ := hrank x hx.1 hDx
      rw [hg, abs_zero] at hb
      linarith)
  let p₀ := min 1 (δ / (2*B))
  refine ⟨p₀, B+1, lt_min zero_lt_one (div_pos hδ (by positivity)), by linarith, ?_⟩
  intro p hp hpp
  have hp1 : p ≤ 1 := hpp.trans (min_le_left _ _)
  have hpB : p*(2*B) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 2*B)).mp (hpp.trans (min_le_right _ _))
  let R := fun x => highPowerReaction p (D x) (H x) (G x)
  have hR : Continuous R := by dsimp [R, highPowerReaction]; fun_prop
  have hin (x : X) (hx : x ∈ K) : R x < -p/8 ∧ |R x| < B+1 := by
    have hqB := hbound x hx
    dsimp only [q] at hqB
    have hn := hnonpos x hx
    have hop : |(p+1)*G x| ≤ 2*|G x| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < p+1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hs : |-H x+(p+1)*G x| ≤ |H x| + 2*|G x| := by
      calc
        _ ≤ |-H x| + |(p+1)*G x| := abs_add_le _ _
        _ ≤ _ := by rwa [abs_neg, add_le_add_iff_left]
    have hrepr : R x = D x + p*(-H x+(p+1)*G x) := by dsimp [R, highPowerReaction]; ring
    rw [hrepr]
    have hpabs : p*|-H x+(p+1)*G x| ≤ |-H x+(p+1)*G x| := by
      simpa using mul_le_mul_of_nonneg_right hp1 (abs_nonneg (-H x+(p+1)*G x))
    constructor
    · by_cases hb : H x - 2*|G x| ≤ 1/4
      · have hd : δ ≤ -(D x) := hgap x ⟨hx,hb⟩
        have hcoef : -H x+(p+1)*G x ≤ B-1 := by
          linarith [le_abs_self (-H x+(p+1)*G x), abs_nonneg (D x)]
        nlinarith [mul_le_mul_of_nonneg_left hcoef hp.le]
      · have hcoef : -H x+(p+1)*G x < -(1/4) := by
          linarith [le_abs_self ((p+1)*G x)]
        nlinarith [mul_lt_mul_of_pos_left hcoef hp]
    · have ha := abs_add_le (D x) (p*(-H x+(p+1)*G x))
      rw [abs_mul, abs_of_pos hp] at ha
      linarith
  have hopen : IsOpen {x | R x < -p/8 ∧ |R x| < B+1} :=
    (isOpen_lt hR continuous_const).inter (isOpen_lt hR.abs continuous_const)
  filter_upwards [hopen.mem_nhdsSet.mpr (fun x hx => hin x hx)] with x hx
  exact ⟨hx.1.le, hx.2.le⟩

end RicciFlow.VolumeDichotomy
