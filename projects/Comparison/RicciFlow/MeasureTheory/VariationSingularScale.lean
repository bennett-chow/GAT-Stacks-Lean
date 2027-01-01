/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Singular scales of actual variation and weighted-mass measure families. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X J : Type*} [MeasurableSpace X]

/-- The singular scale is the infimum of nonnegative thresholds above which
all original variation-to-weighted-mass inequalities hold below the cap.
For CN the measures are the actual prefix-wedge Laplacian variations and
original volume weighted by the corresponding wedge norms. -/
def variationSingularScale (B : ℝ → Set X) (V W : J → Measure X) (δ R : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
    ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)}

/-- The scale lies between zero and the cap. The cap itself is a valid
threshold because its quantified radius interval is empty. -/
theorem variationSingularScale_bounds (B : ℝ → Set X) (V W : J → Measure X)
    (δ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ variationSingularScale B V W δ R ∧ variationSingularScale B V W δ R ≤ R := by
  let S := {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
    ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)}
  have hcap : R ∈ S := ⟨hR, fun r hr hrR => (not_lt_of_ge hr hrR).elim⟩
  have hbelow : BddBelow S := ⟨0, fun _ hs => hs.1⟩
  exact ⟨le_csInf ⟨R, hcap⟩ (fun _ hs => hs.1), csInf_le hbelow hcap⟩

/-- Every radius strictly above the actual infimum and below the cap obeys
all the original measure inequalities. No attainment assertion is used. -/
theorem variation_bound_of_singularScale_lt (B : ℝ → Set X) (V W : J → Measure X)
    (δ : ℝ) {R r : ℝ} (hR : 0 ≤ R)
    (hr : variationSingularScale B V W δ R < r) (hrR : r < R) (j : J) :
    ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r) := by
  let S := {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
    ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)}
  have hcap : R ∈ S := ⟨hR, fun t ht htR => (not_lt_of_ge ht htR).elim⟩
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt ⟨R, hcap⟩ hr
  exact hs.2 r hsr.le hrR j

/-- Definition 1.30 and the strict-threshold recollection in Section 3.2
have exactly the same infimum. This does not assert the estimate at the infimum. -/
theorem variationSingularScale_eq_strict_threshold_inf
    (B : ℝ → Set X) (V W : J → Measure X) (δ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    variationSingularScale B V W δ R =
      sInf {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s < r → r < R → ∀ j,
        ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)} := by
  let S := {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
    ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)}
  let T := {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s < r → r < R → ∀ j,
    ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)}
  have hS : R ∈ S := ⟨hR, fun r hr hrR => (not_lt_of_ge hr hrR).elim⟩
  have hT : R ∈ T := ⟨hR, fun r hr hrR => (lt_asymm hr hrR).elim⟩
  have hbelowS : BddBelow S := ⟨0, fun _ hs => hs.1⟩
  have hbelowT : BddBelow T := ⟨0, fun _ hs => hs.1⟩
  change sInf S = sInf T
  apply le_antisymm
  · apply le_csInf ⟨R, hT⟩
    intro s hs
    apply le_of_forall_gt_imp_ge_of_dense
    intro t hst
    apply csInf_le hbelowS
    exact ⟨hs.1.trans hst.le, fun r htr hrR j => hs.2 r (hst.trans_le htr) hrR j⟩
  · apply le_csInf ⟨R, hS⟩
    intro s hs
    exact csInf_le hbelowT ⟨hs.1, fun r hsr hrR j => hs.2 r hsr.le hrR j⟩

/-- Enlarging the tolerance can only lower the singular scale. -/
theorem variationSingularScale_antitone_tolerance (B : ℝ → Set X)
    (V W : J → Measure X) {δ ε R : ℝ} (hR : 0 ≤ R) (hδε : δ ≤ ε) :
    variationSingularScale B V W ε R ≤ variationSingularScale B V W δ R := by
  have hcap : R ∈ {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
      ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)} :=
    ⟨hR, fun r hr hrR => (not_lt_of_ge hr hrR).elim⟩
  apply le_csInf ⟨R, hcap⟩
  intro s hs
  apply csInf_le (show BddBelow {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
      ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal ε * W j (B r)} from
    ⟨0, fun _ ht => ht.1⟩)
  refine ⟨hs.1, fun r hsr hrR j => (hs.2 r hsr hrR j).trans ?_⟩
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hδε) _

/-- Multiplying each variation measure and its corresponding weighted mass
by the same strictly positive finite factor leaves the singular scale unchanged.
Different prefix degrees may have different factors. -/
theorem variationSingularScale_smul (B : ℝ → Set X) (V W : J → Measure X)
    (c : J → ℝ≥0∞) (hc0 : ∀ j, c j ≠ 0) (hcfin : ∀ j, c j ≠ ∞) (δ R : ℝ) :
    variationSingularScale B (fun j => c j • V j) (fun j => c j • W j) δ R =
      variationSingularScale B V W δ R := by
  have heq (r : ℝ) (j : J) :
      ENNReal.ofReal (r ^ 2) * (c j • V j) (B r) ≤
          ENNReal.ofReal δ * (c j • W j) (B r) ↔
        ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r) := by
    change ENNReal.ofReal (r ^ 2) * (c j * V j (B r)) ≤
      ENNReal.ofReal δ * (c j * W j (B r)) ↔ _
    rw [mul_left_comm (ENNReal.ofReal (r ^ 2)) (c j),
      mul_left_comm (ENNReal.ofReal δ) (c j)]
    exact ENNReal.mul_le_mul_iff_right (hc0 j) (hcfin j)
  unfold variationSingularScale
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, heq]
end MeasureTheory
