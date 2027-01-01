/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-!
# Open-ball curvature thresholds

The good-radius condition uses a cap of one and also requires the ball to
lie in the regular locus. Equivalently, singular points carry infinite
curvature for the purpose of testing a ball of strictly positive radius.
All thresholds below the supremum are admissible, and so is the supremum.
-/

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace DifferentialGeometry.RegularityScale

variable {X : Type*}

/-- Curvature control at radius r on the open ball, including the closed
zero-radius convention. The distance function may take the value infinity. -/
def Admissible (d : X → X → ℝ≥0∞) (R : Set X) (K : X → ℝ) (x : X) (r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ ∀ y, d x y < ENNReal.ofReal r → y ∈ R ∧ r ^ 2 * K y ≤ 1

/-- Capped radius on the locus carrying the curvature function. -/
def cappedRadius (d : X → X → ℝ≥0∞) (R : Set X) (K : X → ℝ) (x : X) : ℝ :=
  sSup {r : ℝ | Admissible d R K x r}

theorem admissible_zero (d : X → X → ℝ≥0∞) (R : Set X) (K : X → ℝ) (x : X) :
    Admissible d R K x 0 :=
  ⟨le_rfl, zero_le_one, fun _ hy => by simp only [ENNReal.ofReal_zero, not_lt_zero] at hy⟩

theorem Admissible.mono {d : X → X → ℝ≥0∞} {R : Set X} {K : X → ℝ} {x : X} {r t : ℝ}
    (h : Admissible d R K x t) (hK : ∀ y, 0 ≤ K y) (hr : 0 ≤ r) (hrt : r ≤ t) :
    Admissible d R K x r := by
  refine ⟨hr, hrt.trans h.2.1, ?_⟩
  intro y hy
  obtain ⟨hyR, hyK⟩ := h.2.2 y (hy.trans_le (ENNReal.ofReal_le_ofReal hrt))
  exact ⟨hyR, (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrt 2) (hK y)).trans hyK⟩

private theorem bounded (d : X → X → ℝ≥0∞) (R : Set X) (K : X → ℝ) (x : X) :
    BddAbove {r : ℝ | Admissible d R K x r} := ⟨1, fun _ h => h.2.1⟩

theorem Admissible.le_cappedRadius {d : X → X → ℝ≥0∞} {R : Set X} {K : X → ℝ} {x : X}
    {r : ℝ} (h : Admissible d R K x r) : r ≤ cappedRadius d R K x :=
  le_csSup (bounded d R K x) h

theorem cappedRadius_nonneg (d : X → X → ℝ≥0∞) (R : Set X) (K : X → ℝ) (x : X) :
    0 ≤ cappedRadius d R K x := (admissible_zero d R K x).le_cappedRadius

theorem cappedRadius_le_one (d : X → X → ℝ≥0∞) (R : Set X) (K : X → ℝ) (x : X) :
    cappedRadius d R K x ≤ 1 :=
  csSup_le ⟨0, admissible_zero d R K x⟩ (fun _ h => h.2.1)

theorem admissible_of_lt_cappedRadius {d : X → X → ℝ≥0∞} {R : Set X} {K : X → ℝ}
    (hK : ∀ y, 0 ≤ K y) {x : X} {r : ℝ} (hr : 0 ≤ r) (ht : r < cappedRadius d R K x) :
    Admissible d R K x r := by
  obtain ⟨t, ht', hrt⟩ := exists_lt_of_lt_csSup (show {s : ℝ | Admissible d R K x s}.Nonempty from
    ⟨0, admissible_zero d R K x⟩) ht
  exact ht'.mono hK hr hrt.le

/-- The cap-limited open-ball radius is attained. No compactness of the set
of positive good radii, and no boundary curvature bound, is presumed. -/
theorem admissible_cappedRadius (d : X → X → ℝ≥0∞) (R : Set X) (K : X → ℝ) (hK : ∀ y, 0 ≤ K y)
    (x : X) : Admissible d R K x (cappedRadius d R K x) := by
  let s := cappedRadius d R K x
  have hs : 0 ≤ s := cappedRadius_nonneg d R K x
  refine ⟨hs, cappedRadius_le_one d R K x, ?_⟩
  intro y hy
  have hfin : d x y ≠ ⊤ := hy.trans_le le_top |>.ne
  have hsy : (d x y).toReal < s := by
    rw [← ENNReal.toReal_ofReal hs]
    exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hy
  have hslo : ∀ᶠ t : ℝ in 𝓝[<] s, (d x y).toReal < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hsy)
  have hshi : ∀ᶠ t : ℝ in 𝓝[<] s, t < s := self_mem_nhdsWithin
  have hsmall := hslo.and hshi
  have hh : ∀ᶠ t : ℝ in 𝓝[<] s, y ∈ R ∧ t ^ 2 * K y ≤ 1 := by
    filter_upwards [hsmall] with t ht
    have ht0 := ENNReal.toReal_nonneg.trans ht.1.le
    apply (admissible_of_lt_cappedRadius hK ht0 ht.2).2.2
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
    exact ht.1
  refine ⟨hh.exists.choose_spec.1, ?_⟩
  have hc : Continuous (fun t : ℝ => t ^ 2 * K y) := by fun_prop
  exact le_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hh.mono fun _ ht => ht.2)

theorem admissible_iff_le_cappedRadius {d : X → X → ℝ≥0∞} {R : Set X} {K : X → ℝ}
    (hK : ∀ y, 0 ≤ K y) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    Admissible d R K x r ↔ r ≤ cappedRadius d R K x :=
  ⟨Admissible.le_cappedRadius, fun h => (admissible_cappedRadius d R K hK x).mono hK hr h⟩

/-- A point outside the regular locus has exactly the singular radius zero. -/
theorem cappedRadius_eq_zero_of_notMem {d : X → X → ℝ≥0∞} {R : Set X} {K : X → ℝ}
    (hK : ∀ y, 0 ≤ K y) {x : X} (hd : d x x = 0) (hx : x ∉ R) :
    cappedRadius d R K x = 0 := by
  apply le_antisymm _ (cappedRadius_nonneg _ _ _ _)
  by_contra! h
  exact hx ((admissible_cappedRadius d R K hK x).2.2 x (hd ▸ ENNReal.ofReal_pos.mpr h)).1

/-- The actual radius on a flat regular model equals the cap one. -/
theorem cappedRadius_univ_zero (d : X → X → ℝ≥0∞) (x : X) :
    cappedRadius d univ (fun _ => 0) x = 1 := by
  apply le_antisymm (cappedRadius_le_one _ _ _ _) (Admissible.le_cappedRadius _)
  exact ⟨zero_le_one, le_rfl, fun _ _ => ⟨mem_univ _, by simp⟩⟩

end DifferentialGeometry.RegularityScale
