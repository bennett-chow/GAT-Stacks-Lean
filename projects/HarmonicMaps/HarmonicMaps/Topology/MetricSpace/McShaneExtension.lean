/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# The explicit upper McShane extension

Mathlib's `LipschitzOnWith.extend_real` constructs the same infimum inside its
proof. The explicit function here retains the approximation witnesses needed
for stopping scales. Its standard extension properties are supplemented by a
distance lower bound. No compactness or attainment of the infimum is assumed.

Application: the finite-stage cutoff in Chow--Jiang--Naber, `Chapter8.tex`,
`eq:8.25 08232025`. Adding a positive buffer supplies strict cone witnesses
even at equality with the buffered cutoff; the subsequent plane construction
requires separate geometric hypotheses.
-/
open Set Metric
open scoped NNReal
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

/-- A pointwise infimum of uniformly Lipschitz functions has the same constant
when each set of values is bounded below. The index set need not be finite. -/
theorem LipschitzWith.ciInf {ι : Type*} [Nonempty ι] {K : ℝ≥0}
    {f : ι → X → ℝ} (hf : ∀ i, LipschitzWith K (f i))
    (hbelow : ∀ x, BddBelow (range fun i => f i x)) :
    LipschitzWith K (fun x => ⨅ i, f i x) := by
  apply LipschitzWith.of_le_add_mul K
  intro x y
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro i
  have h₁ := ciInf_le (hbelow x) i
  have h₂ := (hf i).le_add_mul x y
  linarith

/-- The upper McShane extension, expressed as an infimum of distance cones.
Its extension properties require Lipschitz data on the original set. -/
def Metric.mcShaneExtension (K : ℝ≥0) (f : X → ℝ) (s : Set X) (x : X) : ℝ :=
  ⨅ y : s, f y + (K : ℝ) * dist x y

private theorem mcShane_costs_bddBelow {K : ℝ≥0} {f : X → ℝ} {s : Set X}
    (hf : LipschitzOnWith K f s) (hs : s.Nonempty) (x : X) :
    BddBelow (range fun y : s => f y + (K : ℝ) * dist x y) := by
  obtain ⟨z, hz⟩ := hs
  refine ⟨f z - (K : ℝ) * dist x z, ?_⟩
  rintro a ⟨y, rfl⟩
  have h := hf.le_add_mul hz y.property
  have hd := mul_le_mul_of_nonneg_left (dist_triangle z x y) K.coe_nonneg
  rw [dist_comm z x] at hd
  linarith

/-- The explicit extension is bounded by every distance cone from the source. -/
theorem LipschitzOnWith.mcShaneExtension_le {K : ℝ≥0} {f : X → ℝ} {s : Set X}
    (hf : LipschitzOnWith K f s) {y : X} (hy : y ∈ s) (x : X) :
    Metric.mcShaneExtension K f s x ≤ f y + (K : ℝ) * dist x y :=
  ciInf_le (mcShane_costs_bddBelow hf ⟨y, hy⟩ x) ⟨y, hy⟩

/-- The distance-cone formula agrees with the given Lipschitz function on its set. -/
theorem LipschitzOnWith.mcShaneExtension_eq {K : ℝ≥0} {f : X → ℝ} {s : Set X}
    (hf : LipschitzOnWith K f s) {x : X} (hx : x ∈ s) :
    Metric.mcShaneExtension K f s x = f x := by
  let : Nonempty s := ⟨⟨x, hx⟩⟩
  apply le_antisymm
  · simpa only [dist_self, mul_zero, add_zero] using hf.mcShaneExtension_le hx x
  · exact le_ciInf fun y => hf.le_add_mul hx y.property

/-- The explicit McShane extension preserves the Lipschitz constant. -/
theorem LipschitzOnWith.lipschitzWith_mcShaneExtension
    {K : ℝ≥0} {f : X → ℝ} {s : Set X} (hf : LipschitzOnWith K f s) :
    LipschitzWith K (Metric.mcShaneExtension K f s) := by
  rcases eq_empty_or_nonempty s with rfl | hs
  · apply LipschitzWith.of_le_add_mul K
    intro x y
    unfold Metric.mcShaneExtension
    rw [iInf_of_isEmpty, iInf_of_isEmpty]
    exact le_add_of_nonneg_right (mul_nonneg K.coe_nonneg dist_nonneg)
  let : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  apply LipschitzWith.ciInf
  · intro z
    apply LipschitzWith.of_le_add_mul K
    intro x y
    have hd := mul_le_mul_of_nonneg_left (dist_triangle x y z) K.coe_nonneg
    linarith
  · exact mcShane_costs_bddBelow hf hs

/-- Strict sublevels have actual source witnesses, even without infimum attainment. -/
theorem LipschitzOnWith.mcShaneExtension_lt_iff
    {K : ℝ≥0} {f : X → ℝ} {s : Set X} (hf : LipschitzOnWith K f s)
    (hs : s.Nonempty) {x : X} {a : ℝ} :
    Metric.mcShaneExtension K f s x < a ↔
      ∃ y ∈ s, f y + (K : ℝ) * dist x y < a := by
  let : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  change (⨅ y : s, f y + (K : ℝ) * dist x y) < a ↔ _
  rw [ciInf_lt_iff (mcShane_costs_bddBelow hf hs x)]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, y.property, hy⟩,
    fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

/-- A lower bound on the data gains the distance from its source set. -/
theorem Metric.add_mul_infDist_le_mcShaneExtension
    {K : ℝ≥0} {f : X → ℝ} {s : Set X} (hs : s.Nonempty)
    {a : ℝ} (ha : ∀ y ∈ s, a ≤ f y) (x : X) :
    a + (K : ℝ) * infDist x s ≤ mcShaneExtension K f s x := by
  let : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  apply le_ciInf
  intro y
  exact add_le_add (ha y y.property)
    (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem y.property) K.coe_nonneg)

/-- Any other extension with the same Lipschitz constant lies below this one. -/
theorem LipschitzWith.le_mcShaneExtension
    {K : ℝ≥0} {f g : X → ℝ} {s : Set X} (hg : LipschitzWith K g)
    (hs : s.Nonempty) (hgf : ∀ y ∈ s, g y ≤ f y) (x : X) :
    g x ≤ Metric.mcShaneExtension K f s x := by
  let : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  apply le_ciInf
  intro y
  exact (hg.le_add_mul x y).trans (add_le_add (hgf y y.property) le_rfl)
