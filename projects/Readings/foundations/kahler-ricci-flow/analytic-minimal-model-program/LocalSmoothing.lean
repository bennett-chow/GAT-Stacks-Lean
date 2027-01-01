/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanBump
import RicciFlow.Analysis.Elliptic.RichbergChain

/-! # Creating the gap on the core and on the collar

A local smoothing error δ and a bump of height 2δ give a gap of δ
in each desired direction. Requiring 6δ at most the current budget
leaves enough room for the smoothing of the maximum as well.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {I : Type*}
  {D : I → LeviMean Y} {S : Y → (Y → ℝ) → Prop}

/-- A chart with a controlled bump and local smooth approximations
retaining a positive lower bound independent of their accuracy. -/
structure HasLocalSmoothing (D : I → LeviMean Y) (S : Y → (Y → ℝ) → Prop)
    (U core K O : Set Y) : Prop where
  interior : IsOpen O
  open_core : IsOpen core
  core_sub : core ⊆ O
  closed : IsClosed K
  sub : K ⊆ O
  bump : ∃ (a : Y → ℝ) (B : ℝ), 0 ≤ B ∧ ContinuousOn a O ∧ (∀ y ∈ O, S y a) ∧
    (∀ y ∈ O, a y ≤ 1) ∧ (∀ y ∈ core, a y = 1) ∧ (∀ y ∈ O, y ∉ K → a y = -1) ∧
    ∀ i, (D i).carrier ⊆ O →
      a (D i).center - (∫ y, a y ∂(D i).μ) ≤ B * (D i).scale
  local_approx : ∀ u : Y → ℝ, Continuous u → (∀ y ∈ U, HasStrictMeans D y u) →
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ v : Y → ℝ, ContinuousOn v O ∧
      (∀ y ∈ O, S y v) ∧ (∀ y ∈ O, HasMeanBoundAt D c y v) ∧ (∀ y ∈ O, |v y - u y| ≤ δ)

variable [T2Space Y] [OpensMeasurableSpace Y]

/-- Make a candidate for a regularized maximum. A small bump changes
the mean bounds and the signs on the two relevant regions. -/
theorem HasLocalSmoothing.patch {U core K O : Set Y}
    (h : HasLocalSmoothing D S U core K O)
    (add : ∀ y f g, S y f → S y g → ∀ t : ℝ, S y (fun z => f z + t * g z))
    {u : Y → ℝ} (hu : Continuous u) (strict : ∀ y ∈ U, HasStrictMeans D y u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Y → ℝ) (δ : ℝ), IsRichbergPatch (HasStrictMeans D) S u w core K O δ ε := by
  obtain ⟨a, B, hb, ca, sa, ha, high, low, cost⟩ := h.bump
  obtain ⟨c, hc, approx⟩ := h.local_approx u hu strict
  obtain ⟨δ, hd, small, margin⟩ := exists_bump_tolerance he hc hb
  obtain ⟨v, cv, sv, pos, err⟩ := approx δ hd
  refine ⟨fun y => v y + (2 * δ) * a y, δ, h.open_core, h.core_sub, h.closed, h.sub,
    h.interior, hd, by linarith, cv.add (continuousOn_const.mul ca), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => (pos y hy).add_bump (h.interior.mem_nhds hy) ca cost (by positivity) margin
  · exact fun y hy => add _ _ _ (sv y hy) (sa y hy) _
  · intro y hy
    have up := mul_le_mul_of_nonneg_left (ha y hy) (by positivity : 0 ≤ 2 * δ)
    linarith [(abs_le.mp (err y hy)).2]
  · intro y hy
    rw [high y hy]
    linarith [(abs_le.mp (err y (h.core_sub hy))).1]
  · intro y hy outside
    rw [low y hy outside]
    linarith [(abs_le.mp (err y hy)).2]

end Real
