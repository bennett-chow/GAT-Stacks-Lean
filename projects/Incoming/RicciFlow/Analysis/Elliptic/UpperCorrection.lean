/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularUpperLimit

/-! # The local potential does not affect the extended scalar

When the local primitive is continuous, adding it before taking the
upper limit simply adds its value at the center. Only continuity at
the point under consideration is needed.
-/

open Set Filter
open scoped Topology

namespace Real

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {i : X → Y} {u : X → ℝ} {a b : ℝ} {y : Y} {α : Y → ℝ}

omit [TopologicalSpace X] in
/-- The corrected function remains bounded above on the regular
points near this center. No bound on the primitive far away is needed. -/
theorem regular_local_bound (bnd : ∀ x, u x ≤ b) (c : ContinuousAt α y) (i : X → Y) :
    ∃ M, ∀ᶠ x in comap i (𝓝 y), (u + α ∘ i) x ≤ M := by
  have t : Tendsto (α ∘ i) (comap i (𝓝 y)) (𝓝 (α y)) := c.tendsto.comp tendsto_comap
  obtain ⟨m, hm⟩ := t.isBoundedUnder_le
  refine ⟨b + m, ?_⟩
  filter_upwards [show ∀ᶠ x in comap i (𝓝 y), α (i x) ≤ m from hm] with x hx
  exact add_le_add (bnd x) hx

/-- Taking the upper limit commutes with the correction by the
primitive of the background form. -/
theorem regularUpper_add (di : IsDenseInducing i) (bound : ∀ x, u x ∈ Icc a b)
    (c : ContinuousAt α y) :
    regularUpper i (u + α ∘ i) y = regularUpper i u y + α y := by
  let := di.comap_nhds_neBot y
  have hi : (comap i (𝓝 y)).IsBoundedUnder (· ≤ ·) u :=
    ⟨b, show ∀ᶠ x in comap i (𝓝 y), u x ≤ b from Eventually.of_forall fun x => (bound x).2⟩
  have lo : (comap i (𝓝 y)).IsBoundedUnder (· ≥ ·) u :=
    ⟨a, show ∀ᶠ x in comap i (𝓝 y), a ≤ u x from Eventually.of_forall fun x => (bound x).1⟩
  have t : Tendsto (α ∘ i) (comap i (𝓝 y)) (𝓝 (α y)) := c.tendsto.comp tendsto_comap
  have l := le_limsup_add hi lo.isCoboundedUnder_le t.isBoundedUnder_le t.isBoundedUnder_ge
  have r := limsup_add_le lo hi t.isBoundedUnder_ge.isCoboundedUnder_le t.isBoundedUnder_le
  rw [t.liminf_eq] at l
  rw [t.limsup_eq] at r
  exact le_antisymm r l

/-- The canonical extension lies below every upper semicontinuous
majorant on the ambient space. -/
theorem regularUpper_minimal (di : IsDenseInducing i) (lo : ∀ x, a ≤ u x)
    {v : Y → ℝ} (usc : UpperSemicontinuous v) (le : ∀ x, u x ≤ v (i x)) :
    ∀ y, regularUpper i u y ≤ v y := by
  intro z
  let := di.comap_nhds_neBot z
  have lower : (comap i (𝓝 z)).IsBoundedUnder (· ≥ ·) u :=
    ⟨a, show ∀ᶠ x in comap i (𝓝 z), a ≤ u x from Eventually.of_forall lo⟩
  refine le_of_forall_gt_imp_ge_of_dense fun c hc =>
    limsup_le_of_le lower.isCoboundedUnder_le ?_
  filter_upwards [tendsto_comap.eventually (usc z c hc)] with x hx
  exact (le x).trans (le_of_lt hx)

end Real
