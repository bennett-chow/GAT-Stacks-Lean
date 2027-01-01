/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # The upper limit from the regular region

The approaching points belong to the domain of the inclusion.
No values at the missing points enter the definition.
-/

open Set Filter
open scoped Topology

namespace Real

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {i : X → Y} {u : X → ℝ} {a b : ℝ}

/-- The upper limit along regular points, including the center
itself when it belongs to the regular region. -/
noncomputable def regularUpper (i : X → Y) (u : X → ℝ) (y : Y) : ℝ :=
  limsup u (comap i (𝓝 y))

/-- Density prevents vacuous upper limits and preserves both
ends of the interval, also at singular points. -/
theorem regularUpper_bounds (di : IsDenseInducing i) (bound : ∀ x, u x ∈ Icc a b)
    (y : Y) : regularUpper i u y ∈ Icc a b := by
  let := di.comap_nhds_neBot y
  have hi : (comap i (𝓝 y)).IsBoundedUnder (· ≤ ·) u :=
    ⟨b, show ∀ᶠ x in comap i (𝓝 y), u x ≤ b from Eventually.of_forall fun x => (bound x).2⟩
  have lo : (comap i (𝓝 y)).IsBoundedUnder (· ≥ ·) u :=
    ⟨a, show ∀ᶠ x in comap i (𝓝 y), a ≤ u x from Eventually.of_forall fun x => (bound x).1⟩
  refine ⟨le_limsup_of_le hi ?_, limsup_le_of_le lo.isCoboundedUnder_le
    (Eventually.of_forall fun x => (bound x).2)⟩
  intro c hc
  obtain ⟨x, hx⟩ := hc.exists
  exact (bound x).1.trans hx

/-- A continuous regular potential is unchanged on the regular part. -/
theorem regularUpper_comp (di : IsDenseInducing i) (cu : Continuous u) :
    regularUpper i u ∘ i = u := by
  funext x
  change limsup u (comap i (𝓝 (i x))) = u x
  rw [← di.nhds_eq_comap x]
  exact (cu.tendsto x).limsup_eq

/-- A strict upper bound on the upper limit persists in a whole
neighborhood. It is important to insert a strictly intermediate level. -/
theorem regularUpper_usc (di : IsDenseInducing i) (bound : ∀ x, u x ∈ Icc a b) :
    UpperSemicontinuous (regularUpper i u) := by
  intro y c hc
  obtain ⟨r, hr, rc⟩ := exists_between hc
  have hi : (comap i (𝓝 y)).IsBoundedUnder (· ≤ ·) u :=
    ⟨b, show ∀ᶠ x in comap i (𝓝 y), u x ≤ b from Eventually.of_forall fun x => (bound x).2⟩
  have h : ∀ᶠ x in comap i (𝓝 y), u x < r := eventually_lt_of_limsup_lt hr hi
  obtain ⟨U, hU, small⟩ := mem_comap.mp h
  filter_upwards [eventually_eventually_nhds.mpr hU] with z hz
  let := di.comap_nhds_neBot z
  have lo : (comap i (𝓝 z)).IsBoundedUnder (· ≥ ·) u :=
    ⟨a, show ∀ᶠ x in comap i (𝓝 z), a ≤ u x from Eventually.of_forall fun x => (bound x).1⟩
  refine lt_of_le_of_lt (limsup_le_of_le lo.isCoboundedUnder_le ?_) rc
  exact mem_comap.mpr ⟨U, hz, fun x hx => (show u x < r from small hx).le⟩

/-- This measurability is available before the measure equation. -/
theorem regularUpper_measurable [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (di : IsDenseInducing i) (bound : ∀ x, u x ∈ Icc a b) : Measurable (regularUpper i u) :=
  (regularUpper_usc di bound).measurable

end Real
