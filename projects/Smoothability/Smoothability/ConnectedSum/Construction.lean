/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.EuclideanNeighborhood
public import Smoothability.Topology.PuncturedManifold
public import Smoothability.Topology.InversionGraph
public import Smoothability.Topology.OpenGluingManifold

/-! # A chosen connected sum from two full Euclidean coordinate embeddings

The underlying topology is the gluing of the punctured manifolds by radial
inversion on the two punctured coordinate images. The gluing is Hausdorff,
and it is compact when both input spaces are compact.
-/

public section

noncomputable section

open Set Topology TopologicalSpace Metric

namespace Smoothability

universe u
variable {E M N : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [TopologicalSpace N]

/-- The chosen sum determined by two open Euclidean coordinate embeddings. -/
@[expose] def ChartConnectedSum (f : C(E, M)) (hf : IsOpenEmbedding f)
    (g : C(E, N)) (hg : IsOpenEmbedding g) : Type u :=
  OpenGluing (inversionGluingHomeomorph f hf g hg)

namespace ChartConnectedSum

variable (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g)

instance : TopologicalSpace (ChartConnectedSum f hf g hg) :=
  inferInstanceAs (TopologicalSpace (OpenGluing (inversionGluingHomeomorph f hf g hg)))

/-- The chosen sum carries the atlas induced from its actual punctured input pieces. -/
instance chartedSpace [T1Space M] [T1Space N] [ChartedSpace E M] [ChartedSpace E N] :
    ChartedSpace E (ChartConnectedSum f hf g hg) :=
  inferInstanceAs (ChartedSpace E (OpenGluing (inversionGluingHomeomorph f hf g hg)))

/-- The two original punctured pieces are embedded in the chosen sum. -/
@[expose] def left : C(↥({f 0}ᶜ : Set M), ChartConnectedSum f hf g hg) :=
  OpenGluing.left (inversionGluingHomeomorph f hf g hg)

/-- The second punctured piece is embedded in the chosen sum. -/
@[expose] def right : C(↥({g 0}ᶜ : Set N), ChartConnectedSum f hf g hg) :=
  OpenGluing.right (inversionGluingHomeomorph f hf g hg)

theorem isOpenEmbedding_left : IsOpenEmbedding (left f hf g hg) :=
  OpenGluing.isOpenEmbedding_left _

theorem isOpenEmbedding_right : IsOpenEmbedding (right f hf g hg) :=
  OpenGluing.isOpenEmbedding_right _

/-- The two punctured pieces cover the chosen sum. -/
theorem range_left_union_range_right :
    range (left f hf g hg) ∪ range (right f hf g hg) = univ :=
  OpenGluing.range_left_union_range_right _

/-- The chart-coordinate inversion is the actual identification in the quotient. -/
theorem left_chart_eq_right_inversion (v : ↥({0}ᶜ : Set E)) :
    left f hf g hg (puncturedChartMap f hf.injective v) =
      right f hf g hg (puncturedChartMap g hg.injective (puncturedInversionHomeomorph v)) := by
  have h := OpenGluing.left_overlap (inversionGluingHomeomorph f hf g hg)
    (puncturedChartHomeomorph f hf v)
  change OpenGluing.left (inversionGluingHomeomorph f hf g hg) _ =
    OpenGluing.right (inversionGluingHomeomorph f hf g hg) _
  simpa only [inversionGluingHomeomorph_apply_chart, coe_puncturedChartHomeomorph] using h

/-- Closedness of the radial-inversion graph proves Hausdorffness. -/
instance t2Space [ProperSpace E] [T2Space M] [T2Space N] :
    T2Space (ChartConnectedSum f hf g hg) :=
  (OpenGluing.t2Space_iff_isClosed_overlapGraph _).mpr
    (isClosed_overlapGraph_inversion f hf g hg)

/-- The actual intersection of the two open pieces is the punctured model space. -/
def overlapHomeomorph :
    ↥(range (left f hf g hg) ∩ range (right f hf g hg)) ≃ₜ ↥({0}ᶜ : Set E) :=
  (OpenGluing.overlapHomeomorph (inversionGluingHomeomorph f hf g hg)).symm.trans
    (puncturedChartHomeomorph f hf).symm

/-- The overlap coordinates are inserted through the original left chart. -/
@[simp]
theorem coe_overlapHomeomorph_symm (v : ↥({0}ᶜ : Set E)) :
    ((overlapHomeomorph f hf g hg).symm v : ChartConnectedSum f hf g hg) =
      left f hf g hg (puncturedChartMap f hf.injective v) := by
  change ((OpenGluing.overlapHomeomorph (inversionGluingHomeomorph f hf g hg))
    (puncturedChartHomeomorph f hf v)).val = _
  rw [OpenGluing.coe_overlapHomeomorph, coe_puncturedChartHomeomorph]
  rfl

omit [InnerProductSpace ℝ E] in
include hf in
private theorem isCompact_core [CompactSpace M] :
    IsCompact (Subtype.val ⁻¹' (f '' ball 0 1)ᶜ : Set ↥({f 0}ᶜ : Set M)) := by
  apply IsInducing.subtypeVal.isCompact_preimage'
    (hf.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  intro x hx
  rw [Subtype.range_coe_subtype]
  change x ≠ f 0
  intro h
  subst x
  exact hx ⟨0, mem_ball_self zero_lt_one, rfl⟩

private theorem outside_unitBall_inversion (v : ↥({0}ᶜ : Set E))
    (hv : ‖(v : E)‖ < 1) :
    puncturedChartMap g hg.injective (puncturedInversionHomeomorph v) ∈
      (Subtype.val ⁻¹' (g '' ball 0 1)ᶜ : Set ↥({g 0}ᶜ : Set N)) := by
  rintro ⟨w, hw, heq⟩
  have hwv : w = (puncturedInversionHomeomorph v : E) := hg.injective heq
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [hwv, norm_puncturedInversionHomeomorph] at hw1
  have hn : 0 < ‖(v : E)‖ := norm_pos_iff.mpr v.property
  have := (div_lt_iff₀ hn).mp hw1
  linarith

/-- The complements of the two unit coordinate balls give a compact cover of the sum. -/
instance compactSpace [CompactSpace M] [CompactSpace N] :
    CompactSpace (ChartConnectedSum f hf g hg) := by
  let K : Set ↥({f 0}ᶜ : Set M) := Subtype.val ⁻¹' (f '' ball 0 1)ᶜ
  let L : Set ↥({g 0}ᶜ : Set N) := Subtype.val ⁻¹' (g '' ball 0 1)ᶜ
  have hK : IsCompact K := isCompact_core f hf
  have hL : IsCompact L := isCompact_core g hg
  have hc : left f hf g hg '' K ∪ right f hf g hg '' L = univ := by
    apply univ_subset_iff.mp
    intro z _
    have hz : z ∈ range (left f hf g hg) ∪ range (right f hf g hg) := by
      rw [range_left_union_range_right]
      trivial
    rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : x ∈ K
      · exact Or.inl ⟨x, hx, rfl⟩
      · obtain ⟨v, hv, hfx⟩ : (x : M) ∈ f '' ball 0 1 := not_not.mp hx
        have hv0 : v ≠ 0 := fun h => x.property (hfx.symm.trans (congrArg f h))
        let v' : ↥({0}ᶜ : Set E) := ⟨v, hv0⟩
        have hxv : puncturedChartMap f hf.injective v' = x := Subtype.ext hfx
        refine Or.inr ⟨puncturedChartMap g hg.injective (puncturedInversionHomeomorph v'),
          outside_unitBall_inversion g hg v' (mem_ball_zero_iff.mp hv), ?_⟩
        rw [← left_chart_eq_right_inversion, hxv]
    · by_cases hy : y ∈ L
      · exact Or.inr ⟨y, hy, rfl⟩
      · obtain ⟨v, hv, hgy⟩ : (y : N) ∈ g '' ball 0 1 := not_not.mp hy
        have hv0 : v ≠ 0 := fun h => y.property (hgy.symm.trans (congrArg g h))
        let v' : ↥({0}ᶜ : Set E) := ⟨v, hv0⟩
        have hyv : puncturedChartMap g hg.injective v' = y := Subtype.ext hgy
        refine Or.inl ⟨puncturedChartMap f hf.injective (puncturedInversionHomeomorph v'),
          outside_unitBall_inversion f hf v' (mem_ball_zero_iff.mp hv), ?_⟩
        have h := left_chart_eq_right_inversion f hf g hg (puncturedInversionHomeomorph v')
        have hi : puncturedInversionHomeomorph (puncturedInversionHomeomorph v') = v' :=
          Subtype.ext (EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero (v' : E))
        simpa only [hi, hyv] using h
  exact isCompact_univ_iff.mp (hc ▸
    ((hK.image (left f hf g hg).continuous).union (hL.image (right f hf g hg).continuous)))

end ChartConnectedSum
end Smoothability
