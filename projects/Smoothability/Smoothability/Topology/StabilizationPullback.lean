/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SectionNeighborhoodPullback
public import Smoothability.Topology.SectionNeighborhoodStabilization

/-! # Actual pullback--stabilization comparison

The original fibre-product subtypes are related by the literal reassociation
`((a,x),v) ↦ (a,(x,v))`. This is a homeomorphism before any section or pointed
structure is specified. With the original section retraction it gives an
actual section-neighborhood equivalence. Its naturality square commutes on
the genuine pulled source and target neighborhoods, hence also as germs.
No assertion about stable classification or characteristic classes is made.
-/

public section
noncomputable section

open Set TopologicalSpace Topology

namespace Smoothability

namespace MicrobundleStabilization

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] (f : C(A, B)) (p : C(X, B))
  (V : Type*) [TopologicalSpace V]

/-- The literal reassociation of the original pullback and product total spaces. -/
@[expose] def pullbackHomeomorph :
    (MicrobundlePullback.Space f p × V) ≃ₜ
      MicrobundlePullback.Space f (projectionMap V p) where
  toFun z := ⟨(z.1.val.1, (z.1.val.2, z.2)), z.1.property⟩
  invFun z := (⟨(z.val.1, z.val.2.1), z.property⟩, z.val.2.2)
  left_inv z := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl
  right_inv z := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    have ha : Continuous fun z : MicrobundlePullback.Space f p × V => z.1.val.1 :=
      (MicrobundlePullback.projection f p).continuous.comp continuous_fst
    have hx : Continuous fun z : MicrobundlePullback.Space f p × V => z.1.val.2 :=
      (MicrobundlePullback.lift f p).continuous.comp continuous_fst
    exact (ha.prodMk (hx.prodMk continuous_snd)).subtype_mk _
  continuous_invFun := by
    have ha := (MicrobundlePullback.projection f (projectionMap V p)).continuous
    have hx := (MicrobundlePullback.lift f (projectionMap V p)).continuous
    exact ((ha.prodMk hx.fst).subtype_mk _).prodMk hx.snd

/-- Both original coordinates and the added factor are retained exactly. -/
theorem pullbackHomeomorph_apply_val (z : MicrobundlePullback.Space f p × V) :
    (pullbackHomeomorph f p V z).val = (z.1.val.1, (z.1.val.2, z.2)) := rfl

/-- The actual inverse recovers the same original pullback coordinate. -/
theorem pullbackHomeomorph_symm_apply
    (z : MicrobundlePullback.Space f (projectionMap V p)) :
    (pullbackHomeomorph f p V).symm z =
      (⟨(z.val.1, z.val.2.1), z.property⟩, z.val.2.2) := rfl

/-- Reassociation preserves the original projection to the pulled base. -/
theorem pullbackHomeomorph_projection (z : MicrobundlePullback.Space f p × V) :
    MicrobundlePullback.projection f (projectionMap V p) (pullbackHomeomorph f p V z) =
      projectionMap V (MicrobundlePullback.projection f p) z := rfl

/-- The original lift and the added coordinate form the stabilized lift. -/
theorem pullbackHomeomorph_lift (z : MicrobundlePullback.Space f p × V) :
    MicrobundlePullback.lift f (projectionMap V p) (pullbackHomeomorph f p V z) =
      (MicrobundlePullback.lift f p z.1, z.2) := rfl

variable [Zero V]

/-- The original pulled section is sent to the pullback of the original stabilized section. -/
theorem pullbackHomeomorph_section (i : C(B, X)) (hi : ∀ b, p (i b) = b) (a : A) :
    pullbackHomeomorph f p V
      (sectionMap V (MicrobundlePullback.sectionMap f i p hi) a) =
        MicrobundlePullback.sectionMap f (sectionMap V i) (projectionMap V p)
          (fun b => hi b) a := by
  apply Subtype.ext
  rfl

/-- The inverse comparison has the corresponding original section equation. -/
theorem pullbackHomeomorph_symm_section (i : C(B, X))
    (hi : ∀ b, p (i b) = b) (a : A) :
    (pullbackHomeomorph f p V).symm
      (MicrobundlePullback.sectionMap f (sectionMap V i) (projectionMap V p)
        (fun b => hi b) a) =
          sectionMap V (MicrobundlePullback.sectionMap f i p hi) a := by
  exact (pullbackHomeomorph f p V).symm_apply_eq.mpr
    (pullbackHomeomorph_section f p V i hi a).symm

/-- Pullback and stabilization commute by an actual global section-neighborhood equivalence.
The only section hypothesis defines the original pulled section itself. -/
@[expose] def pullbackSectionEquiv (i : C(B, X)) (hi : ∀ b, p (i b) = b) :
    SectionNeighborhoodEquiv
      (sectionMap V (MicrobundlePullback.sectionMap f i p hi))
      (projectionMap V (MicrobundlePullback.projection f p))
      (MicrobundlePullback.sectionMap f (sectionMap V i) (projectionMap V p) (fun b => hi b))
      (MicrobundlePullback.projection f (projectionMap V p)) where
  chart := (pullbackHomeomorph f p V).toOpenPartialHomeomorph
  source_section := fun _ => mem_univ _
  target_section := fun _ => mem_univ _
  map_section := pullbackHomeomorph_section f p V i hi
  map_projection := fun z _ => pullbackHomeomorph_projection f p V z

end MicrobundleStabilization

namespace SectionNeighborhoodEquiv

open MicrobundleStabilization

variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}
  (e : SectionNeighborhoodEquiv iX pX iY pY) (f : C(A, B))
  (hiX : ∀ b, pX (iX b) = b) (hiY : ∀ b, pY (iY b) = b)
  (V : Type*) [TopologicalSpace V] [Zero V]

/-- The actual naturality square commutes on the original lifted source neighborhood. -/
theorem pullback_stabilize_square (z : MicrobundlePullback.Space f pX × V)
    (hz : z.1.val.2 ∈ e.chart.source) :
    MicrobundleStabilization.pullbackHomeomorph f pY V
      ((e.pullback f hiX hiY).chart z.1, z.2) =
        ((e.stabilize V).pullback f (fun b => hiX b) (fun b => hiY b)).chart
          (MicrobundleStabilization.pullbackHomeomorph f pX V z) := by
  apply Subtype.ext
  have hl := e.pullback_apply_val f hiX hiY z.1 hz
  have hr := (e.stabilize V).pullback_apply_val f (fun b => hiX b) (fun b => hiY b)
    (MicrobundleStabilization.pullbackHomeomorph f pX V z) ⟨hz, mem_univ _⟩
  exact (congrArg (fun w : A × Y => (w.1, (w.2, z.2))) hl).trans hr.symm

/-- The inverse naturality square uses the genuine original lifted target neighborhood. -/
theorem pullback_stabilize_symm_square (z : MicrobundlePullback.Space f pY × V)
    (hz : z.1.val.2 ∈ e.chart.target) :
    MicrobundleStabilization.pullbackHomeomorph f pX V
      ((e.pullback f hiX hiY).chart.symm z.1, z.2) =
        ((e.stabilize V).pullback f (fun b => hiX b) (fun b => hiY b)).chart.symm
          (MicrobundleStabilization.pullbackHomeomorph f pY V z) := by
  apply Subtype.ext
  have hl := e.pullback_symm_apply_val f hiX hiY z.1 hz
  have hr := (e.stabilize V).pullback_symm_apply_val f (fun b => hiX b) (fun b => hiY b)
    (MicrobundleStabilization.pullbackHomeomorph f pY V z) ⟨hz, mem_univ _⟩
  exact (congrArg (fun w : A × X => (w.1, (w.2, z.2))) hl).trans hr.symm

/-- The commuting actual neighborhood square gives its corresponding equality of germs.
No equality of the outside-source totalizations of pulled maps is required. -/
theorem pullback_stabilize_germ :
    GermEq
      (((e.pullback f hiX hiY).stabilize V).trans (pullbackSectionEquiv f pY V iY hiY))
      ((pullbackSectionEquiv f pX V iX hiX).trans
        ((e.stabilize V).pullback f (fun b => hiX b) (fun b => hiY b))) := by
  apply germEq_of_eqOn_source_inter
  intro z hz
  exact e.pullback_stabilize_square f hiX hiY V z hz.1.1.1

end SectionNeighborhoodEquiv
end Smoothability
