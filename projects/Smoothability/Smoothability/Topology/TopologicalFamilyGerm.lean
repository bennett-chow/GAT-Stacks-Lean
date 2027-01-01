/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ProductMicrobundle
public import Smoothability.Topology.SectionNeighborhoodGermQuotient
public import Smoothability.Topology.TopologicalHomeomorphismFamily

/-! # Actual homeomorphism families give section-neighborhood germs

The original global product homeomorphism defines a representative with full
source and target. Passing to its section germ is a group homomorphism, in the
same composition order. Equality is characterized by actual agreement near the
whole zero section, not by equality of global homeomorphisms.
-/

public section
noncomputable section

open Set Filter Topology

namespace Smoothability.TopologicalHomeomorphismFamily

variable {P F : Type*} [TopologicalSpace P] [TopologicalSpace F] [Zero F]

/-- A genuine global family is an actual neighborhood equivalence of the
original product zero section and projection, with full source and target. -/
@[expose] def toSectionNeighborhoodEquiv (e : TopologicalHomeomorphismFamily P F) :
    SectionNeighborhoodEquiv (productZeroSectionMap P F) (productProjectionMap P F)
      (productZeroSectionMap P F) (productProjectionMap P F) where
  chart := e.homeomorph.toOpenPartialHomeomorph
  source_section := fun _ => trivial
  target_section := fun _ => trivial
  map_section := e.zeroSection
  map_projection := fun z _ => e.projection z

/-- The neighborhood representative uses the original total map. -/
theorem toSectionNeighborhoodEquiv_apply (e : TopologicalHomeomorphismFamily P F) (z : P × F) :
    e.toSectionNeighborhoodEquiv.chart z = e.homeomorph z := rfl

/-- Its inverse is the original jointly continuous inverse. -/
theorem toSectionNeighborhoodEquiv_inverse_apply (e : TopologicalHomeomorphismFamily P F)
    (z : P × F) : e.toSectionNeighborhoodEquiv.chart.symm z = e.homeomorph.symm z := rfl

/-- Taking the actual zero-section germ respects the original group operations. -/
@[expose] def toGerm : TopologicalHomeomorphismFamily P F →*
    SectionNeighborhoodGerm (productZeroSectionMap P F) (productProjectionMap P F)
      (productZeroSectionMap P F) (productProjectionMap P F) where
  toFun e := SectionNeighborhoodGerm.mk e.toSectionNeighborhoodEquiv
  map_one' := by
    apply Quotient.sound
    apply SectionNeighborhoodEquiv.germEq_of_eqOn_source_inter
    intro z _
    rfl
  map_mul' e d := by
    apply Quotient.sound
    apply SectionNeighborhoodEquiv.germEq_of_eqOn_source_inter
    intro z _
    rfl

/-- The image is represented by the original family on the original product. -/
theorem toGerm_apply (e : TopologicalHomeomorphismFamily P F) :
    toGerm e = SectionNeighborhoodGerm.mk e.toSectionNeighborhoodEquiv := rfl

/-- Two images agree precisely when their original total maps agree near the
entire original zero section. Global agreement is neither assumed nor asserted. -/
theorem toGerm_eq_iff (e d : TopologicalHomeomorphismFamily P F) :
    toGerm e = toGerm d ↔
      (e.homeomorph : P × F → P × F) =ᶠ[𝓝ˢ (range (productZeroSectionMap P F))]
        (d.homeomorph : P × F → P × F) :=
  SectionNeighborhoodGerm.mk_eq_mk_iff_eventuallyEq e.toSectionNeighborhoodEquiv
    d.toSectionNeighborhoodEquiv

/-- Inversion of a family maps to inversion of its actual section germ. -/
theorem toGerm_inv (e : TopologicalHomeomorphismFamily P F) :
    toGerm e⁻¹ = (toGerm e)⁻¹ := map_inv toGerm e

end Smoothability.TopologicalHomeomorphismFamily
