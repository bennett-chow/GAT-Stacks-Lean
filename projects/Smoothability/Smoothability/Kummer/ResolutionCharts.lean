/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluingSmooth
public import Smoothability.Topology.OpenGluingMap
public import Mathlib.Analysis.Complex.Basic

/-! # The two complex charts resolving the quadratic cone

The transition `(s,t) ↦ (s*t²,t⁻¹)` is defined on `t ≠ 0`, including the
exceptional locus `s = 0`. Gluing the two full complex planes by this transition
gives the local resolution used at each Kummer singularity.
-/

public section
noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Smoothability.Kummer

/-- The overlap of the two resolution charts includes every nonzero base
coordinate, with no restriction on the fibre coordinate. -/
@[expose] def resolutionOverlap : Opens (ℂ × ℂ) :=
  ⟨{z | z.2 ≠ 0}, isOpen_ne.preimage continuous_snd⟩

/-- The degree-minus-two transition, as an actual homeomorphism of the overlap. -/
@[expose] def resolutionTransition : resolutionOverlap ≃ₜ resolutionOverlap where
  toFun z := ⟨(z.1.1 * z.1.2 ^ 2, z.1.2⁻¹), inv_ne_zero z.property⟩
  invFun z := ⟨(z.1.1 * z.1.2 ^ 2, z.1.2⁻¹), inv_ne_zero z.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change z.1.1 * z.1.2 ^ 2 * (z.1.2⁻¹) ^ 2 = z.1.1
      field_simp [show z.1.2 ≠ 0 from z.property]
    · exact inv_inv _
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change z.1.1 * z.1.2 ^ 2 * (z.1.2⁻¹) ^ 2 = z.1.1
      field_simp [show z.1.2 ≠ 0 from z.property]
    · exact inv_inv _
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.fst).mul (continuous_subtype_val.snd.pow 2)).prodMk
      (continuous_subtype_val.snd.inv₀ fun z => z.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.fst).mul (continuous_subtype_val.snd.pow 2)).prodMk
      (continuous_subtype_val.snd.inv₀ fun z => z.property)

/-- The overlap relation is cut out by two polynomial equations. In particular,
the reciprocal base coordinates cannot approach zero simultaneously. -/
theorem overlapGraph_resolutionTransition :
    OpenGluing.overlapGraph resolutionTransition =
      {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1.2 * p.2.2 = 1 ∧
        p.2.1 = p.1.1 * p.1.2 ^ 2} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨mul_inv_cancel₀ z.property, rfl⟩
  · rintro ⟨hbase, hfibre⟩
    have ht : p.1.2 ≠ 0 := left_ne_zero_of_mul_eq_one hbase
    refine ⟨⟨p.1, ht⟩, ?_⟩
    change (p.1, (p.1.1 * p.1.2 ^ 2, p.1.2⁻¹)) = p
    exact Prod.ext rfl (Prod.ext hfibre.symm (inv_eq_of_mul_eq_one_right hbase))

/-- Closedness of the actual chart relation proves separation of the resolution. -/
theorem isClosed_overlapGraph_resolutionTransition :
    IsClosed (OpenGluing.overlapGraph resolutionTransition) := by
  rw [overlapGraph_resolutionTransition]
  exact (isClosed_eq (continuous_fst.snd.mul continuous_snd.snd) continuous_const).inter
    (isClosed_eq continuous_snd.fst (continuous_fst.fst.mul (continuous_fst.snd.pow 2)))

/-- The actual complex surface obtained from the two resolution charts. -/
abbrev Resolution := OpenGluing resolutionTransition

instance : T2Space Resolution :=
  (OpenGluing.t2Space_iff_isClosed_overlapGraph resolutionTransition).mpr
    isClosed_overlapGraph_resolutionTransition

end Smoothability.Kummer
