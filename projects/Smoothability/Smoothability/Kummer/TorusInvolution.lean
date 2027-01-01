/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusSmooth
public import Smoothability.Kummer.TorusFixedPoints
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # The holomorphic sign action and its actual free quotient -/

public section
noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace Smoothability.Kummer

/-- Negation on the original torus is holomorphic, proved by lifting it through
the original lattice projection and its smooth local inverses. -/
theorem contMDiff_torus_neg :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun x : Torus => -x) := by
  intro x
  obtain ⟨z, rfl⟩ := torusProjection_surjective x
  have hπ := isLocalDiffeomorph_torusProjection z
  have hn : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun z : ℂ × ℂ => -z) := contDiff_neg.contMDiff
  have hc := contMDiff_torusProjection.contMDiffAt.comp _
    (hn.contMDiffAt.comp _ hπ.contMDiffAt_localInverse)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hπ.localInverse_eventuallyEq_right] with y hy
  change -y = torusProjection (-hπ.localInverse y)
  rw [map_neg]
  exact congrArg Neg.neg hy.symm

instance torus_contMDiffConstSMul : ContMDiffConstSMul 𝓘(ℂ, ℂ × ℂ) ∞ ℤˣ Torus where
  contMDiff_const_smul u := by
    rcases Int.isUnit_iff.mp u.isUnit with h | h
    · simp only [Units.smul_def, h, one_smul]
      exact contMDiff_id
    · simp only [Units.smul_def, h, neg_one_smul]
      exact contMDiff_torus_neg

/-- The actual torus orbit space, including its sixteen singular orbits. -/
abbrev TorusQuotient := MulAction.orbitRel.Quotient ℤˣ Torus

/-- The actual points on which the sign action is free. -/
abbrev FreeTorus := TauCeti.freeLocus ℤˣ Torus

/-- The quotient of the actual free locus, equipped with the quotient topology. -/
abbrev FreeTorusQuotient := MulAction.orbitRel.Quotient ℤˣ FreeTorus

instance freeTorusQuotient_chartedSpace : ChartedSpace (ℂ × ℂ) FreeTorusQuotient :=
  MulAction.instChartedSpaceQuotient (G := ℤˣ) (M := FreeTorus)

theorem mem_freeTorus_iff (x : Torus) : x ∈ TauCeti.freeLocus ℤˣ Torus ↔ -x ≠ x := by
  constructor
  · intro hx he
    apply TauCeti.smul_ne_of_ne_one ℤˣ Torus hx (g := (-1 : ℤˣ)) (by decide)
    simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul] using he
  · intro hx
    apply (TauCeti.mem_freeLocus ℤˣ Torus).mpr
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro u hu
    have he := MulAction.mem_stabilizer_iff.mp hu
    rcases Int.isUnit_iff.mp u.isUnit with h | h
    · exact Units.ext h
    · exact (hx (by simpa only [Units.smul_def, h, neg_one_smul] using he)).elim

/-- The actual regular quotient inherits a complex smooth surface structure. -/
instance freeTorusQuotient_complex_isManifold :
    IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ FreeTorusQuotient :=
  TauCeti.instIsManifoldQuotient (G := ℤˣ) (M := FreeTorus)

/-- The actual projection on the free locus is a holomorphic local diffeomorphism. -/
theorem isLocalDiffeomorph_freeTorusQuotientMk :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus)) :=
  TauCeti.isLocalDiffeomorph_quotientMk

end Smoothability.Kummer
