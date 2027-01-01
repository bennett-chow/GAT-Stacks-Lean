/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.OpenSubtype


import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Corestriction to an open target

Reuse composition with the inverse of the existing smooth open inclusion.
The source, inverse, sourcewise values and differential are retained.
-/
noncomputable section
open Manifold Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.PartialDiffeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Corestrict an actual smooth partial diffeomorphism to an open set containing
its target, preserving its source, inverse, sourcewise values and differential. -/
theorem exists_corestrictOpen
    (Φ : _root_.PartialDiffeomorph I J M N ∞)
    (U : Opens N) (hU : Nonempty U) (ht : Φ.target ⊆ (U : Set N)) :
    ∃ Ψ : _root_.PartialDiffeomorph I J M U ∞,
      Ψ.source = Φ.source ∧ Ψ.target = Subtype.val ⁻¹' Φ.target ∧
      (∀ x ∈ Φ.source, (Ψ x : N) = Φ x) ∧
      (∀ y : U, Ψ.symm y = Φ.symm y.val) ∧
      ∀ x ∈ Φ.source, mfderiv I J Ψ x = mfderiv I J Φ x := by
  let i := subtypeVal (I := J) U hU
  let Ψ := Φ.trans i.symm
  have his : i.source = Set.univ := rfl
  have hit : i.target = (U : Set N) :=
    U.openPartialHomeomorphSubtypeCoe_target hU
  have hs : Ψ.source = Φ.source := by
    change Φ.source ∩ (Φ : M → N) ⁻¹' i.target = Φ.source
    rw [hit]
    exact inter_eq_left.mpr fun x hx => ht (Φ.map_source' hx)
  have htgt : Ψ.target = Subtype.val ⁻¹' Φ.target := by
    change i.source ∩ (i : U → N) ⁻¹' Φ.target = Subtype.val ⁻¹' Φ.target
    rw [his, univ_inter]
    rfl
  have hv : ∀ x ∈ Φ.source, (Ψ x : N) = Φ x := by
    intro x hx
    exact i.right_inv' (by rw [hit]; exact ht (Φ.map_source' hx))
  refine ⟨Ψ, hs, htgt, hv, fun _ => rfl, ?_⟩
  intro x hx
  rw [← DifferentialGeometry.mfderiv_subtypeVal_comp (I := I) (J := J) Ψ x]
  exact (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) hv).mfderiv_eq

end DifferentialGeometry.Topology.PartialDiffeomorph
end

/-! # Transitions between retained corestricted charts

The original-open-source charts and their ambient counterparts are supplied.
Their retained source, target and sourcewise inclusion identities determine
the same coordinate transition and derivative on the exact common source.
No chart or Sobolev witness is replaced.
-/
noncomputable section
open Manifold Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.PartialDiffeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Source equality and the sourcewise inclusion identity already determine
the inverse of the retained chart on its target. -/
theorem symm_apply_eq_of_sourcewise_corestriction
    (F : _root_.PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (U : Opens M)
    (Ψ : _root_.PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hsrc : Ψ.source = F.source)
    (hval : ∀ z ∈ F.source, (Ψ z : M) = F z)
    {q : U} (hq : q ∈ Ψ.target) : Ψ.symm q = F.symm (q : M) := by
  have hsΨ : Ψ.symm q ∈ Ψ.source := Ψ.toPartialEquiv.map_target hq
  have hsF : Ψ.symm q ∈ F.source := hsrc ▸ hsΨ
  have he : F (Ψ.symm q) = (q : M) :=
    (hval (Ψ.symm q) hsF).symm.trans
      (congrArg Subtype.val (Ψ.apply_symm_apply hq))
  exact (F.symm_apply_apply hsF).symm.trans (congrArg F.symm he)

/-- The retained original-open-source and ambient transitions have the same
source. Only sourcewise equality is needed; totalized values are irrelevant. -/
theorem trans_symm_source_eq_of_sourcewise_corestriction
    (Fx Fy : _root_.PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (U : Opens M)
    (Ψx Ψy : _root_.PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hsrcx : Ψx.source = Fx.source)
    (htgty : Ψy.target = Subtype.val ⁻¹' Fy.target)
    (hvalx : ∀ z ∈ Fx.source, (Ψx z : M) = Fx z) :
    (Ψx.trans Ψy.symm).source = (Fx.trans Fy.symm).source := by
  ext z
  change (z ∈ Ψx.source ∧ Ψx z ∈ Ψy.target) ↔
    (z ∈ Fx.source ∧ Fx z ∈ Fy.target)
  rw [hsrcx, htgty]
  constructor
  · intro hz
    exact ⟨hz.1, by simpa only [mem_preimage, hvalx z hz.1] using hz.2⟩
  · intro hz
    exact ⟨hz.1, by simpa only [mem_preimage, hvalx z hz.1] using hz.2⟩

/-- The transition value is unchanged on the exact common source by retaining
both charts through corestriction into the same original open domain. -/
theorem trans_symm_apply_eq_of_sourcewise_corestriction
    (Fx Fy : _root_.PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (U : Opens M)
    (Ψx Ψy : _root_.PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hsrcx : Ψx.source = Fx.source) (hsrcy : Ψy.source = Fy.source)
    (hvalx : ∀ z ∈ Fx.source, (Ψx z : M) = Fx z)
    (hvaly : ∀ z ∈ Fy.source, (Ψy z : M) = Fy z)
    {z : E} (hz : z ∈ (Ψx.trans Ψy.symm).source) :
    (Ψx.trans Ψy.symm) z = (Fx.trans Fy.symm) z := by
  have hzx : z ∈ Fx.source := hsrcx ▸ hz.1
  change Ψy.symm (Ψx z) = Fy.symm (Fx z)
  have hi : Ψy.symm (Ψx z) = Fy.symm (Ψx z : M) :=
    symm_apply_eq_of_sourcewise_corestriction Fy U Ψy hsrcy hvaly (q := Ψx z) hz.2
  exact hi.trans (congrArg Fy.symm (hvalx z hzx))

/-- The exact value identity on the open overlap also retains the ordinary
coordinate derivative, so ambient geometric estimates apply to original-U data. -/
theorem fderiv_trans_symm_eq_of_sourcewise_corestriction
    (Fx Fy : _root_.PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (U : Opens M)
    (Ψx Ψy : _root_.PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hsrcx : Ψx.source = Fx.source) (hsrcy : Ψy.source = Fy.source)
    (hvalx : ∀ z ∈ Fx.source, (Ψx z : M) = Fx z)
    (hvaly : ∀ z ∈ Fy.source, (Ψy z : M) = Fy z)
    {z : E} (hz : z ∈ (Ψx.trans Ψy.symm).source) :
    fderiv ℝ (Ψx.trans Ψy.symm) z = fderiv ℝ (Fx.trans Fy.symm) z := by
  have heq : (Ψx.trans Ψy.symm : E → E) =ᶠ[𝓝 z] (Fx.trans Fy.symm : E → E) := by
    filter_upwards [(Ψx.trans Ψy.symm).open_source.mem_nhds hz] with a ha
    exact trans_symm_apply_eq_of_sourcewise_corestriction
      Fx Fy U Ψx Ψy hsrcx hsrcy hvalx hvaly ha
  exact heq.fderiv_eq

end DifferentialGeometry.Topology.PartialDiffeomorph
end
