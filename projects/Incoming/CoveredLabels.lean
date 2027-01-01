/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import LabelInputs
import ProjectiveHausdorff
import PulledRatio

/-! # Recover the analytic identification with the full label preimage -/

noncomputable section
open Set Manifold CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck.Projective
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

private theorem through_forward {F U V S : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace S]
    [ChartedSpace F U] [ChartedSpace F V] [ChartedSpace F S]
    {b : U → V} (hb : nativeDiscPointForward F b) {k : S → U}
    (h : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (b ∘ k)) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ k := by
  obtain ⟨D, e, _, he⟩ := hb.2
  have c : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (e ∘ k) := by
    apply (ContMDiff.subtypeVal_comp_iff D _).mp
    rwa [show Subtype.val ∘ e ∘ k = b ∘ k from funext fun x => he (k x)]
  simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.contMDiff.comp c

set_option maxHeartbeats 1800000 in
-- The marking is first read in the compact point space, then in both regular charts.
/-- The unique lift is holomorphic in the supplied structures and
parametrizes the full inverse image of the chosen target open. -/
theorem covered_labels : CoveredLabels := by
  intro X Y _ _ p s sX hp m n i j _ _ hi hj O _ _
  subst sX
  let := ordinaryTopology (p ≫ s)
  let := ordinaryTopology s
  intro P S F _ _ _ V N _ _ _ _ _ _ _ _ hS a ha hA b hb cov
  let : CompactSpace (OverPoint (p ≫ s)) := (ordinary_compact_embedding _ m i hi).1
  let : T2Space (OverPoint s) := ordinary_projective_hausdorff _ j hj
  obtain ⟨cp, onto⟩ := outgoing_morph p s i j hi hj ⟨O, inferInstance, inferInstance⟩
  have hu (z : S) (x y : OverPoint (p ≫ s)) (hx : P x = z.val) (hy : P y = z.val) : x = y := by
    refine Subtype.ext (open_point_unique p O x.val y.val
      (congrArg Subtype.val (hx.trans hy.symm)) ?_)
    exact show P x ∈ S by rw [hx]; exact z.property
  have eb : Topology.IsOpenEmbedding b := by
    obtain ⟨D, e, _, he⟩ := hb.2
    rw [show b = (Subtype.val : D → V) ∘ e from funext fun x => (he x).symm]
    exact D.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  have em := ha.comp eb.isEmbedding
  have hv (y : S) (x : OverPoint (p ≫ s)) (hx : P x = y.val) : x ∈ range (a ∘ b) := by
    obtain ⟨w, hw⟩ := cov y.val y.property
    exact ⟨w, hu y _ x hw hx⟩
  obtain ⟨k, ck, mark, _⟩ :=
    proper_section P (Subtype.val : S → _) (a ∘ b) cp onto continuous_subtype_val em hu hv
  obtain ⟨ek, eq⟩ := lift_range p s (p ≫ s) rfl O (a ∘ b) em cp k ck mark
  let r := fun x : N => (a (b x)).val
  have hs := sections_comp (r := fun v => (a v).val) hA.1 hb.1
  have ho : IsOpen (range k) := by
    rw [eq]
    exact (p ⁻¹ᵁ O).isOpen.preimage hs.1.1
  let D : TopologicalSpace.Opens N := ⟨range k, ho⟩
  let e : S ≃ₜ D := ek.toHomeomorph
  have hc : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ e := by
    apply (ContMDiff.subtypeVal_comp_iff D _).mp
    apply through_forward hb (k := k)
    exact lift_holomorphic p O i j (fun x => (a x).val) (fun y : S => y.val.val)
      hA hS (b ∘ k) (hb.1.continuous.comp ck) (fun y => congrArg Subtype.val (mark y))
      (fun y => y.property)
  have md (x : D) : P (a (b x.val)) = (e.symm x).val := by
    have he : k (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    rw [← he]
    exact mark (e.symm x)
  have hi' : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ e.symm := by
    have hv' : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (Subtype.val : D → N) := contMDiff_subtype_val
    exact projection_holomorphic p j (fun x : D => r x.val) (fun y : S => y.val.val)
      (sections_comp (r := r) hs hv') hS e.symm e.symm.continuous
      (fun x => congrArg Subtype.val (md x))
  let d : S ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ D := ⟨e.toEquiv, hc, hi'⟩
  have hk : nativeDiscPointForward F k :=
    ⟨contMDiff_subtype_val.comp hc, D, d, rfl, fun _ => rfl⟩
  have hpr : nativeDiscPrincipalRange F (range k) := by
    let : ∀ z, IsLocalHom (nativeDiscPointEvaluation (r z)) :=
      fun z => Scheme.isLocalHom_stalkClosedPointTo' (r z)
    rw [eq]
    exact retain_principal (fun z => r z pt) (fun z => nativeDiscPointEvaluation (r z))
      hs (p ⁻¹ᵁ O)
  refine ⟨D, d.symm, fun x => Set.ext_iff.mp eq x, md, hk, hpr, mark, ?_⟩
  intro y x hx
  exact em.injective (hu y _ _ hx (mark y))

end MMPCheck.Projective
end
