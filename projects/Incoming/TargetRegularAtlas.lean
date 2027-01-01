/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of Peng Lu's projective chart construction.
-/
import AmbientAtlasBase
import RegularTarget
import DifferentialFrame
import ProjectiveHausdorff
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading

/-! # Complex charts on the full regular locus of the target

Use the projective coordinate rings to detect regularity, then apply the
implicit function theorem on the regular locus. The affine ratio patches
give a finite second countable cover of the whole space of complex points.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open TopologicalSpace
open scoped Manifold ContDiff

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 1100000 in
-- The affine ring, differential and inverse function tests use the very same point labels.
/-- The ordinary topology on the regular complex points carries an immersed
complex atlas of the prescribed dimension. No resolution of the target is needed. -/
theorem target_regular_atlas (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {Y : Scheme.{0}} [IsIntegral Y] (s : Y ⟶ Spec (CommRingCat.of ℂ))
    (n : ℕ) (j : Y ⟶ Proj (grading n)) [IsClosedImmersion j] (hj : j ≫ projectiveBase n = s)
    (hd : Order.krullDim Y = Module.finrank ℂ E) :
    letI := ordinaryTopology s
    let V := {y : OverPoint s // IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s y))}
    IsOpen {y : OverPoint s | IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s y))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
      ∃ _ : SigmaCompactSpace V, ∃ _ : T2Space V,
        nativeDiscPointCompatible n j E (fun y : V => y.val.val) := by
  let := ordinaryTopology s
  let V := {y : OverPoint s // IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s y))}
  have : IsProper (projectiveBase n) := (native_disc_marking_pointgrading n).2.2.2.2.1
  have : IsProper s := by rw [← hj]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := LocallyOfFiniteType.jacobsonSpace s
  have hdim := (native_disc_marking_pointheight s (Module.finrank ℂ E)
    (rational_frame s (Module.finrank ℂ E) hd).1).1
  obtain ⟨f, a, hf, hl, patches, ha⟩ := ordinary_atlas_base s n j hj
  let q := fun y : OverPoint s => y.val
  have hq (y : OverPoint s) : q y ≫ j ≫ projectiveBase n = 𝟙 _ := by
    rw [hj]
    exact y.property
  have he := native_disc_marking_pointlines n j q hq ⟨f, hf.isEmbedding, hl⟩
  have hr := (native_disc_marking_pointzeros n j s hj).2 he
  obtain ⟨ho, hpatch⟩ := native_disc_marking_pointregopen n j q (Module.finrank ℂ E) hq hdim hr
  have : T2Space (OverPoint s) := ordinary_projective_hausdorff s j hj
  have : CompactSpace (OverPoint s) := (ordinary_compact_embedding s n j hj).1
  let U := fun i : Fin (n + 1) => {y : OverPoint s | (f y).rep i ≠ 0}
  have : ∀ i, SecondCountableTopology (U i) :=
    fun i => (patches i).2.secondCountableTopology
  have : SecondCountableTopology (OverPoint s) :=
    secondCountableTopology_of_countable_cover (U := U) (fun i => (patches i).1)
      (Set.iUnion_eq_univ_iff.mpr fun y => ⟨a y.val, ha y⟩)
  have hloc : LocallyCompactSpace V := ho.locallyCompactSpace
  have hcnt : SecondCountableTopology V := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have cs : SigmaCompactSpace V :=
    @sigmaCompactSpace_of_locallyCompact_secondCountable V _ hloc hcnt
  let r := fun y : V => y.val.val
  have ht := native_disc_marking_pointpatchring n j r (Module.finrank ℂ E)
    (fun y => hq y.val) hdim (fun y => y.property) hpatch
  have hm := native_disc_marking_pointjets.2 n j r (Module.finrank ℂ E) ht
  have hi := native_disc_marking_pointminors n j r (Module.finrank ℂ E) hm
  have hg := native_disc_marking_pointimplicit n j r E hi
  obtain ⟨c, hc, k, hk, hrank⟩ :=
    native_disc_marking_pointgraphatlas n j s hj r E (fun y => y.val.property) hg
  refine ⟨ho, c, hc, cs, inferInstance, native_disc_marking_pointcompatible n j E r ?_⟩
  intro p
  have hw := (native_disc_marking_pointconstants n j s hj (r ∘ (chartAt E p).symm)
    (fun y => ((chartAt E p).symm y).val.property) (chartAt E p p) (k p)).2.mp (hk p)
  exact ⟨k p, hw, hrank p⟩

end MMPCheck.Projective
end
