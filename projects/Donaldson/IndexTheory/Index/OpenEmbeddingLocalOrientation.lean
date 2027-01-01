import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalHomology
import DifferentialGeometry.Topology.Homology.RelativeOpenEmbedding
import Mathlib.Tactic.Linter

/-!
# Locally realized local-homology orientations restrict along open embeddings

A degree-`n` *locally realized orientation* of a space `X` consists of:
- a generator `μ x` of every local homology group `H_n(X, X ∖ {x})`;
- near every point, one class relative to the complement of a compact neighbourhood that
  restricts to `μ y` at each point `y` of that neighbourhood.

This is exactly the hypothesis of the whole-boundary contradiction
(`FramedConeEndConsumer.no_framed_oriented_cone_end`), and a smooth locally constant
tangent orientation produces one (`SmoothHomologicalOrientation.exists_homological_orientation`).

Main result (`isLocallyRealizedOrientation_pullback`): such an orientation pulls back along
every open embedding `j : U → Y` into a Hausdorff space, provided `U` is locally compact.
The proof is excision for open embeddings (DG's
`integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image`) at points and
at compact neighbourhoods, together with functoriality of relative homology.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.OpenEmbeddingLocalOrientation
open Set Topology DifferentialGeometry.Topology

/-- A locally realized degree-`n` local-homology orientation of `X`. -/
def IsLocallyRealizedOrientation {X : Type} [TopologicalSpace X] (n : ℕ)
    (μ : ∀ x : X, integralLocalHomology n x) : Prop :=
  (∀ x, Function.Bijective (fun z : ℤ => z • μ x)) ∧
  ∀ x : X, ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧
    ∃ b : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ L),
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show Lᶜ ⊆ ({y}ᶜ : Set X) from compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b = μ y

/-- The identity map between equal subspaces induces a bijection on relative homology. -/
private theorem bijective_id_of_eq {X : Type} [TopologicalSpace X] (n : ℕ) {A B : Set X} (h : A = B)
    (hm : MapsTo (ContinuousMap.id X) A B) :
    Function.Bijective (integralRelativeHomologyMap n (ContinuousMap.id X) hm) := by
  subst h
  rw [integralRelativeHomologyMap_id]
  exact Function.bijective_id

/-- An open embedding into a `T₁` space induces bijections on local homology. -/
theorem bijective_pointMap {U Y : Type} [TopologicalSpace U] [TopologicalSpace Y] [T1Space Y]
    (n : ℕ) (j : C(U, Y)) (hj : IsOpenEmbedding j) (x : U) (hm : MapsTo j ({x}ᶜ) ({j x}ᶜ)) :
    Function.Bijective (integralRelativeHomologyMap n j hm) := by
  have h1 := integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image n j hj {x}
    (by rw [image_singleton]; exact isClosed_singleton)
  have hsub : MapsTo (ContinuousMap.id Y) (j '' {x})ᶜ ({j x}ᶜ) :=
    compl_subset_compl.mpr (image_singleton (f := j) (a := x)).symm.subset
  have h2 := bijective_id_of_eq n (A := (j '' {x})ᶜ) (B := {j x}ᶜ) (by rw [image_singleton]) hsub
  have h4 : integralRelativeHomologyMap n j hm = _ :=
    integralRelativeHomologyMap_comp n j (ContinuousMap.id Y)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hj.injective) : MapsTo j {x}ᶜ (j '' {x})ᶜ) hsub
  rw [h4, LinearMap.coe_comp]
  exact h2.comp h1

/-- **Locally realized orientations pull back along open embeddings.** -/
theorem isLocallyRealizedOrientation_pullback {U Y : Type} [TopologicalSpace U]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace U] (n : ℕ) (j : C(U, Y))
    (hj : IsOpenEmbedding j) (μ : ∀ y : Y, integralLocalHomology n y)
    (hμ : IsLocallyRealizedOrientation n μ) :
    ∃ μ' : ∀ x : U, integralLocalHomology n x, IsLocallyRealizedOrientation n μ' := by
  have hpt : ∀ x : U, MapsTo j ({x}ᶜ) ({j x}ᶜ) := fun x y hy h => hy (hj.injective h)
  let φ : ∀ x : U, integralLocalHomology n x ≃ₗ[ℤ] integralLocalHomology n (j x) := fun x =>
    LinearEquiv.ofBijective (integralRelativeHomologyMap n j (hpt x))
      (bijective_pointMap n j hj x (hpt x))
  refine ⟨fun x => (φ x).symm (μ (j x)), fun x => ?_, fun x => ?_⟩
  · have hfun : (fun z : ℤ => z • (φ x).symm (μ (j x))) =
        (φ x).symm ∘ (fun z : ℤ => z • μ (j x)) := by
      funext z
      simp only [Function.comp_apply, map_zsmul]
    rw [hfun]
    exact (φ x).symm.bijective.comp (hμ.1 (j x))
  · obtain ⟨L', hL'c, hxL', b', hb'⟩ := hμ.2 (j x)
    obtain ⟨C, hCc, hCx⟩ := exists_compact_mem_nhds x
    let L := C ∩ j ⁻¹' L'
    have hLc : IsCompact L := hCc.inter_right (hL'c.isClosed.preimage j.continuous)
    have hxL : x ∈ interior L := by
      rw [interior_inter]
      exact ⟨mem_interior_iff_mem_nhds.mpr hCx,
        preimage_interior_subset_interior_preimage j.continuous hxL'⟩
    have hK : MapsTo j Lᶜ (j '' L)ᶜ := mapsTo_iff_image_subset.mpr (image_compl_subset hj.injective)
    have hψ := integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image n j hj L
      (hLc.image j.continuous).isClosed
    let ψ := LinearEquiv.ofBijective (integralRelativeHomologyMap n j hK) hψ
    have hsub : MapsTo (ContinuousMap.id Y) L'ᶜ (j '' L)ᶜ :=
      compl_subset_compl.mpr (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
    refine ⟨L, hLc, hxL, ψ.symm (integralRelativeHomologyMap n (ContinuousMap.id Y) hsub b'),
      fun y hy => ?_⟩
    have hA : MapsTo (ContinuousMap.id U) Lᶜ ({y}ᶜ) :=
      compl_subset_compl.mpr (singleton_subset_iff.mpr hy)
    have hB : MapsTo (ContinuousMap.id Y) (j '' L)ᶜ ({j y}ᶜ) :=
      compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_image_of_mem j hy))
    have e3 : (integralRelativeHomologyMap n j (hpt y)).comp
          (integralRelativeHomologyMap n (ContinuousMap.id U) hA) =
        (integralRelativeHomologyMap n (ContinuousMap.id Y) hB).comp
          (integralRelativeHomologyMap n j hK) :=
      (integralRelativeHomologyMap_comp n (ContinuousMap.id U) j hA (hpt y)).symm.trans
        (integralRelativeHomologyMap_comp n j (ContinuousMap.id Y) hK hB)
    apply (φ y).injective
    change integralRelativeHomologyMap n j (hpt y)
        (integralRelativeHomologyMap n (ContinuousMap.id U) hA
          (ψ.symm (integralRelativeHomologyMap n (ContinuousMap.id Y) hsub b'))) =
      (φ y) ((φ y).symm (μ (j y)))
    rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, e3, LinearMap.comp_apply]
    have hψb : integralRelativeHomologyMap n j hK
        (ψ.symm (integralRelativeHomologyMap n (ContinuousMap.id Y) hsub b')) =
        integralRelativeHomologyMap n (ContinuousMap.id Y) hsub b' := ψ.apply_symm_apply _
    rw [hψb, ← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
    exact hb' (j y) hy.2

end IndexTheory.Index.OpenEmbeddingLocalOrientation
#lint- only unusedArguments simpNF checkType synTaut
