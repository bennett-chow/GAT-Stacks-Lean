/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluingManifold

/-! # Smooth atlases on gluing along a diffeomorphism of open subsets -/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace Set Filter
open scoped Manifold ContDiff

namespace Smoothability.OpenGluing

universe u
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace H Y] {U : Opens X} {V : Opens Y}

private theorem exists_extension_contMDiffAt (f : U → Y) (hf : ContMDiff I I n f)
    (x : U) : ∃ T : X → Y, ContMDiffAt I I n T x ∧ ∀ z : U, T z = f z := by
  classical
  let T : X → Y := fun z => if hz : z ∈ U then f ⟨z, hz⟩ else f x
  have hT (z : U) : T z = f z := by simp only [T, dite_eq_left z.property]
  refine ⟨T, ?_, hT⟩
  apply (contMDiffAt_subtype_iff (U := U) (x := x)).mp
  have hEq : (fun z : U => T z) = f := funext hT
  rw [hEq]
  exact hf.contMDiffAt

private theorem smoothAtlasProperties (e : U ≃ₜ V) [IsManifold I n X] [IsManifold I n Y]
    (he : ContMDiff I I n e) (he' : ContMDiff I I n e.symm) :
    IsManifold I n (OpenGluing e) ∧ IsLocalDiffeomorph I I n (left e) ∧
      IsLocalDiffeomorph I I n (right e) := by
  let D := openGluingData e
  let : ∀ i, ChartedSpace H (D.U i) := by
    rintro ⟨i⟩
    cases i
    · exact inferInstanceAs (ChartedSpace H X)
    · exact inferInstanceAs (ChartedSpace H Y)
  let : ∀ i, IsManifold I n (D.U i) := by
    rintro ⟨i⟩
    cases i
    · exact inferInstanceAs (IsManifold I n X)
    · exact inferInstanceAs (IsManifold I n Y)
  have hdeck : ∀ (i j : D.J) (x : D.U i) (y : D.U j),
      D.toGlueData.ι i x = D.toGlueData.ι j y →
        ∃ T : D.U i → D.U j, ContMDiffAt I I n T x ∧
          D.toGlueData.ι j ∘ T =ᶠ[𝓝 x] D.toGlueData.ι i := by
    rintro ⟨i⟩ ⟨j⟩ x y hxy
    cases i <;> cases j
    · exact ⟨(id : X → X), (show ContMDiffAt I I n (id : X → X) x from contMDiffAt_id),
        Filter.Eventually.of_forall fun _ => rfl⟩
    · change X at x
      change Y at y
      change left e x = right e y at hxy
      obtain ⟨z, rfl, _⟩ := (left_eq_right_iff e x y).mp hxy
      obtain ⟨T, hT, hTe⟩ := exists_extension_contMDiffAt
        (fun w : U => (e w : Y)) (contMDiff_subtype_val.comp he) z
      refine ⟨T, hT, ?_⟩
      filter_upwards [U.isOpen.mem_nhds z.property] with w hw
      change right e (T w) = left e w
      rw [hTe ⟨w, hw⟩]
      exact (left_overlap e ⟨w, hw⟩).symm
    · change Y at x
      change X at y
      change right e x = left e y at hxy
      obtain ⟨z, _, hx⟩ := (left_eq_right_iff e y x).mp hxy.symm
      have hxV : x ∈ V := hx ▸ (e z).property
      obtain ⟨T, hT, hTe⟩ := exists_extension_contMDiffAt
        (fun w : V => (e.symm w : X)) (contMDiff_subtype_val.comp he') ⟨x, hxV⟩
      refine ⟨T, hT, ?_⟩
      filter_upwards [V.isOpen.mem_nhds hxV] with w hw
      change left e (T w) = right e w
      rw [hTe ⟨w, hw⟩]
      simpa only [Homeomorph.apply_symm_apply] using left_overlap e (e.symm ⟨w, hw⟩)
    · exact ⟨(id : Y → Y), (show ContMDiffAt I I n (id : Y → Y) x from contMDiffAt_id),
        Filter.Eventually.of_forall fun _ => rfl⟩
  have hm := TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding
    (fun i => D.ι_isOpenEmbedding i) (fun x => D.ι_jointly_surjective x) hdeck
  refine ⟨hm, ?_, ?_⟩
  · intro x
    let j : D.J := ⟨false⟩
    let : Nonempty (D.U j) := ⟨x⟩
    let φ := TauCeti.partialDiffeomorphOfIsOpenEmbedding
      (fun i => D.ι_isOpenEmbedding i) (fun x => D.ι_jointly_surjective x) hdeck j
    let ψ : PartialDiffeomorph I I X (OpenGluing e) n := φ
    have hs : ψ.source = univ := TauCeti.partialDiffeomorphOfIsOpenEmbedding_source
      (fun i => D.ι_isOpenEmbedding i) (fun x => D.ι_jointly_surjective x) hdeck j
    have hf : (ψ : X → OpenGluing e) = left e :=
      TauCeti.coe_partialDiffeomorphOfIsOpenEmbedding
        (fun i => D.ι_isOpenEmbedding i) (fun x => D.ι_jointly_surjective x) hdeck j
    rw [← hf]
    exact ψ.isLocalDiffeomorphAt I I n (hs ▸ mem_univ x)
  · intro y
    let j : D.J := ⟨true⟩
    let : Nonempty (D.U j) := ⟨y⟩
    let φ := TauCeti.partialDiffeomorphOfIsOpenEmbedding
      (fun i => D.ι_isOpenEmbedding i) (fun x => D.ι_jointly_surjective x) hdeck j
    let ψ : PartialDiffeomorph I I Y (OpenGluing e) n := φ
    have hs : ψ.source = univ := TauCeti.partialDiffeomorphOfIsOpenEmbedding_source
      (fun i => D.ι_isOpenEmbedding i) (fun x => D.ι_jointly_surjective x) hdeck j
    have hf : (ψ : Y → OpenGluing e) = right e :=
      TauCeti.coe_partialDiffeomorphOfIsOpenEmbedding
        (fun i => D.ι_isOpenEmbedding i) (fun x => D.ι_jointly_surjective x) hdeck j
    rw [← hf]
    exact ψ.isLocalDiffeomorphAt I I n (hs ▸ mem_univ y)

/-- If the overlap homeomorphism and its inverse are Cⁿ, the transported atlas
on the actual glued space is a Cⁿ manifold. -/
theorem isManifold (e : U ≃ₜ V) [IsManifold I n X] [IsManifold I n Y]
    (he : ContMDiff I I n e) (he' : ContMDiff I I n e.symm) :
    IsManifold I n (OpenGluing e) := (smoothAtlasProperties e he he').1

/-- The first actual open inclusion is a local diffeomorphism for the gluing atlas. -/
theorem isLocalDiffeomorph_left (e : U ≃ₜ V) [IsManifold I n X] [IsManifold I n Y]
    (he : ContMDiff I I n e) (he' : ContMDiff I I n e.symm) :
    IsLocalDiffeomorph I I n (left e) := (smoothAtlasProperties e he he').2.1

/-- The second actual open inclusion is a local diffeomorphism for the gluing atlas. -/
theorem isLocalDiffeomorph_right (e : U ≃ₜ V) [IsManifold I n X] [IsManifold I n Y]
    (he : ContMDiff I I n e) (he' : ContMDiff I I n e.symm) :
    IsLocalDiffeomorph I I n (right e) := (smoothAtlasProperties e he he').2.2

/-- Smoothness of the first actual inclusion, retaining its original point map. -/
theorem contMDiff_left (e : U ≃ₜ V) [IsManifold I n X] [IsManifold I n Y]
    (he : ContMDiff I I n e) (he' : ContMDiff I I n e.symm) :
    ContMDiff I I n (left e) := (isLocalDiffeomorph_left e he he').contMDiff

/-- Smoothness of the second actual inclusion, retaining its original point map. -/
theorem contMDiff_right (e : U ≃ₜ V) [IsManifold I n X] [IsManifold I n Y]
    (he : ContMDiff I I n e) (he' : ContMDiff I I n e.symm) :
    ContMDiff I I n (right e) := (isLocalDiffeomorph_right e he he').contMDiff

end Smoothability.OpenGluing
