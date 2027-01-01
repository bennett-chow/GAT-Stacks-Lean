import Continuation.KirbySiebenmannE8BoundaryCollar.Boxes

/-! From genuine local product boxes to the original inclusion of the exposed boundary. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability.EightPlumbing
open TauCeti

/-- Product coordinates near the actual compact boundary point, with every positive
depth outside the entire exposed locus. -/
theorem exists_native_collar_box (x : exposedFaces) :
    ∃ (A : Opens FaceThree) (a : A) (g : A × CollarDepth → Plumbing), IsOpenEmbedding g ∧
      g (a, ⟨0, by norm_num⟩) = x.val ∧ ∀ z, g z ∈ exposedFaces ↔ z.2.val = 0 := by
  obtain ⟨U, V, hx, E, hE⟩ := exists_exposed_halfSpace_chart x.val x.property
  let y : U := ⟨x.val, hx⟩
  obtain ⟨A, a, f, hf, hzero, hb⟩ := exists_halfSpace_collar_box V (E y) ((hE y).mp x.property)
  let g (z : A × CollarDepth) := (E.symm (f z)).val
  have hg : IsOpenEmbedding g :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp (E.symm.isOpenEmbedding.comp hf)
  refine ⟨A, a, g, hg, ?_, ?_⟩
  · exact congrArg Subtype.val ((congrArg E.symm hzero).trans (E.symm_apply_apply y))
  · intro z
    exact (hE (E.symm (f z))).trans ((congrArg (fun v : V => v.val.val.2.2 = 0)
      (E.apply_symm_apply (f z))).to_iff.trans (hb z))

/-- The product boxes give Brown local collars for the actual boundary inclusion, with the
image of the positive-depth part disjoint from the whole closed boundary. -/
theorem exposedFaces_locallyCollared :
    IsLocallyCollared (Subtype.val : exposedFaces → Plumbing) := by
  classical
  intro x
  obtain ⟨A, a, g, hg, hzero, hb⟩ := exists_native_collar_box x
  let o : CollarDepth := ⟨0, by norm_num⟩
  let S : Set exposedFaces := Subtype.val ⁻¹' range g
  have hS : IsOpen S := hg.isOpen_range.preimage continuous_subtype_val
  let j (u : A) : S := ⟨⟨g (u, o), (hb (u, o)).mpr rfl⟩, ⟨(u, o), rfl⟩⟩
  have hj : IsEmbedding j := by
    let k (u : A) := (u, o)
    have hk : IsEmbedding k := isEmbedding_graph continuous_const
    have hc : IsEmbedding (g ∘ k) := hg.isEmbedding.comp hk
    let c (u : A) : exposedFaces := (j u).val
    have hc' : IsEmbedding c := hc.codRestrict exposedFaces (fun u => (j u).val.property)
    exact hc'.codRestrict S (fun u => (j u).property)
  have hs : Function.Surjective j := by
    intro y
    obtain ⟨⟨u, t⟩, he⟩ := y.property
    have hm : g (u, t) ∈ exposedFaces := he.symm ▸ y.val.property
    have ht : t = o := Subtype.ext ((hb (u, t)).mp hm)
    subst t
    exact ⟨u, Subtype.ext (Subtype.ext he)⟩
  let e : A ≃ₜ S := hj.toHomeomorphOfSurjective hs
  let c (z : S × CollarDepth) := g (e.symm z.1, z.2)
  have hc : IsOpenEmbedding c := hg.comp (e.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  refine ⟨S, hS, ⟨(a, o), hzero⟩, c, ⟨hc, ?_⟩, ?_⟩
  · intro u
    exact congrArg (fun p : S => p.val.val) (e.apply_symm_apply u)
  · rintro z ⟨p, hp⟩
    have hm : c z ∈ exposedFaces := hp ▸ p.property
    exact (hb (e.symm z.1, z.2)).mp hm

end Smoothability.EightPlumbing
