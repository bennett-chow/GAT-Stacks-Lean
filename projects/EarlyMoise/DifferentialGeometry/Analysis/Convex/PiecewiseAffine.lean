import DifferentialGeometry.Analysis.Convex.Polyhedral
import Mathlib.Topology.LocallyFinite

namespace DifferentialGeometry

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

def IsLocallyPiecewiseAffineOn (f : E → F) (s : Set E) : Prop :=
  ContinuousOn f s ∧ ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    ∃ A : Set (Set E × (E →ᴬ[ℝ] F)), A.Finite ∧
      (∀ p ∈ A, IsConvexPolyhedron p.1) ∧
      (∀ y ∈ s ∩ U, ∃ p ∈ A, y ∈ p.1) ∧
      ∀ p ∈ A, Set.EqOn f p.2 (s ∩ U ∩ p.1)

namespace IsLocallyPiecewiseAffineOn

theorem continuousOn {f : E → F} {s : Set E} (hf : IsLocallyPiecewiseAffineOn f s) :
    ContinuousOn f s := hf.1

theorem mono {f : E → F} {s t : Set E} (hf : IsLocallyPiecewiseAffineOn f s)
    (ht : t ⊆ s) : IsLocallyPiecewiseAffineOn f t := by
  refine ⟨hf.1.mono ht, fun x hx => ?_⟩
  obtain ⟨U, hU, hxU, A, hA, hpoly, hcover, heq⟩ := hf.2 x (ht hx)
  refine ⟨U, hU, hxU, A, hA, hpoly, ?_, ?_⟩
  · intro y hy
    exact hcover y ⟨ht hy.1, hy.2⟩
  · intro p hp y hy
    exact heq p hp ⟨⟨ht hy.1.1, hy.1.2⟩, hy.2⟩

theorem congr {f g : E → F} {s : Set E} (hf : IsLocallyPiecewiseAffineOn f s)
    (h : Set.EqOn g f s) : IsLocallyPiecewiseAffineOn g s := by
  refine ⟨hf.1.congr h, fun x hx => ?_⟩
  obtain ⟨U, hU, hxU, A, hA, hpoly, hcover, heq⟩ := hf.2 x hx
  refine ⟨U, hU, hxU, A, hA, hpoly, hcover, ?_⟩
  intro p hp y hy
  exact (h hy.1.1).trans (heq p hp hy)

theorem of_continuousAffineMap (a : E →ᴬ[ℝ] F) (s : Set E) :
    IsLocallyPiecewiseAffineOn a s := by
  refine ⟨a.continuous.continuousOn, fun x _ => ?_⟩
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, {(Set.univ, a)},
    Set.finite_singleton _, ?_, ?_, ?_⟩
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact IsConvexPolyhedron.univ
  · intro y _
    exact ⟨(Set.univ, a), Set.mem_singleton _, Set.mem_univ y⟩
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact Set.eqOn_refl _ _

theorem of_locally_finite_polyhedral_cover {ι : Type*} {f : E → F} {s : Set E}
    (p : ι → Set E) (a : ι → E →ᴬ[ℝ] F) (hp : ∀ i, IsConvexPolyhedron (p i))
    (hcover : s ⊆ ⋃ i, p i)
    (hlocal : LocallyFinite (fun i => ((↑) : s → E) ⁻¹' p i))
    (hf : ∀ i, Set.EqOn f (a i) (s ∩ p i)) : IsLocallyPiecewiseAffineOn f s := by
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_, fun x hx => ?_⟩
  · apply hlocal.continuous
    · apply Set.eq_univ_iff_forall.mpr
      intro x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover x.prop)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      exact (hp i).isClosed.preimage continuous_subtype_val
    · intro i
      exact ((a i).continuous.comp continuous_subtype_val).continuousOn.congr
        (fun x hx => hf i ⟨x.prop, hx⟩)
  · obtain ⟨V, hV, hfinite⟩ := hlocal ⟨x, hx⟩
    rw [nhds_subtype_eq_comap] at hV
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV
    obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.mp hW
    refine ⟨U, hU, hxU,
      (fun i => (p i, a i)) '' {i | (((↑) : s → E) ⁻¹' p i ∩ V).Nonempty},
      hfinite.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      exact hp i
    · intro y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hy.1)
      refine ⟨(p i, a i), ?_, hi⟩
      exact ⟨i, ⟨⟨y, hy.1⟩, hi, hWV (hUW hy.2)⟩, rfl⟩
    · rintro _ ⟨i, _, rfl⟩ y hy
      exact hf i ⟨hy.1.1, hy.2⟩

theorem of_finite_polyhedral_cover {ι : Type*} [Finite ι] {f : E → F}
    (s : ι → Set E) (a : ι → E →ᴬ[ℝ] F) (hs : ∀ i, IsConvexPolyhedron (s i))
    (hf : ∀ i, Set.EqOn f (a i) (s i)) : IsLocallyPiecewiseAffineOn f (⋃ i, s i) :=
  of_locally_finite_polyhedral_cover s a hs Set.Subset.rfl (locallyFinite_of_finite _)
    (fun i _ hx => hf i hx.2)

theorem id (s : Set E) : IsLocallyPiecewiseAffineOn (_root_.id : E → E) s :=
  of_continuousAffineMap (ContinuousAffineMap.id ℝ E) s

theorem empty (f : E → F) : IsLocallyPiecewiseAffineOn f ∅ := by
  exact ⟨continuousOn_empty f, fun _ hx => hx.elim⟩

theorem singleton (f : E → F) (x : E) : IsLocallyPiecewiseAffineOn f {x} := by
  apply (of_continuousAffineMap (ContinuousAffineMap.const ℝ E (f x)) {x}).congr
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  rfl

theorem locality {f : E → F} {s : Set E}
    (h : ∀ x ∈ s, ∃ U, IsOpen U ∧ x ∈ U ∧ IsLocallyPiecewiseAffineOn f (s ∩ U)) :
    IsLocallyPiecewiseAffineOn f s := by
  refine ⟨continuousOn_of_locally_continuousOn ?_, fun x hx => ?_⟩
  · intro x hx
    obtain ⟨U, hU, hxU, hfU⟩ := h x hx
    exact ⟨U, hU, hxU, hfU.1⟩
  · obtain ⟨U, hU, hxU, hfU⟩ := h x hx
    obtain ⟨V, hV, hxV, A, hA, hpoly, hcover, heq⟩ := hfU.2 x ⟨hx, hxU⟩
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, A, hA, hpoly, ?_, ?_⟩
    · intro y hy
      exact hcover y ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩
    · intro p hp y hy
      exact heq p hp ⟨⟨⟨hy.1.1, hy.1.2.1⟩, hy.1.2.2⟩, hy.2⟩

theorem exists_finite_affine_maps {f : E → F} {s : Set E}
    (hf : IsLocallyPiecewiseAffineOn f s) {x : E} (hx : x ∈ s) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ A : Set (E →ᴬ[ℝ] F), A.Finite ∧
      ∀ y ∈ s ∩ U, ∃ a ∈ A, f y = a y := by
  obtain ⟨U, hU, hxU, A, hA, _, hcover, heq⟩ := hf.2 x hx
  refine ⟨U, hU, hxU, Prod.snd '' A, hA.image _, ?_⟩
  intro y hy
  obtain ⟨p, hp, hyp⟩ := hcover y hy
  exact ⟨p.2, Set.mem_image_of_mem _ hp, heq p hp ⟨hy, hyp⟩⟩

theorem comp {f : E → F} {g : F → G} {s : Set E} {t : Set F}
    (hg : IsLocallyPiecewiseAffineOn g t) (hf : IsLocallyPiecewiseAffineOn f s)
    (hmap : Set.MapsTo f s t) : IsLocallyPiecewiseAffineOn (g ∘ f) s := by
  refine ⟨hg.1.comp hf.1 hmap, fun x hx => ?_⟩
  obtain ⟨U, hU, hxU, A, hA, hpolyA, hcoverA, heqA⟩ := hf.2 x hx
  obtain ⟨V, hV, hfxV, B, hB, hpolyB, hcoverB, heqB⟩ := hg.2 (f x) (hmap hx)
  obtain ⟨W, hW, hxW, hWV⟩ := mem_nhdsWithin.mp
    ((hf.1 x hx).preimage_mem_nhdsWithin (hV.mem_nhds hfxV))
  let refinePiece : (Set E × (E →ᴬ[ℝ] F)) × (Set F × (F →ᴬ[ℝ] G)) →
      Set E × (E →ᴬ[ℝ] G) :=
    fun pq => (pq.1.1 ∩ pq.1.2 ⁻¹' pq.2.1, pq.2.2.comp pq.1.2)
  refine ⟨U ∩ W, hU.inter hW, ⟨hxU, hxW⟩, refinePiece '' (A ×ˢ B),
    (hA.prod hB).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact (hpolyA p hp).inter ((hpolyB q hq).preimage p.2)
  · intro y hy
    obtain ⟨p, hp, hyp⟩ := hcoverA y ⟨hy.1, hy.2.1⟩
    obtain ⟨q, hq, hyq⟩ := hcoverB (f y) ⟨hmap hy.1, hWV ⟨hy.2.2, hy.1⟩⟩
    refine ⟨refinePiece (p, q), ⟨(p, q), ⟨hp, hq⟩, rfl⟩, hyp, ?_⟩
    change p.2 y ∈ q.1
    rw [← heqA p hp ⟨⟨hy.1, hy.2.1⟩, hyp⟩]
    exact hyq
  · rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ y hy
    have hyA : f y = p.2 y := heqA p hp ⟨⟨hy.1.1, hy.1.2.1⟩, hy.2.1⟩
    have hyB : g (f y) = q.2 (f y) := heqB q hq
      ⟨⟨hmap hy.1.1, hWV ⟨hy.1.2.2, hy.1.1⟩⟩, hyA.symm ▸ hy.2.2⟩
    exact hyB.trans (congrArg q.2 hyA)

theorem comp_inter {f : E → F} {g : F → G} {s : Set E} {t : Set F}
    (hg : IsLocallyPiecewiseAffineOn g t) (hf : IsLocallyPiecewiseAffineOn f s) :
    IsLocallyPiecewiseAffineOn (g ∘ f) (s ∩ f ⁻¹' t) :=
  hg.comp (hf.mono Set.inter_subset_left) Set.inter_subset_right

end IsLocallyPiecewiseAffineOn

end DifferentialGeometry
