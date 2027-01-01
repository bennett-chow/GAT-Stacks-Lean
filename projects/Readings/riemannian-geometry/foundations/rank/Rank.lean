import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import DifferentialGeometry.Topology.Manifold.Submersion
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-!
# Full rank and one-sided local inverses

Foundations of Riemannian Geometry. Lean 4.35.0-rc3.
DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

The open neighborhoods in the conclusions specify where the inverse identities
are required. The right inverse passes through the prescribed source point.
-/

noncomputable section
open Set Function Filter Manifold
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Topology.Manifold

namespace FullRank

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {p : M}

section Charts

variable [I.Boundaryless]

theorem chart_lift {c : OpenPartialHomeomorph M H}
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M)
    {W : Set N} (hW : IsOpen W) {y : N} (hy : y ∈ W)
    {L : N → E} (hL : ContMDiffOn J 𝓘(ℝ, E) ∞ L W)
    (ht : L y ∈ (c.extend I).target) :
    ∃ V : Set N, IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧ MapsTo L V (c.extend I).target ∧
      ContMDiffOn J I ∞ ((c.extend I).symm ∘ L) V := by
  have ho : IsOpen (c.extend I).target := by
    rw [OpenPartialHomeomorph.extend_target, I.range_eq_univ, inter_univ]
    exact c.open_target.preimage I.toHomeomorph.symm.continuous
  have hi : ContMDiffOn 𝓘(ℝ, E) I ∞ (c.extend I).symm (c.extend I).target := by
    convert contMDiffOn_extend_symm hc using 1
    rw [OpenPartialHomeomorph.extend_target, I.image_eq]
  refine ⟨W ∩ L ⁻¹' (c.extend I).target, hL.continuousOn.isOpen_inter_preimage hW ho,
    ⟨hy, ht⟩, inter_subset_left, fun _ hz => hz.2, ?_⟩
  exact hi.comp (hL.mono inter_subset_left) (fun _ hz => hz.2)

theorem local_left (h : IsImmersionAt I J ∞ f p) :
    ∃ g : N → M, (∃ V : Set N, IsOpen V ∧ f p ∈ V ∧ ContMDiffOn J I ∞ g V) ∧
      ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ LeftInvOn g f U := by
  let c := h.domChart.extend I
  let d := h.codChart.extend J
  let P : F → E := fun w => (h.equiv.symm w).1
  let L := P ∘ d
  have hp : ContDiff ℝ ∞ P := contDiff_fst.comp h.equiv.symm.contDiff
  have hl : ContMDiffOn J 𝓘(ℝ, E) ∞ L h.codChart.source :=
    hp.contMDiff.comp_contMDiffOn
      (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas)
  have he : ∀ x ∈ c.source, L (f x) = c x := by
    intro x hx
    have hw := h.writtenInCharts (c.map_source hx)
    change d (f (c.symm (c x))) = h.equiv (c x, 0) at hw
    rw [c.left_inv hx] at hw
    change (h.equiv.symm (d (f x))).1 = c x
    rw [hw, ContinuousLinearEquiv.symm_apply_apply]
  have hx : p ∈ c.source := by
    simpa only [c, OpenPartialHomeomorph.extend_source] using h.mem_domChart_source
  have ht : L (f p) ∈ c.target := (he p hx).symm ▸ c.map_source hx
  obtain ⟨V, ho, hv, _, _, hs⟩ := chart_lift h.domChart_mem_maximalAtlas
    h.codChart.open_source h.mem_codChart_source hl ht
  refine ⟨c.symm ∘ L, ⟨V, ho, hv, hs⟩, c.source, ?_, hx, ?_⟩
  · simpa only [c, OpenPartialHomeomorph.extend_source] using h.domChart.open_source
  intro x hm
  change c.symm (L (f x)) = x
  rw [he x hm, c.left_inv hm]

theorem local_injective (h : IsImmersionAt I J ∞ f p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ InjOn f U := by
  obtain ⟨_, _, U, hU, hp, hg⟩ := local_left h
  exact ⟨U, hU, hp, hg.injOn⟩

theorem local_section (h : IsSubmersionAt I J ∞ f p) :
    ∃ s : N → M, s (f p) = p ∧ ∃ V : Set N, IsOpen V ∧ f p ∈ V ∧
      ContMDiffOn J I ∞ s V ∧ RightInvOn s f V := by
  let c := h.domChart.extend I
  let d := h.codChart.extend J
  let a := h.equiv (c p)
  let P : F → E := fun w => h.equiv.symm (w, a.2)
  let L := P ∘ d
  have hp : ContDiff ℝ ∞ P :=
    h.equiv.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hl : ContMDiffOn J 𝓘(ℝ, E) ∞ L h.codChart.source :=
    hp.contMDiff.comp_contMDiffOn
      (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas)
  have hx : p ∈ c.source := by
    simpa only [c, OpenPartialHomeomorph.extend_source] using h.mem_domChart_source
  have he : L (f p) = c p := by
    have hw := h.writtenInCharts (c.map_source hx)
    change d (f (c.symm (c p))) = a.1 at hw
    rw [c.left_inv hx] at hw
    change h.equiv.symm (d (f p), a.2) = c p
    rw [hw]
    exact h.equiv.symm_apply_apply (c p)
  have ht : L (f p) ∈ c.target := he.symm ▸ c.map_source hx
  obtain ⟨V, ho, hv, hvd, hm, hs⟩ := chart_lift h.domChart_mem_maximalAtlas
    h.codChart.open_source h.mem_codChart_source hl ht
  refine ⟨c.symm ∘ L, ?_, V, ho, hv, hs, ?_⟩
  · rw [Function.comp_apply, he, c.left_inv hx]
  intro y hy
  have hw := h.writtenInCharts (hm hy)
  change d (f (c.symm (L y))) = (h.equiv (h.equiv.symm (d y, a.2))).1 at hw
  rw [ContinuousLinearEquiv.apply_symm_apply] at hw
  have h1 : c.symm (L y) ∈ h.domChart.source := by
    simpa only [c, OpenPartialHomeomorph.extend_source] using c.map_target (hm hy)
  have h2 : f (c.symm (L y)) ∈ h.codChart.source := h.source_subset_preimage_source h1
  have h3 : f (c.symm (L y)) ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.extend_source] using h2
  have h4 : y ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.extend_source] using hvd hy
  exact d.injOn h3 h4 hw

theorem image_mem (h : IsSubmersionAt I J ∞ f p) {U : Set M} (hU : U ∈ 𝓝 p) :
    f '' U ∈ 𝓝 (f p) := by
  obtain ⟨s, he, V, ho, hp, hs, hr⟩ := local_section h
  have hv := ho.mem_nhds hp
  have hc : ContinuousAt s (f p) := (hs.contMDiffAt hv).continuousAt
  have hm : U ∈ 𝓝 (s (f p)) := by rwa [he]
  filter_upwards [hv, hc.preimage_mem_nhds hm] with y hy hy'
  exact ⟨s y, hy', hr hy⟩

theorem open_map (h : IsSubmersion I J ∞ f) : IsOpenMap f := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact image_mem (h.isSubmersionAt x) (hU.mem_nhds hx)

end Charts

section Criteria

variable [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem immersion_at_iff (hf : ContMDiff I J ∞ f) (p : M) :
    IsImmersionAt I J ∞ f p ↔ Injective (mfderiv I J f p) :=
  ⟨fun h => h.mfderiv_injective (by simp),
    isImmersionAt_of_injective_mfderiv (by simp) hf p⟩

theorem immersion_iff (hf : ContMDiff I J ∞ f) :
    IsImmersion I J ∞ f ↔ ∀ p, Injective (mfderiv I J f p) :=
  ⟨fun h => h.mfderiv_injective (by simp), isImmersion_of_injective_mfderiv (by simp) hf⟩

theorem submersion_at_iff (hf : ContMDiff I J ∞ f) (p : M) :
    IsSubmersionAt I J ∞ f p ↔ Surjective (mfderiv I J f p) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact isSubmersionAt_iff_surjective_mfderiv f hf p

theorem submersion_iff (hf : ContMDiff I J ∞ f) :
    IsSubmersion I J ∞ f ↔ ∀ p, Surjective (mfderiv I J f p) :=
  isSubmersion_iff_surjective_mfderiv f hf

end Criteria


section Reverses

theorem injective_of_left {g : N → M} (hf : MDifferentiableAt I J f p)
    (hg : MDifferentiableAt J I g (f p)) (he : g ∘ f =ᶠ[𝓝 p] id) :
    Injective (mfderiv I J f p) := by
  have h := he.mfderiv_eq (I := I) (I' := I)
  rw [mfderiv_comp p hg hf, mfderiv_id] at h
  exact (ContinuousLinearMap.leftInverse_of_comp h).injective

theorem surjective_of_section {s : N → M} (hf : MDifferentiableAt I J f p)
    (hs : MDifferentiableAt J I s (f p)) (hp : s (f p) = p)
    (he : f ∘ s =ᶠ[𝓝 (f p)] id) : Surjective (mfderiv I J f p) := by
  have ht : MDifferentiableAt I J f (s (f p)) := by rwa [hp]
  have h := he.mfderiv_eq (I := J) (I' := J)
  rw [mfderiv_comp (f p) ht hs, hp, mfderiv_id] at h
  exact (ContinuousLinearMap.rightInverse_of_comp h).surjective

theorem dimension_source [FiniteDimensional ℝ F]
    (hi : Injective (mfderiv I J f p)) :
    Module.finrank ℝ E ≤ Module.finrank ℝ F := by
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv I J f p : E →L[ℝ] F).toLinearMap) hi

theorem dimension_target [FiniteDimensional ℝ E]
    (hs : Surjective (mfderiv I J f p)) :
    Module.finrank ℝ F ≤ Module.finrank ℝ E := by
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (mfderiv I J f p : E →L[ℝ] F).toLinearMap) hs

end Reverses


section OneSided

variable [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem left_iff (hf : ContMDiff I J ∞ f) (p : M) :
    Injective (mfderiv I J f p) ↔
      ∃ g : N → M, (∃ V : Set N, IsOpen V ∧ f p ∈ V ∧ ContMDiffOn J I ∞ g V) ∧
        ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ LeftInvOn g f U := by
  refine ⟨fun hi => local_left ((immersion_at_iff hf p).mpr hi), ?_⟩
  rintro ⟨g, ⟨V, hv, hy, hg⟩, U, hu, hx, hi⟩
  apply injective_of_left (hf.mdifferentiable (by simp) p)
    ((hg.contMDiffAt (hv.mem_nhds hy)).mdifferentiableAt (by simp))
  exact Filter.eventuallyEq_of_mem (hu.mem_nhds hx) (fun _ hx' => hi hx')

theorem right_iff (hf : ContMDiff I J ∞ f) (p : M) :
    Surjective (mfderiv I J f p) ↔
      ∃ s : N → M, s (f p) = p ∧ ∃ V : Set N, IsOpen V ∧ f p ∈ V ∧
        ContMDiffOn J I ∞ s V ∧ RightInvOn s f V := by
  refine ⟨fun hs => local_section ((submersion_at_iff hf p).mpr hs), ?_⟩
  rintro ⟨s, hp, V, hv, hy, hs, hr⟩
  apply surjective_of_section (hf.mdifferentiable (by simp) p)
    ((hs.contMDiffAt (hv.mem_nhds hy)).mdifferentiableAt (by simp)) hp
  exact Filter.eventuallyEq_of_mem (hv.mem_nhds hy) (fun _ hy' => hr hy')

end OneSided

section Block

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem vertical_zero (L : U × V →ₗ[ℝ] U × W)
    (hfirst : ∀ z, (L z).1 = z.1)
    (hrank : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ U)
    (v : V) : L (0, v) = 0 := by
  let A : LinearMap.range L →ₗ[ℝ] U :=
    (LinearMap.fst ℝ U W).comp (LinearMap.range L).subtype
  have hs : Surjective A := by
    intro u
    exact ⟨⟨L (u, 0), (u, 0), rfl⟩, hfirst (u, 0)⟩
  have hi : Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hs
  let w : LinearMap.range L := ⟨L (0, v), (0, v), rfl⟩
  have hw : w = 0 := hi (by rw [map_zero]; exact hfirst (0, v))
  exact congrArg Subtype.val hw

theorem horizontal_only (L : U × V →ₗ[ℝ] U × W)
    (hfirst : ∀ z, (L z).1 = z.1)
    (hrank : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ U)
    (u : U) (v : V) : L (u, v) = L (u, 0) := by
  rw [show (u, v) = (u, (0 : V)) + (0, v) by simp, map_add,
    vertical_zero L hfirst hrank, add_zero]

end Block

end FullRank
