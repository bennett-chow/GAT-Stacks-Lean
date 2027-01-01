/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Homotopy.Lifting

/-! # Smooth inverse sheets over a captured simply connected domain -/
noncomputable section
open Set Function Filter Topology TopologicalSpace Manifold DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.Geometry.Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : Type*}
  [TopologicalSpace A] [TopologicalSpace B] {I : ModelWithCorners ℝ E A}
  {J : ModelWithCorners ℝ F B} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace A X] [ChartedSpace B Y] [T2Space X] [T2Space Y]

omit [T2Space X] in
/-- A proper local diffeomorphism onto a simply connected manifold has a
smooth inverse sheet through every prescribed point in its domain. -/
theorem exists_marked_section_of_proper_localDiffeomorph [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : Y → X} (hf : IsLocalDiffeomorph J I ∞ f)
    (hp : IsProperMap f) (y₀ : Y) :
    ∃ s : X → Y, IsLocalDiffeomorph I J ∞ s ∧ RightInverse s f ∧ s (f y₀) = y₀ := by
  have hcover : IsCoveringMap f := by
    intro x
    have he (y : Y) (_ : y ∈ f ⁻¹' {x}) :
        ∃ e : OpenPartialHomeomorph Y X, y ∈ e.source ∧ e = f := by
      obtain ⟨e, hy, he⟩ := hf.isLocalHomeomorph y
      exact ⟨e, hy, he.symm⟩
    exact hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
      ((hp.isCompact_preimage isCompact_singleton).finite
        (IsDiscrete.of_openPartialHomeomorph f subset_rfl he)) he
  obtain ⟨s, ⟨hs, hfs⟩, _⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) (f y₀) y₀ rfl
  have hr : RightInverse s f := fun x => congrFun hfs x
  refine ⟨s, ?_, hr, hs⟩
  intro x
  let e := (hf (s x)).localInverse
  have htarget : s x ∈ e.target := (hf (s x)).localInverse_mem_target
  have heq : (s : X → Y) =ᶠ[𝓝 x] e := by
    filter_upwards [s.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget)]
      with z hz
    exact ((hr z) ▸ (hf (s x)).localInverse_left_inv hz).symm
  apply IsLocalDiffeomorphAt.of_eventuallyEq heq
  have he := (hf (s x)).localInverse_isLocalDiffeomorphAt
  rwa [hr x] at he

/-- A local diffeomorphism on the preimage of a simply connected open target
in a compact core has a marked smooth inverse branch over the entire target,
if every captured preimage point is interior to that core. -/
theorem exists_marked_sheet_of_compact_capture {f : Y → X} (hf : Continuous f)
    (W : Opens X) [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    [CompactlyCoherentSpace W] {K : Set Y} (hK : IsCompact K)
    (hc : K ∩ f ⁻¹' (W : Set X) ⊆ interior K)
    (hd : IsLocalDiffeomorphOn J I ∞ f (K ∩ f ⁻¹' (W : Set X)))
    {p : Y} (hp : p ∈ K) (hpW : f p ∈ W) :
    ∃ s : W → Y, IsLocalDiffeomorph I J ∞ s ∧ (∀ w, s w ∈ K ∧ f (s w) = w.val) ∧
      s ⟨f p, hpW⟩ = p := by
  let U : Opens Y := ⟨interior K ∩ f ⁻¹' W, isOpen_interior.inter (W.isOpen.preimage hf)⟩
  let g (y : U) : W := ⟨f y, y.2.2⟩
  have hD : IsLocalDiffeomorph J I ∞ g := by
    intro y
    apply isLocalDiffeomorphAt_subtypeCodRestrict (f := fun y : U => f y) (fun y => y.2.2)
    exact (isLocalDiffeomorph_restrict_open U (fun z => hd ⟨z.val, interior_subset z.2.1, z.2.2⟩)) y
  have hg : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hD.contMDiff.continuous, fun Z hZ => ?_⟩
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' (g ⁻¹' Z) = K ∩ f ⁻¹' (Subtype.val '' Z) := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨interior_subset b.2.1, g b, hb, rfl⟩
      · rintro ⟨hy, w, hw, heq⟩
        have hfy : f y ∈ W := heq ▸ w.2
        let b : U := ⟨y, hc ⟨hy, hfy⟩, hfy⟩
        refine ⟨b, ?_, rfl⟩
        have hwb : g b = w := Subtype.ext heq.symm
        change g b ∈ Z
        rwa [hwb]
    rw [he]
    exact hK.inter_right ((hZ.image continuous_subtype_val).isClosed.preimage hf)
  let p₀ : U := ⟨p, hc ⟨hp, hpW⟩, hpW⟩
  obtain ⟨s, hs, hr, hsp⟩ := exists_marked_section_of_proper_localDiffeomorph hD hg p₀
  refine ⟨Subtype.val ∘ s, isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val U) hs,
    fun w => ⟨interior_subset (s w).2.1, congrArg Subtype.val (hr w)⟩, ?_⟩
  exact congrArg Subtype.val hsp

end RicciFlow.Geometry.Manifold
