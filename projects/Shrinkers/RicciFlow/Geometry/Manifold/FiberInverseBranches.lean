/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.CompactFiber
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Algebra.BigOperators.Finprod

/-! # Canonical local inverse branches for a compactly supported fiber sum

The finite closed-support fiber supplies every nonzero weighted contribution in
nearby fibers. The inverse branches are those of the actual local diffeomorphism
hypothesis, with their source membership and inverse equations retained.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff BigOperators Topology

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  {n : WithTop ℕ∞} {A : Type*} [AddCommMonoid A] {w : M → A} {f : M → N}

/-- The actual full fiber sum agrees near every target with the finite sum of
canonical inverse branches from its closed-support fiber. No smoothness or sign
condition on the weight is needed for this representation. -/
theorem HasCompactSupport.eventuallyEq_finsum_fiber_inverseBranches
    (hwc : HasCompactSupport w) (hf : Continuous f)
    (hloc : IsLocalDiffeomorphOn I J n f (tsupport w)) (y : N) :
    ∃ hK : (tsupport w ∩ f ⁻¹' {y}).Finite,
      let _ := hK.fintype
      (∀ i : ↥(tsupport w ∩ f ⁻¹' {y}),
        y ∈ (hloc ⟨i, i.property.1⟩).localInverse.source ∧
          (hloc ⟨i, i.property.1⟩).localInverse y = i) ∧
      (fun z => ∑ᶠ x : f ⁻¹' {z}, w x) =ᶠ[𝓝 y]
        fun z => ∑ i : ↥(tsupport w ∩ f ⁻¹' {y}),
          w ((hloc ⟨i, i.property.1⟩).localInverse z) := by
  classical
  have hinj : ∀ x ∈ tsupport w,
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
    intro x hx
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc ⟨x, hx⟩
    refine ⟨Φ.source, Φ.open_source, hxΦ, ?_⟩
    intro u hu v hv heq
    apply Φ.toOpenPartialHomeomorph.injOn hu hv
    exact (hΦ hu).symm.trans (heq.trans (hΦ hv))
  let K := tsupport w ∩ f ⁻¹' {y}
  have hK : K.Finite := hwc.finite_inter_fiber_of_locally_injective hf hinj y
  let := hK.fintype
  obtain ⟨U, hU, hdisj⟩ := hK.t2_separation
  let hbranch (i : K) := hloc ⟨i, i.property.1⟩
  let L (i : K) := (hbranch i).localInverse
  let O := ⋃ i : K, (L i).target ∩ U i
  have hO : IsOpen O := isOpen_iUnion fun i => (L i).open_target.inter (hU i).2
  have hcover : K ⊆ O := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, (hbranch ⟨x, hx⟩).localInverse_mem_target,
      (hU x).1⟩
  obtain ⟨V, hV, hyV, hpre⟩ :=
    hwc.exists_open_preimage_subset_of_fiber_subset hf hO hcover
  let B (i : K) := (L i).source ∩ (L i) ⁻¹' U i
  have hB (i : K) : IsOpen (B i) :=
    (L i).toOpenPartialHomeomorph.isOpen_inter_preimage (hU i).2
  have hyB (i : K) : y ∈ B i := by
    have heq : f i = y := i.property.2
    have hleft := (hbranch i).localInverse_left_inv
      (hbranch i).localInverse_mem_target
    exact ⟨heq ▸ (hbranch i).localInverse_mem_source,
      by
        change L i y ∈ U i
        have hLi : L i (f i) = i := hleft
        rw [← heq, hLi]
        exact (hU i).1⟩
  let W := V ∩ ⋂ i : K, B i
  have hW : IsOpen W := hV.inter (isOpen_iInter_of_finite hB)
  have hyW : y ∈ W := ⟨hyV, mem_iInter.mpr hyB⟩
  refine ⟨hK, ?_, ?_⟩
  · intro i
    refine ⟨(hyB i).1, ?_⟩
    have heq : f i = y := i.property.2
    simpa only [heq] using (hbranch i).localInverse_left_inv
      (hbranch i).localInverse_mem_target
  · apply Filter.eventuallyEq_of_mem (hW.mem_nhds hyW)
    intro z hz
    have hzB (i : K) : z ∈ B i := mem_iInter.mp hz.2 i
    let b : K → f ⁻¹' {z} := fun i =>
      ⟨L i z, (hbranch i).localInverse_right_inv (hzB i).1⟩
    have hb : Function.Injective b := by
      intro i j hij
      by_contra hne
      have hd := hdisj i.property j.property (fun heq => hne (Subtype.ext heq))
      exact Set.disjoint_left.mp hd (hzB i).2
        (by
          have hval : L i z = L j z := congrArg Subtype.val hij
          rw [hval]
          exact (hzB j).2)
    have hs : Function.support (fun x : f ⁻¹' {z} => w x) ⊆
        (Finset.univ.image b : Set (f ⁻¹' {z})) := by
      intro x hx
      have hxz : f x = z := x.property
      have hxO := hpre ⟨subset_closure hx, (show f x ∈ V from hxz.symm ▸ hz.1)⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxO
      have hleft := (hbranch i).localInverse_left_inv hxi.1
      have hLi : L i (f x) = x := hleft
      have hbx : b i = x := Subtype.ext (by simpa only [hxz] using hLi)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hbx⟩
    change (∑ᶠ x : f ⁻¹' {z}, w x) = ∑ i : K, w (L i z)
    rw [finsum_eq_finsetSum_of_support_subset _ hs,
      Finset.sum_image (fun i _ j _ hij => hb hij)]
