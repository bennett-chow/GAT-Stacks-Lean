import DifferentialGeometry.Topology.Manifold.Sigma
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # Assembling smooth component charts on an actual exterior collar -/

noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

variable {ι E H F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [Nonempty (Σ i, X i)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] {K : Set M}

/-- Compatible smooth charts of the individual components of one actual
closed collar assemble to a single smooth chart on its positive cylinder.
The target is the union of the original targets and the inverse retains the
original collar point and height. No finiteness or compactness is required. -/
theorem exists_partialDiffeomorph_sigma_collar
    (e : ((Σ i, X i) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (q : ∀ i, PartialDiffeomorph (I.prod 𝓘(ℝ)) J (X i × ℝ) M ∞)
    (hsource : ∀ i, (q i).source = univ ×ˢ Ioi (0 : ℝ))
    (hq : ∀ i (z : X i) (t : ℝ) (ht : 0 < t),
      q i (z,t) = (e (Sigma.mk i z,⟨t,ht.le⟩) : M)) :
    ∃ p : PartialDiffeomorph (I.prod 𝓘(ℝ)) J ((Σ i, X i) × ℝ) M ∞,
      p.source = univ ×ˢ Ioi (0 : ℝ) ∧
      (∀ (i : ι) (z : X i) (t : ℝ), p (Sigma.mk i z,t) = q i (z,t)) ∧
      p.target = ⋃ i, (q i).target ∧
      ∀ (z : Σ i, X i) (t : ℝ) (ht : 0 < t),
        p.symm (e (z,⟨t,ht.le⟩) : M) = (z,t) := by
  classical
  let f : (Σ i, X i) × ℝ → M := fun z => q z.1.1 (z.1.2,z.2)
  let U : Set ((Σ i, X i) × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hf : IsLocalDiffeomorphOn (I.prod 𝓘(ℝ)) J ∞ f U := by
    rintro ⟨⟨⟨i,x⟩,t⟩,ht⟩
    let c : X i × ℝ → (Σ j, X j) × ℝ := fun z => (Sigma.mk i z.1,z.2)
    have hc : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ c (x,t) := by
      obtain ⟨d, hd, he⟩ := Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) i x
      let D := Topology.PartialDiffeomorph.prod d
        (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).toPartialDiffeomorph
      refine ⟨D, ⟨hd, mem_univ _⟩, ?_⟩
      intro w hw
      exact Prod.ext (he hw.1) rfl
    have hqi : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ)) J ∞ (f ∘ c) (x,t) :=
      (q i).isLocalDiffeomorphAt _ _ ∞ (by rw [hsource]; exact ht)
    exact isLocalDiffeomorphAt_of_comp (f := c) (g := f) (x := (x,t)) hqi hc
  have hi : Set.InjOn f U := by
    rintro ⟨⟨i,x⟩,t⟩ ht ⟨⟨j,y⟩,s⟩ hs h
    have ht' : 0 < t := ht.2
    have hs' : 0 < s := hs.2
    have he : e (Sigma.mk i x,⟨t,ht'.le⟩) = e (Sigma.mk j y,⟨s,hs'.le⟩) := by
      apply Subtype.ext
      exact (hq i x t ht').symm.trans (h.trans (hq j y s hs'))
    have hxy := e.injective he
    exact Prod.ext (congrArg (fun a : (Σ k, X k) × Ici (0 : ℝ) => a.1) hxy)
      (congrArg (fun a : (Σ k, X k) × Ici (0 : ℝ) => a.2.val) hxy)
  have hn : U.Nonempty := ⟨(Classical.choice inferInstance,1), mem_univ _, by norm_num⟩
  obtain ⟨p, hpS, hpT, hp⟩ :=
    IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn hf
      (isOpen_univ.prod isOpen_Ioi) hn hi
  have htarget : p.target = ⋃ i, (q i).target := by
    rw [hpT]
    ext y
    constructor
    · rintro ⟨⟨⟨i,x⟩,t⟩, ht, rfl⟩
      exact mem_iUnion.mpr ⟨i, (q i).map_source (by rw [hsource]; exact ht)⟩
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      let z := (q i).symm y
      have hz : z ∈ (q i).source := (q i).map_target hi
      rw [hsource] at hz
      refine ⟨(Sigma.mk i z.1,z.2),hz,?_⟩
      exact (q i).right_inv hi
  refine ⟨p,hpS,fun i z t => congrFun hp (Sigma.mk i z,t),htarget,?_⟩
  rintro ⟨i,z⟩ t ht
  have hs : (Sigma.mk i z,t) ∈ p.source := by
    rw [hpS]
    exact ⟨mem_univ _,ht⟩
  have hv : p (Sigma.mk i z,t) = (e (Sigma.mk i z,⟨t,ht.le⟩) : M) :=
    (congrFun hp (Sigma.mk i z,t)).trans (hq i z t ht)
  exact (congrArg p.symm hv).symm.trans (p.left_inv hs)

end IndexTheory
