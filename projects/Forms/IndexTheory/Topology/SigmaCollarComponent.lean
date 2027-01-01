import DifferentialGeometry.Topology.Manifold.Sigma
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

/-! # Component charts of a disjoint-union collar -/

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
  [∀ i, IsManifold I ∞ (X i)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

private theorem isLocalDiffeomorph_sigmaCylinderInclusion (i : ι) :
    IsLocalDiffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (fun z : X i × ℝ => (Sigma.mk i z.1, z.2)) := by
  intro z
  obtain ⟨d, hd, he⟩ := Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) i z.1
  let D := Topology.PartialDiffeomorph.prod d
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).toPartialDiffeomorph
  refine ⟨D, ⟨hd, mem_univ _⟩, ?_⟩
  intro w hw
  exact Prod.ext (he hw.1) rfl

/-- Restrict a chart on a disjoint-union cylinder to one actual component.
The forward map, image, and inverse all retain the original chart and component.
Nonemptiness is used solely to totalize the inverse away from its target. -/
theorem exists_partialDiffeomorph_sigma_component
    (p : PartialDiffeomorph (I.prod 𝓘(ℝ)) J ((Σ i, X i) × ℝ) M ∞)
    (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
    (i : ι) [Nonempty (X i)] :
    ∃ q : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (X i × ℝ) M ∞,
      q.source = univ ×ˢ Ioi (0 : ℝ) ∧
      (∀ z : X i × ℝ, q z = p (Sigma.mk i z.1, z.2)) ∧
      q.target = {y | y ∈ p.target ∧ (p.symm y).1.1 = i} ∧
      ∀ y ∈ q.target, (Sigma.mk i (q.symm y).1, (q.symm y).2) = p.symm y := by
  classical
  let c : X i × ℝ → (Σ j, X j) × ℝ := fun z => (Sigma.mk i z.1, z.2)
  let f : X i × ℝ → M := p ∘ c
  let U : Set (X i × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hc : Function.Injective c := by
    intro z w h
    exact Prod.ext (sigma_mk_injective (congrArg Prod.fst h))
      (congrArg (fun a : (Σ j, X j) × ℝ => a.2) h)
  have hcs : ∀ z ∈ U, c z ∈ p.source := by
    intro z hz
    rw [hsource]
    exact ⟨mem_univ _, hz.2⟩
  have hf : IsLocalDiffeomorphOn (I.prod 𝓘(ℝ)) J ∞ f U := by
    intro z
    exact (isLocalDiffeomorph_sigmaCylinderInclusion (I := I) i z.val).comp J M
      (p.isLocalDiffeomorphAt _ _ ∞ (hcs z.val z.property))
  have hi : Set.InjOn f U := by
    intro z hz w hw h
    exact hc (p.toPartialEquiv.injOn (hcs z hz) (hcs w hw) h)
  have hn : U.Nonempty := ⟨(Classical.choice inferInstance, 1), mem_univ _, by norm_num⟩
  obtain ⟨q, hqsource, hqtarget, hq⟩ :=
    IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn hf
      (isOpen_univ.prod isOpen_Ioi) hn hi
  have htarget : q.target = {y | y ∈ p.target ∧ (p.symm y).1.1 = i} := by
    rw [hqtarget]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hs := hcs z hz
      refine ⟨p.map_source hs, ?_⟩
      change (p.symm (p (c z))).1.1 = i
      exact congrArg (fun a : (Σ j, X j) × ℝ => a.1.1) (p.left_inv hs)
    · rintro ⟨hy, hindex⟩
      generalize hzy : p.symm y = z
      obtain ⟨⟨j,x⟩,t⟩ := z
      rw [hzy] at hindex
      change j = i at hindex
      subst j
      have hz := p.map_target hy
      change p.symm y ∈ p.source at hz
      rw [hzy, hsource] at hz
      refine ⟨(x,t), ?_, ?_⟩
      · exact hz
      · change p (Sigma.mk i x,t) = y
        rw [← hzy]
        exact p.right_inv hy
  refine ⟨q, hqsource, fun z => congrFun hq z, htarget, ?_⟩
  intro y hy
  have hqy := q.map_target hy
  rw [hqsource] at hqy
  have hval : p (c (q.symm y)) = y := by
    rw [← show q (q.symm y) = p (c (q.symm y)) from congrFun hq _]
    exact q.right_inv hy
  exact (p.left_inv (hcs (q.symm y) hqy)).symm.trans (congrArg p.symm hval)

end IndexTheory
