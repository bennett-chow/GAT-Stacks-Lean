import IndexTheory.DeRham.DeRhamCompactGluing
import IndexTheory.Geometry.CollarNeckPush
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-! # Extending an interior form with a smooth product-neck continuation -/
noncomputable section
open Classical Set Filter Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem neckPull_apply_eq_of_pullback {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ)) (Y × ℝ) k)
    (x : neckTarget c) (a : E [⋀^Fin k]→L[ℝ] ℝ)
    (hw : w (c.symm x) = a.compContinuousLinearMap
      (mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) c (c.symm x))) :
    neckPull c w x = a := by
  rw [neckPull_apply, hw]
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) c (c.symm x)
    (mfderiv 𝓘(ℝ, E) ((𝓡 3).prod 𝓘(ℝ)) c.symm (x : M) (v i))) = a v
  apply congrArg (fun z : Fin k → E => a z)
  funext i
  exact neck_mfderiv_comp_symm c x.property (v i)

/-- An interior form with a smooth continuation in a product neck extends to a compactly
supported ambient form. The extension retains the prescribed interior and neck values. -/
theorem exists_form_extending_productNeck {K : Set M} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hboundary : frontier K = range (fun y : Y => c (y,0)))
    {k : ℕ} (α : DifferentialForm 𝓘(ℝ, E) (⟨_root_.interior K,isOpen_interior⟩ : Opens M) k)
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ)) (Y × ℝ) k)
    (hw : ∀ q ∈ univ ×ˢ Ioo (-ε) 0,
      w q = (DeRham.extendByZero 𝓘(ℝ, E) α (c q)).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) c q)) :
    ∃ γ : DifferentialForm 𝓘(ℝ, E) M k, IsCompact (closure {x | γ x ≠ 0}) ∧
      (∀ x ∈ _root_.interior K, γ x = DeRham.extendByZero 𝓘(ℝ, E) α x) ∧
      (∀ q ∈ univ ×ˢ Ioo (-ε) ε, c q ∈ K →
        γ (c q) = (w q).compContinuousLinearMap
          (mfderiv 𝓘(ℝ, E) ((𝓡 3).prod 𝓘(ℝ)) c.symm (c q))) := by
  let U : Opens M := ⟨_root_.interior K,isOpen_interior⟩
  let d := DifferentialGeometry.Topology.PartialDiffeomorph.restrict c
    (univ ×ˢ Ioo (-ε) ε) (isOpen_univ.prod isOpen_Ioo)
  let V := neckTarget d
  have hds {q : Y × ℝ} (hq : q ∈ univ ×ˢ Ioo (-ε) ε) : q ∈ d.source :=
    ⟨hsrc hq,hq⟩
  have hcover : K ⊆ (U : Set M) ∪ V := by
    intro x hx
    by_cases hi : x ∈ _root_.interior K
    · exact Or.inl hi
    · have hf : x ∈ frontier K := ⟨subset_closure hx,hi⟩
      obtain ⟨y,rfl⟩ := hboundary ▸ hf
      exact Or.inr (d.toPartialEquiv.map_source (hds ⟨mem_univ y,by linarith,hε⟩))
  have hagree : ∀ x ∈ K, ∀ hU : x ∈ U, ∀ hV : x ∈ V,
      α ⟨x,hU⟩ = neckPull d w ⟨x,hV⟩ := by
    intro x hx hU hV
    let q := d.symm x
    have hq : q ∈ d.source := d.toPartialEquiv.map_target hV
    have hqt : q.2 ∈ Ioo (-ε) ε := hq.2.2
    have hcx : c q = x := d.toPartialEquiv.right_inv hV
    have hle : q.2 ≤ 0 := (hside q.1 q.2 hqt).mp (hcx.symm ▸ hx)
    have hlt : q.2 < 0 := by
      apply lt_of_le_of_ne hle
      intro he
      have hf : x ∈ frontier K := by
        rw [hboundary]
        exact ⟨q.1,(congrArg c (show (q.1,0) = q from Prod.ext rfl he.symm)).trans hcx⟩
      exact hf.2 hU
    have he : w q = (α ⟨x,hU⟩).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) d q) := by
      have hwq := hw q ⟨mem_univ _,hqt.1,hlt⟩
      rw [hcx,DeRham.extendByZero_of_mem 𝓘(ℝ,E) α hU] at hwq
      exact hwq
    exact (neckPull_apply_eq_of_pullback d w ⟨x,hV⟩ (α ⟨x,hU⟩) he).symm
  obtain ⟨γ,hγ,hγU,hγV⟩ :=
    DeRham.exists_form_eqOn_of_compact_cover 𝓘(ℝ,E) hK U V hcover α (neckPull d w) hagree
  refine ⟨γ,hγ,?_,?_⟩
  · intro x hx
    exact (hγU x (interior_subset hx) hx).trans
      (DeRham.extendByZero_of_mem 𝓘(ℝ,E) α hx).symm
  · intro q hq hqK
    have hV : c q ∈ V := d.toPartialEquiv.map_source (hds hq)
    rw [hγV (c q) hqK hV,neckPull_apply]
    have hi : d.symm (c q) = q := d.toPartialEquiv.left_inv (hds hq)
    rw [hi]
    rfl

end IndexTheory.Collar
end
