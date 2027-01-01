import Continuation.DeterminantCurvature.Curvature.Frame

/-! # Original smooth section through a prescribed fiber point -/

noncomputable section
open Bundle Filter FiberBundle
open scoped Manifold ContDiff Topology

section SectionConstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem ContMDiffSection.finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^n⟮I; F, V⟯) (x : M) :
    (∑ i ∈ s, f i : Cₛ^n⟮I; F, V⟯) x = ∑ i ∈ s, f i x := by
  change (ContMDiffSection.coeAddHom I F (↑n) V (∑ i ∈ s, f i)) x = _
  rw [map_sum]; simp [ContMDiffSection.coeAddHom_apply, Finset.sum_apply]

theorem ContMDiffSection.exists_eq_at
    [IsManifold I ∞ M] [T2Space M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle n F V I]
    (p : M) (v : V p) : ∃ (σ : Cₛ^n⟮I; F, V⟯), σ p = v := by
  let e := trivializationAt F V p
  let b := Module.finBasis ℝ F
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt F V p
  have hframe := e.isLocalFrameOn_localFrame_baseSet I (↑n) b
  obtain ⟨s', hs'⟩ := hframe.exists_contMDiffSection_eqOn_nhd e.open_baseSet he
  refine ⟨∑ i, ((hframe.toBasisAt he).repr v i) • s' i, ?_⟩
  rw [ContMDiffSection.finset_sum_apply]
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply]
  simp_rw [hs'.self_of_nhds, ← hframe.toBasisAt_coe he]
  exact (hframe.toBasisAt he).sum_repr v

end SectionConstruction
