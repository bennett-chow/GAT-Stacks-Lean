import IndexTheory.Index.HermitianLocalZeroTransport
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.HermitianFiniteZeroCover
open Bundle Filter Set MeasureTheory
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionL2Overlap HermitianLocalZeroTransport
open scoped Manifold ContDiff Topology
variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [CompactSpace M] [SecondCountableTopology F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A finite cover by actual smaller chart subsets detects zero in the original completion.
Only a finite family of AE exceptional sets is joined. -/
theorem eq_zero_of_finite_subdomain_cover {J : Type*} [Fintype J]
    (S : J → Set M) (b : J → M) (hS : ∀ j, MeasurableSet (S j))
    (hbase : ∀ j, S j ⊆ (trivializationAt F V (b j)).baseSet)
    (hcover : ∀ x, ∃ j, x ∈ S j)
    (u : L2Space (F := F) (V := V) I μ)
    (hzero : ∀ j, (localL2 I μ (b j) u : M → F) =ᵐ[μ.restrict (S j)] 0) : u = 0 := by
  apply eq_zero_of_localL2_eq_zero I μ u
  intro d
  have hdmeas := (trivializationAt F V d).open_baseSet.measurableSet
  have hparts (j : J) : (localL2 I μ d u : M → F)
      =ᵐ[μ.restrict (S j ∩ (trivializationAt F V d).baseSet)] 0 :=
    localL2_ae_zero_on_overlap I μ (b j) d
      (fun _ hx => ⟨hbase j hx.1, hx.2⟩) u
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hzero j))
  have hall : ∀ᵐ x ∂μ, ∀ j, x ∈ S j ∩ (trivializationAt F V d).baseSet →
      localL2 I μ d u x = 0 :=
    ae_all_iff.mpr (fun j => (ae_restrict_iff' ((hS j).inter hdmeas)).mp (hparts j))
  have hon : (localL2 I μ d u : M → F)
      =ᵐ[μ.restrict (trivializationAt F V d).baseSet] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hdmeas]
    filter_upwards [hall] with x hx
    intro hxd
    obtain ⟨j, hxj⟩ := hcover x
    exact hx j ⟨hxj, hxd⟩
  apply Lp.ext
  exact Filter.EventuallyEq.trans
    (ae_of_ae_restrict_of_ae_restrict_compl (trivializationAt F V d).baseSet hon
      (localL2_ae_zero_off_baseSet I μ d u)) (Lp.coeFn_zero F 2 μ).symm

/-- Compactness reduces actual local zero neighborhoods of the SAME L2 section
to the finite-subdomain producer. No UCP or connected propagation is assumed or proved. -/
theorem eq_zero_of_local_zero_neighborhoods
    (u : L2Space (F := F) (V := V) I μ)
    (hlocal : ∀ p : M, ∃ b : M, ∃ S : Set M, IsOpen S ∧ p ∈ S ∧
      S ⊆ (trivializationAt F V b).baseSet ∧
      (localL2 I μ b u : M → F) =ᵐ[μ.restrict S] 0) : u = 0 := by
  classical
  choose b S hS hp hb hz using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover S hS
    (by intro p _; exact mem_iUnion.mpr ⟨p, hp p⟩)
  have hcover : ∀ x : M, ∃ j : {p // p ∈ t}, x ∈ S j := by
    intro x
    obtain ⟨p, hp'⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hpt, hxp⟩ := mem_iUnion.mp hp'
    exact ⟨⟨p, hpt⟩, hxp⟩
  exact eq_zero_of_finite_subdomain_cover I μ (fun j : {p // p ∈ t} => S j)
    (fun j => b j) (fun j => (hS j).measurableSet) (fun j => hb j) hcover u (fun j => hz j)
end IndexTheory.Index.HermitianFiniteZeroCover
