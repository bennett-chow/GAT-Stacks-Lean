/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.C1ChartSmoothing

/-! # Finite chart smoothing with preserved target-chart conditions

The compact chart pieces and their target charts are fixed before the induction.
A single open condition on the graph records all their image constraints. Each
local replacement preserves this condition and every previously smooth point.
Thus successive replacements smooth the entire finite union.
-/

noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
namespace Diffeomorph
variable {E P Q H G M N ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ P H} {J : ModelWithCorners ℝ Q G}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [Finite ι]

/-- Smooth the actual C1 diffeomorphism on finitely many compact chart pieces,
retaining all previously smooth points and a prescribed open graph relation. -/
theorem exists_C1_smoothing_on_finite_chart_pieces
    (f : M ≃ₘ^1⟮I, J⟯ N)
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (d : ι → PartialDiffeomorph J 𝓘(ℝ, E) N E ∞)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, K i ⊆ (c i).source)
    (hKd : ∀ i, MapsTo f (K i) (d i).source) {W : Set (M × N)} (hW : IsOpen W)
    (hgraph : ∀ x, (x, f x) ∈ W) :
    ∃ g : M ≃ₘ^1⟮I, J⟯ N,
      (∀ i, ∀ x ∈ K i, ContMDiffAt I J ∞ g x) ∧
      (∀ x, ContMDiffAt I J ∞ f x → ContMDiffAt I J ∞ g x) ∧
      ∀ x, (x, g x) ∈ W := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let V : Set (M × N) := W ∩ ⋂ i, (K i)ᶜ ×ˢ univ ∪ univ ×ˢ (d i).source
  have hV : IsOpen V := hW.inter (isOpen_iInter_of_finite fun i =>
    ((hK i).isClosed.isOpen_compl.prod isOpen_univ).union
      (isOpen_univ.prod (d i).open_source))
  have hVmem (x : M) (y : N) : (x, y) ∈ V ↔
      (x, y) ∈ W ∧ ∀ i, x ∈ K i → y ∈ (d i).source := by
    simp only [V, mem_inter_iff, mem_iInter, mem_union, mem_prod, mem_compl_iff,
      mem_univ, and_true, true_and, ← imp_iff_not_or]
  have hfV (x : M) : (x, f x) ∈ V :=
    (hVmem x (f x)).mpr ⟨hgraph x, fun i hx => hKd i hx⟩
  have haux (s : Finset ι) : ∃ g : M ≃ₘ^1⟮I, J⟯ N,
      (∀ i ∈ s, ∀ x ∈ K i, ContMDiffAt I J ∞ g x) ∧
      (∀ x, ContMDiffAt I J ∞ f x → ContMDiffAt I J ∞ g x) ∧
      ∀ x, (x, g x) ∈ V := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, by simp, fun _ hx => hx, hfV⟩
    | @insert i s his ih =>
      obtain ⟨g, hg, hpres, hgv⟩ := ih
      have hmaps : MapsTo g (K i) (d i).source :=
        fun x hx => ((hVmem x (g x)).mp (hgv x)).2 i hx
      obtain ⟨g', hnew, hkeep, hgv'⟩ :=
        g.exists_C1_smoothing_in_charts (c i) (d i) (hK i) (hKc i) hmaps hV hgv
      refine ⟨g', ?_, fun x hx => hkeep x (hpres x hx), hgv'⟩
      intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hnew x hx
      · exact hkeep x (hg j hj x hx)
  obtain ⟨g, hg, hkeep, hgv⟩ := haux Finset.univ
  exact ⟨g, fun i => hg i (Finset.mem_univ i), hkeep,
    fun x => ((hVmem x (g x)).mp (hgv x)).1⟩

end Diffeomorph
