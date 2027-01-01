/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.CommonSubsequence

/-! # Common uniform limits on countably many compact subsets -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus.Compactness

/-- One common subsequence for a countable family of equicontinuous bounded
restrictions to compact subsets. The ambient limit functions are continuous
on the specified subsets only; no regularity or PDE outside them is asserted. -/
theorem exists_common_uniform_limits_on_compacts
    {ι : Type*} [Countable ι] {X V : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, ProperSpace (V i)]
    (S : ∀ i, Set (X i)) (hS : ∀ i, IsCompact (S i))
    (f : ∀ i, ℕ → X i → V i)
    (hequi : ∀ i, Equicontinuous (fun n (x : S i) => f i n x))
    (hbound : ∀ i, ∀ x ∈ S i, ∃ C : ℝ, ∀ n, ‖f i n x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : ∀ i, X i → V i), StrictMono φ ∧
      ∀ i, ContinuousOn (g i) (S i) ∧
        TendstoUniformlyOn (fun n => f i (φ n)) (g i) atTop (S i) := by
  let (i : ι) : CompactSpace (S i) := isCompact_iff_compactSpace.mp (hS i)
  let F (i : ι) (n : ℕ) : C(S i, V i) :=
    ⟨fun x => f i n x, (hequi i).continuous n⟩
  obtain ⟨φ, g, hφ, hconv⟩ := exists_common_uniform_subsequence F hequi
    (fun i x => hbound i x x.property)
  let G (i : ι) : X i → V i := Function.extend Subtype.val (g i) (fun _ => 0)
  have heq (i : ι) : (fun x : S i => G i x) = g i := by
    funext x
    exact Subtype.val_injective.extend_apply (g i) (fun _ => 0) x
  refine ⟨φ, G, hφ, ?_⟩
  intro i
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : S i => G i x)
    rw [heq i]
    exact (g i).continuous
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    change TendstoUniformly (fun n (x : S i) => f i (φ n) x)
      (fun x : S i => G i x) atTop
    rw [heq i]
    exact hconv i

end RicciFlow.Analysis.Calculus.Compactness
