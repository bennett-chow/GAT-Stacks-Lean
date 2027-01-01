/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Compactness.ArzelaAscoli

/-! # One uniform subsequence for a countable family of compact domains -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus.Compactness

/-- A countable family of equicontinuous, pointwise bounded sequences on compact
domains admits one common strictly increasing subsequence. Domains and proper
normed target spaces may depend on the family index, as for mixed jet orders. -/
theorem exists_common_uniform_subsequence
    {ι : Type*} [Countable ι] {X V : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, ProperSpace (V i)]
    (f : ∀ i, ℕ → C(X i, V i))
    (hequi : ∀ i, Equicontinuous (fun n => (f i n : X i → V i)))
    (hbound : ∀ i, ∀ x : X i, ∃ C : ℝ, ∀ n, ‖f i n x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : ∀ i, C(X i, V i)), StrictMono φ ∧
      ∀ i, TendstoUniformly (fun n => f i (φ n)) (g i) atTop := by
  let Q : ∀ i, Set C(X i, V i) := fun i => closure (range (f i))
  have hQ (i : ι) : IsCompact (Q i) :=
    DifferentialGeometry.CheegerGromovCompactness.arzelaAscoli_isCompact_closure
      (f i) (hequi i) (hbound i)
  let (i : ι) : CompactSpace (Q i) := isCompact_iff_compactSpace.mp (hQ i)
  let seq : ℕ → ∀ i, Q i := fun n i => ⟨f i n, subset_closure ⟨n, rfl⟩⟩
  obtain ⟨g, _, φ, hφ, hconv⟩ :=
    (isCompact_univ : IsCompact (univ : Set (∀ i, Q i))).tendsto_subseq
      (x := seq) (fun _ => mem_univ _)
  refine ⟨φ, fun i => (g i).val, hφ, ?_⟩
  intro i
  have hc : Tendsto (fun n => (seq (φ n) i).val) atTop (𝓝 (g i).val) :=
    (continuous_subtype_val.tendsto (g i)).comp ((tendsto_pi_nhds.mp hconv) i)
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hc

end RicciFlow.Analysis.Calculus.Compactness
