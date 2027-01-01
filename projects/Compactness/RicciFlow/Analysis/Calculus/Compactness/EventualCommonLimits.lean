/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.CommonLimitsOnCompacts

/-! # One common compactness subsequence with domain-dependent finite prefixes -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus.Compactness

/-- Countably many compact restrictions may become equicontinuous and bounded
after different finite prefixes. A single subsequence of the original sequence
still converges uniformly on every restriction. -/
theorem exists_common_uniform_limits_of_eventual_bounds
    {ι : Type*} [Countable ι] {X V : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, ProperSpace (V i)]
    (S : ∀ i, Set (X i)) (hS : ∀ i, IsCompact (S i))
    (f : ∀ i, ℕ → X i → V i)
    (hequi : ∀ i, ∃ N : ℕ,
      Equicontinuous (fun n (x : S i) => f i (N + n) x))
    (hbound : ∀ i, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ S i, ‖f i n x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : ∀ i, X i → V i), StrictMono φ ∧
      ∀ i, ContinuousOn (g i) (S i) ∧
        TendstoUniformlyOn (fun n => f i (φ n)) (g i) atTop (S i) := by
  classical
  have htail (i : ι) : ∃ (N : ℕ) (C : ℝ),
      Equicontinuous (fun n (x : S i) => f i (N + n) x) ∧
      ∀ n, ∀ x ∈ S i, ‖f i (N + n) x‖ ≤ C := by
    obtain ⟨N, hN⟩ := hequi i
    obtain ⟨C, hC⟩ := hbound i
    obtain ⟨N', hN'⟩ := eventually_atTop.mp hC
    refine ⟨N + N', C, ?_, ?_⟩
    · simpa only [Function.comp_def, Nat.add_assoc] using hN.comp (fun n => N' + n)
    · intro n x hx
      exact hN' (N + N' + n) (by omega) x hx
  choose N C hN hC using htail
  let F (i : ι) (n : ℕ) := f i (N i + (n - N i))
  have hequiF (i : ι) : Equicontinuous (fun n (x : S i) => F i n x) :=
    (hN i).comp (fun n => n - N i)
  obtain ⟨φ, g, hφ, hg⟩ := exists_common_uniform_limits_on_compacts S hS F hequiF
    (fun i x hx => ⟨C i, fun n => hC i (n - N i) x hx⟩)
  refine ⟨φ, g, hφ, ?_⟩
  intro i
  refine ⟨(hg i).1, (hg i).2.congr ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (N i))] with n hn
  intro x hx
  change f i (N i + (φ n - N i)) x = f i (φ n) x
  rw [Nat.add_sub_of_le hn]

end RicciFlow.Analysis.Calculus.Compactness
