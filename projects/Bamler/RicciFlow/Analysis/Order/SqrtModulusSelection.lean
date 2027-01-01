/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Order.SqrtModulus
import RicciFlow.Analysis.Order.DensePointwiseConvergence
import RicciFlow.Topology.Sequences.CountableCoordinates
/-! # Pointwise selection under a one-sided square-root modulus -/
open Set Filter TopologicalSpace
open scoped Topology
namespace Real
/-- Pointwise bounded functions on an interval sharing a one-sided square-root
modulus have one strictly increasing subsequence converging at EVERY original point.
The actual limit retains the same modulus and has countably many discontinuities.
The interval may be empty, a singleton or unbounded; functions may be signed. -/
theorem exists_subseq_tendsto_of_sqrt_modulus
    {I : Set ℝ} (hI : OrdConnected I) (f : ℕ → I → ℝ)
    (hbounded : ∀ t, Bornology.IsBounded (range fun n => f n t))
    {H : ℝ} (hH : 0 ≤ H)
    (hmod : ∀ n, ∀ s t : I, s ≤ t → f n s ≤ f n t + Real.sqrt (H * ((t : ℝ) - s))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t, Tendsto (fun n => f (φ n) t) atTop (𝓝 (D t))) ∧
      (∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt (H * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable := by
  classical
  let : OrdConnected I := hI
  have hcompact := isCompact_pi_infinite (fun t : I => (hbounded t).isCompact_closure)
  obtain ⟨D,_,hcluster⟩ := hcompact.exists_mapClusterPt (u := f) (f := atTop)
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr
      (Filter.Eventually.of_forall (fun n t => subset_closure (mem_range_self n)))))
  have hDmod (s t : I) (hst : s ≤ t) :
      D s ≤ D t + Real.sqrt (H * ((t : ℝ) - s)) := by
    have hclosed : IsClosed {g : I → ℝ | g s ≤ g t + Real.sqrt (H * ((t : ℝ) - s))} :=
      isClosed_le (continuous_apply s) ((continuous_apply t).add continuous_const)
    exact hclosed.mem_of_mapClusterPt hcluster
      (Filter.Eventually.of_forall (fun n => hmod n s t hst))
  have hcount := countable_not_continuousAt_of_sqrt_modulus D hH hDmod
  obtain ⟨S,hS,hdense,hbot,htop⟩ := exists_countable_dense_bot_top I
  let T : Set I := S ∪ {t | ¬ ContinuousAt D t}
  have hT : T.Countable := hS.union hcount
  obtain ⟨φ,hφ,hlim⟩ := hcluster.exists_subseq_tendsto_on_countable hT
  refine ⟨φ,hφ,D,?_,hDmod,hcount⟩
  apply Filter.tendsto_pointwise_of_dense_of_order_modulus
    (fun n => f (φ n)) D (fun x => Real.sqrt (H * x))
    (by fun_prop) (by simp) (fun n => hmod (φ n))
    (hdense.mono subset_union_left)
    (fun t ht => Or.inl (hbot t ht)) (fun t ht => Or.inl (htop t ht))
    (fun t ht => Or.inr ht) hlim
end Real
