/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.Set.UnionLift

/-!
# Gluing smooth families on arbitrary joint open domains

Compatible representatives on joint open patches define a family on their
union. A zero extension supplies a total function for ordinary derivatives;
regularity is asserted only on the open union. No smoothness across its
boundary is implied. The parameter remains merely topological, and finite
orders, empty unions and arbitrary index types are permitted.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Set

/-- Compatible local families on arbitrary joint open patches have a common
representative on their union, with every actual spatial jet preserved.
At the requested finite or infinite regularity order, slice smoothness and
joint continuity of the supplied jets descend to that same representative.
The chosen total function is zero outside the union; no boundary regularity
of this extension is asserted. -/
theorem exists_contDiffOn_gluing {𝕜 P E F ι : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {S : ι → Set (P × E)} {f : ι → P → E → F} {N : ℕ∞}
    (hS : ∀ i, IsOpen (S i))
    (hf : ∀ i j q, q ∈ S i → q ∈ S j → f i q.1 q.2 = f j q.1 q.2)
    (hs : ∀ i q, q ∈ S i → ContDiffAt 𝕜 N (f i q.1) q.2)
    (hj : ∀ i (n : ℕ), (n : ℕ∞) ≤ N →
      ContinuousOn (fun q : P × E => iteratedFDeriv 𝕜 n (f i q.1) q.2) (S i)) :
    ∃ g : P → E → F,
      (∀ i q, q ∈ S i → g q.1 q.2 = f i q.1 q.2) ∧
      (∀ q : P × E, q ∉ ⋃ i, S i → g q.1 q.2 = 0) ∧
      (∀ n i q, q ∈ S i →
        iteratedFDeriv 𝕜 n (g q.1) q.2 = iteratedFDeriv 𝕜 n (f i q.1) q.2) ∧
      (∀ p, ContDiffOn 𝕜 N (g p) {x | (p, x) ∈ ⋃ i, S i}) ∧
      (∀ n : ℕ, (n : ℕ∞) ≤ N →
        ContinuousOn (fun q : P × E => iteratedFDeriv 𝕜 n (g q.1) q.2) (⋃ i, S i)) := by
  let T : Set (P × E) := ⋃ i, S i
  let g₀ : T → F := iUnionLift S (fun i q => f i q.1.1 q.1.2) hf T Subset.rfl
  let g : P → E → F := fun p x =>
    Function.extend (Subtype.val : T → P × E) g₀ (fun _ => 0) (p, x)
  have he (i : ι) (q : P × E) (hq : q ∈ S i) : g q.1 q.2 = f i q.1 q.2 := by
    have hqT : q ∈ T := mem_iUnion.mpr ⟨i, hq⟩
    change Function.extend (Subtype.val : T → P × E) g₀ (fun _ => 0)
      ((⟨q, hqT⟩ : T) : P × E) = _
    rw [Subtype.val_injective.extend_apply]
    exact iUnionLift_of_mem ⟨q, hqT⟩ hq
  have hge (i : ι) (p : P) (x : E) (hx : (p, x) ∈ S i) :
      g p =ᶠ[𝓝 x] f i p := by
    have ho : IsOpen {y | (p, y) ∈ S i} :=
      (hS i).preimage (continuous_const.prodMk continuous_id)
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he i (p, y) hy
  have hjet (n : ℕ) (i : ι) (q : P × E) (hq : q ∈ S i) :
      iteratedFDeriv 𝕜 n (g q.1) q.2 = iteratedFDeriv 𝕜 n (f i q.1) q.2 :=
    ((hge i q.1 q.2 hq).iteratedFDeriv 𝕜 n).eq_of_nhds
  refine ⟨g, he, ?_, hjet, ?_, ?_⟩
  · intro q hq
    apply Function.extend_apply'
    rintro ⟨x, hx⟩
    apply hq
    have hx' : (x : P × E) = q := by simpa using hx
    exact hx' ▸ x.property
  · intro p x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ((hs i (p, x) hi).congr_of_eventuallyEq (hge i p x hi)).contDiffWithinAt
  · intro n hn q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    have hc := (hj i n hn).continuousAt ((hS i).mem_nhds hi)
    have hevent : (fun z : P × E => iteratedFDeriv 𝕜 n (g z.1) z.2) =ᶠ[𝓝 q]
        (fun z => iteratedFDeriv 𝕜 n (f i z.1) z.2) := by
      filter_upwards [(hS i).mem_nhds hi] with z hz
      exact hjet n i z hz
    exact (hc.congr_of_eventuallyEq hevent).continuousWithinAt

end Set
