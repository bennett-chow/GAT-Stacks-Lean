/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Sequences

/-! # Recovering compact convergence of derivatives

An estimate is given on a compact patch. We want a uniform limit on
that patch along a further sequence, without selecting a sequence for
the entire atlas. The extension outside the patch has no significance.
-/

open Set Filter Function
open scoped Topology BoundedContinuousFunction

namespace Real

variable {E F : Type*} [TopologicalSpace E] [MetricSpace F] [Zero F]
  {K : Set E} {f : ℕ → E → F}

/-- Relative compactness on the patch is obtained from a common
compact range and equicontinuity. The initial sequence of indices
can be prescribed. -/
theorem patch_subsequence (hk : IsCompact K) (hc : Equicontinuous (fun j (x : K) => f j x))
    {S : Set F} (hs : IsCompact S) (bound : ∀ j, ∀ x ∈ K, f j x ∈ S) (n : ℕ → ℕ) :
    ∃ (m : ℕ → ℕ) (g : E → F), StrictMono m ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun j => f (n (m j))) g atTop K := by
  let := isCompact_iff_compactSpace.mp hk
  let seq : ℕ → K →ᵇ F := fun j =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => f j x, hc.continuous j⟩
  have compact : IsCompact (closure (range seq)) := by
    apply BoundedContinuousFunction.arzela_ascoli S hs
    · rintro _ x ⟨j, rfl⟩
      exact bound j x x.property
    · let idx : range seq → ℕ := fun w => w.property.choose
      have eq : (fun w : range seq => ((w.val : K →ᵇ F) : K → F)) =
          (fun w : range seq => fun x : K => f (idx w) x) := by
        funext w
        have h : seq (idx w) = w.val := w.property.choose_spec
        exact congrArg (fun q : K →ᵇ F => (q : K → F)) h.symm
      rw [eq]
      exact hc.comp idx
  obtain ⟨g, _, m, strict, lim⟩ := compact.tendsto_subseq (x := seq ∘ n)
    (fun j => subset_closure ⟨n j, rfl⟩)
  let G := Function.extend (Subtype.val : K → E) (fun x : K => g x) (fun _ => 0)
  have eq : G ∘ (Subtype.val : K → E) = (g : K → F) :=
    funext fun x => Subtype.val_injective.extend_apply (fun t : K => g t) (fun _ => (0 : F)) x
  refine ⟨m, G, strict, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (G ∘ (Subtype.val : K → E))
    rw [eq]
    exact g.continuous
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, eq]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp lim

end Real
