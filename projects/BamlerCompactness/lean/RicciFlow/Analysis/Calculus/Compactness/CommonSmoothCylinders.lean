/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.LocalMixedJetLimits
import RicciFlow.Analysis.Calculus.Compactness.SmoothMixedJetLimit

/-! # One smooth subsequence on a countable family of closed-time cylinders -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace RicciFlow.Analysis.Calculus.Compactness
variable {ι E : Type*} [Countable ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Eventual local all-jet bounds produce one subsequence and actual smooth
limits on every cylinder's spatial interior, with all mixed derivatives and
both closed time endpoints retained. Compatibility between different coordinate
representations is an additional geometric gluing step. -/
theorem exists_common_smooth_cylinder_limits
    (a b : ι → ℝ) (hab : ∀ i, a i < b i) (U V : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (hconvV : ∀ i, Convex ℝ (V i))
    (hcompactV : ∀ i, IsCompact (V i)) (hVU : ∀ i, V i ⊆ U i)
    (f : ι → ℕ → ℝ → E → ℝ)
    (hf : ∀ i, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (f i n)) (Icc (a i) (b i) ×ˢ U i))
    (hbound : ∀ i k m, ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) (b i), ∀ x ∈ V i, ‖iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f i n s y) (Icc (a i) (b i)) t) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : ι → ℝ → E → ℝ), StrictMono φ ∧
      ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (u i)) (Icc (a i) (b i) ×ˢ interior (V i)) ∧
        TendstoUniformlyOn (fun n => Function.uncurry (f i (φ n)))
          (Function.uncurry (u i)) atTop (Icc (a i) (b i) ×ˢ interior (V i)) ∧
        ∀ k m, TendstoUniformlyOn
          (fun n p => iteratedFDeriv ℝ m
            (fun y => iteratedDerivWithin k (fun s => f i (φ n) s y)
              (Icc (a i) (b i)) p.1) p.2)
          (fun p => iteratedFDeriv ℝ m
            (fun y => iteratedDerivWithin k (fun s => u i s y)
              (Icc (a i) (b i)) p.1) p.2)
          atTop (Icc (a i) (b i) ×ˢ interior (V i)) := by
  classical
  have hacc (i : ι) : Icc (a i) (b i) ⊆ closure (interior (Icc (a i) (b i))) := by
    rw [closure_interior_Icc (hab i).ne]
  obtain ⟨φ, g, hφ, hg⟩ := exists_common_local_mixed_jet_limits
    (fun i => Icc (a i) (b i)) U V (fun i => uniqueDiffOn_Icc (hab i)) hacc
    (fun i => convex_Icc (a i) (b i)) (fun _ => isCompact_Icc)
    hU hconvV hcompactV hVU f hf hbound
  have hlocal (i : ι) := exists_smooth_limit_of_uniform_mixed_jet_limits
    (hab i) (U := interior (V i)) isOpen_interior
    (f := fun n => f i (φ n))
    ((hφ.tendsto_atTop.eventually (hf i)).mono (fun _ hn =>
      hn.mono (prod_mono Subset.rfl (interior_subset.trans (hVU i)))))
    (fun k m => g (i, k, m))
    (fun k m => (hg (i, k, m)).2.mono (prod_mono Subset.rfl interior_subset))
  choose u hu using hlocal
  exact ⟨φ, u, hφ, hu⟩

end RicciFlow.Analysis.Calculus.Compactness
