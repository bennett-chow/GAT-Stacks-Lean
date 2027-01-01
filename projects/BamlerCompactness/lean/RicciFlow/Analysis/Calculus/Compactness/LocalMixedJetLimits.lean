/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualCommonLimits
import RicciFlow.Analysis.Calculus.MixedJetLipschitz
import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap

/-! # One subsequence of actual mixed jets on countably many eventual cylinders -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace RicciFlow.Analysis.Calculus.Compactness
variable {ι E : Type*} [Countable ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local smoothness and each finite jet bound may hold only eventually,
with a different finite prefix for each cylinder and derivative order.
All actual mixed jets nevertheless share one uniformly convergent subsequence
on the countable compact-cylinder family. -/
theorem exists_common_local_mixed_jet_limits
    (J : ι → Set ℝ) (U V : ι → Set E)
    (hJ : ∀ i, UniqueDiffOn ℝ (J i))
    (hacc : ∀ i, J i ⊆ closure (interior (J i)))
    (hconvJ : ∀ i, Convex ℝ (J i)) (hcompactJ : ∀ i, IsCompact (J i))
    (hU : ∀ i, IsOpen (U i)) (hconvV : ∀ i, Convex ℝ (V i))
    (hcompactV : ∀ i, IsCompact (V i)) (hVU : ∀ i, V i ⊆ U i)
    (f : ι → ℕ → ℝ → E → ℝ)
    (hf : ∀ i, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (f i n)) (J i ×ˢ U i))
    (hbound : ∀ i k m, ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ J i, ∀ x ∈ V i, ‖iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f i n s y) (J i) t) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ)
      (g : ∀ p : ι × ℕ × ℕ, ℝ × E → E [×p.2.2]→L[ℝ] ℝ), StrictMono φ ∧
      ∀ p, ContinuousOn (g p) (J p.1 ×ˢ V p.1) ∧
        TendstoUniformlyOn
          (fun n z => iteratedFDeriv ℝ p.2.2
            (fun y => iteratedDerivWithin p.2.1 (fun s => f p.1 (φ n) s y)
              (J p.1) z.1) z.2)
          (g p) atTop (J p.1 ×ˢ V p.1) := by
  let S (p : ι × ℕ × ℕ) := J p.1 ×ˢ V p.1
  let F (p : ι × ℕ × ℕ) (n : ℕ) (z : ℝ × E) :=
    iteratedFDeriv ℝ p.2.2
      (fun y => iteratedDerivWithin p.2.1 (fun s => f p.1 n s y) (J p.1) z.1) z.2
  have hequi (p : ι × ℕ × ℕ) : ∃ N : ℕ,
      Equicontinuous (fun n (z : S p) => F p (N + n) z) := by
    obtain ⟨T, hT⟩ := hbound p.1 (p.2.1 + 1) p.2.2
    obtain ⟨X, hX⟩ := hbound p.1 p.2.1 (p.2.2 + 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hf p.1).and (hT.and hX))
    refine ⟨N, ?_⟩
    have hlip (n : ℕ) : LipschitzWith (T + X) (fun z : S p => F p (N + n) z) := by
      obtain ⟨hfn, hTn, hXn⟩ := hN (N + n) (Nat.le_add_right _ _)
      exact (lipschitzOnWith_mixed_jet (hJ p.1) (hacc p.1) (hconvJ p.1)
        (hU p.1) (hconvV p.1) (hVU p.1) hfn p.2.1 p.2.2 T X hTn hXn).to_restrict
    exact (LipschitzWith.uniformEquicontinuous _ _ hlip).equicontinuous
  have hb (p : ι × ℕ × ℕ) : ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ z ∈ S p, ‖F p n z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound p.1 p.2.1 p.2.2
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn z hz
    exact hn z.1 hz.1 z.2 hz.2
  let (p : ι × ℕ × ℕ) : FiniteDimensional ℝ (E [×p.2.2]→L[ℝ] ℝ) :=
    DifferentialGeometry.CheegerGromovCompactness.cmm_finiteDimensional p.2.2
  exact exists_common_uniform_limits_of_eventual_bounds S
    (fun p => (hcompactJ p.1).prod (hcompactV p.1)) F hequi hb

end RicciFlow.Analysis.Calculus.Compactness
