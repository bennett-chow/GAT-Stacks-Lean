/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Calculus.Compactness.JointMixedJetConvergence
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-! # Mixed coefficient jets after a local smoothness prefix

Actual chart blowups become admissible on each fixed cylinder only eventually.
This adapter retains their literal original index sequence.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Compactness
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compact smooth convergence yields the actual closed-time mixed jets when
smoothness holds after a cylinder-dependent finite prefix. -/
theorem eventually_smooth_mixed_within_jets_of_mapCInf
    {A J : Set ℝ} {V K : Set E} (hA : IsOpen A) (hV : IsOpen V)
    (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J) (hJA : J ⊆ A)
    (hK : IsCompact K) (hKV : K ⊆ V)
    {f : ℕ → ℝ × E → F} {f₀ : ℝ × E → F}
    (h : MapCInfConvergenceOnCompacts (A ×ˢ V) f f₀)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (A ×ˢ V))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (A ×ˢ V)) (q r : ℕ) :
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => f n (t,y)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => f₀ (t,y)) J z.1) z.2)
      atTop (J ×ˢ K) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  have ht := tendstoUniformlyOn_mixed_within_jets_of_mapCInf
    hA hV hJ hJc hJA hK hKV
    ((mapCInfConvergenceOnCompacts_shift_iff (A ×ˢ V) f f₀ N).mpr h)
    (fun n => hN (n+N) (by omega)) hf₀ q r
  intro u hu
  have hs : ∀ᶠ n in Filter.map (fun n : ℕ => n+N) atTop,
      ∀ z ∈ J ×ˢ K,
        (iteratedFDeriv ℝ r
          (fun y => iteratedDerivWithin q (fun t => f₀ (t,y)) J z.1) z.2,
        iteratedFDeriv ℝ r
          (fun y => iteratedDerivWithin q (fun t => f n (t,y)) J z.1) z.2) ∈ u :=
    ht u hu
  simpa only [map_add_atTop_eq_nat] using hs

end RicciFlow.VolumeDichotomy.Closing
