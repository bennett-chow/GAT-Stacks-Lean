/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MomentComparison

/-! # Recovering an approximate constant from an actual moving integral -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual spacetime mean differs from a constant times the interval
length by at most the integrated absolute error. All integrability and
probability normalization are supplied by the continuous observable and
the actual kernel. No sign assumption on the observable or constant is used. -/
theorem abs_moving_integral_sub_const_mul_length_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (f : ℝ → M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) (c : ℝ) :
    |(∫ t in s..d, ∫ x, f t x ∂conjugateKernelMeasure g K T p t) - c * (d - s)| ≤
      ∫ t in s..d, ∫ x, |f t x - c| ∂conjugateKernelMeasure g K T p t := by
  let e := fun t x => |f t x - c|
  have he : ContinuousOn (Function.uncurry e) (Icc s d ×ˢ univ) :=
    (hf.sub continuousOn_const).abs
  have hc : ContinuousOn (Function.uncurry (fun (_t : ℝ) (_x : M) => c))
      (Icc s d ×ˢ univ) := continuousOn_const
  have hlow := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun _ _ => c) f e hc hf he 1 (fun t _ x => by
      have hh := neg_le_abs (f t x - c)
      dsimp only [e]
      linarith only [hh])
  have hupp := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    f (fun _ _ => c) e hf hc he 1 (fun t _ x => by
      have hh := le_abs_self (f t x - c)
      dsimp only [e]
      linarith only [hh])
  have hconst : (∫ t in s..d, ∫ _x, c ∂conjugateKernelMeasure g K T p t) = c * (d - s) := by
    calc
      _ = ∫ _t in s..d, c := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
        let := hK.isProbabilityMeasure_conjugate (has.trans ht'.1) (ht'.2.trans hdT.le) hTb p
        simp only [integral_const, probReal_univ, one_smul]
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [one_mul, hconst] at hlow hupp
  exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hupp]⟩

end RicciFlow.Analysis.Heat.Evolving
