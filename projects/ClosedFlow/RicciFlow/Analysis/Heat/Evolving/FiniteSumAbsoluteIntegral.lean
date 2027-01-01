/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MomentComparison

/-! # Moving absolute integrals of finite scalar combinations -/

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

/-- The actual spacetime absolute integral of a finite combination is
bounded by the sum of the original absolute integrals with absolute
coefficients. All integrability is derived. Signed coefficients, empty
families and singleton time intervals are included. -/
theorem moving_absolute_integral_sum_mul_le {ι : Type*} [Fintype ι]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (f : ι → ℝ → M → ℝ)
    (hf : ∀ i, ContinuousOn (Function.uncurry (f i)) (Icc s d ×ˢ univ)) (c : ι → ℝ) :
    (∫ t in s..d, ∫ x, |∑ i, c i * f i t x| ∂conjugateKernelMeasure g K T p t) ≤
      ∑ i, |c i| * (∫ t in s..d, ∫ x, |f i t x| ∂conjugateKernelMeasure g K T p t) := by
  classical
  let w := fun t x => ∑ i, c i * f i t x
  let B := fun t x => ∑ i, |c i| * |f i t x|
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) := by
    convert continuousOn_finsetSum Finset.univ (fun i _ => (hf i).const_mul (c i)) using 1
    funext z
    rfl
  have hB : ContinuousOn (Function.uncurry B) (Icc s d ×ˢ univ) := by
    convert continuousOn_finsetSum Finset.univ
      (fun i _ => (hf i).abs.const_mul |c i|) using 1
    funext z
    rfl
  have hz : ContinuousOn (Function.uncurry (fun (_t : ℝ) (_x : M) => (0 : ℝ)))
      (Icc s d ×ˢ univ) := continuousOn_const
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => |w t x|) B (fun _ _ => 0) hw.abs hB hz 1 (fun t _ x => by
      simpa only [one_mul, add_zero, w, B, abs_mul] using
        Finset.abs_sum_le_sum_abs (fun i => c i * f i t x) Finset.univ)
  simp only [one_mul, integral_zero, intervalIntegral.integral_zero, add_zero] at hb
  have hspace (i : ι) (t : ℝ) (ht : t ∈ Icc s d) :
      Integrable (fun x => |f i t x|) (conjugateKernelMeasure g K T p t) := by
    let := hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hc : Continuous (fun x => |f i t x|) :=
      (continuousOn_univ.mp ((hf i).uncurry_left t ht)).abs
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hi (i : ι) : IntervalIntegrable
      (fun t => ∫ x, |f i t x| ∂conjugateKernelMeasure g K T p t) volume s d := by
    have hc := hK.continuousOn_conjugate_moving_integral hg
      (has.trans_lt (hsd.trans_lt hdT)) hTb p htime (fun t x => |f i t x|) (hf i).abs
    exact hc.intervalIntegrable_of_Icc (μ := volume) hsd
  have he : (∫ t in s..d, ∫ x, B t x ∂conjugateKernelMeasure g K T p t) =
      ∑ i, |c i| * (∫ t in s..d, ∫ x, |f i t x| ∂conjugateKernelMeasure g K T p t) := by
    calc
      _ = ∫ t in s..d, ∑ i, |c i| *
          (∫ x, |f i t x| ∂conjugateKernelMeasure g K T p t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
        dsimp only [B]
        rw [integral_finsetSum Finset.univ (fun i _ => (hspace i t ht').const_mul |c i|)]
        simp only [integral_const_mul]
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).const_mul |c i|)]
        simp only [intervalIntegral.integral_const_mul]
  exact hb.trans_eq he

end RicciFlow.Analysis.Heat.Evolving
