/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MomentApproximation

/-! # Calibrating an approximate constant by an actual subinterval mean

This controls the change from approximate gradient pairings to the exact
base-band Gram coefficients in the splitting-map construction.
-/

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

/-- Replacing any approximate constant by the actual mean on a nontrivial
subinterval increases the integrated absolute error by at most one plus
the ratio of interval lengths. All spatial and time integrability is
derived, and the observable and approximate constant may have either sign. -/
theorem moving_integral_error_about_subband_mean_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d u v T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsu : s ≤ u) (huv : u < v) (hvd : v ≤ d)
    (hdT : d < T) (hTb : T ≤ b) (p : M) (f : ℝ → M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) (q : ℝ) :
    let m := (∫ t in u..v, ∫ x, f t x ∂conjugateKernelMeasure g K T p t) / (v - u)
    (∫ t in s..d, ∫ x, |f t x - m| ∂conjugateKernelMeasure g K T p t) ≤
      (1 + (d - s) / (v - u)) *
        (∫ t in s..d, ∫ x, |f t x - q| ∂conjugateKernelMeasure g K T p t) := by
  dsimp only
  let m := (∫ t in u..v, ∫ x, f t x ∂conjugateKernelMeasure g K T p t) / (v - u)
  let e := fun t x => |f t x - q|
  let F := fun t => ∫ x, e t x ∂conjugateKernelMeasure g K T p t
  have hsd : s ≤ d := hsu.trans (huv.le.trans hvd)
  have hlen : 0 < v - u := sub_pos.mpr huv
  have hfbase := hf.mono (prod_mono (Icc_subset_Icc hsu hvd) Subset.rfl)
  have he : ContinuousOn (Function.uncurry e) (Icc s d ×ˢ univ) :=
    (hf.sub continuousOn_const).abs
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb
      p htime e he
  have hFi : IntervalIntegrable F volume s d :=
    hFc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hmono : (∫ t in u..v, F t) ≤ ∫ t in s..d, F t :=
    intervalIntegral.integral_mono_interval hsu huv.le hvd
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _))) hFi
  have happrox := abs_moving_integral_sub_const_mul_length_le hK hg (has.trans hsu)
    huv.le (hvd.trans_lt hdT) hTb p f hfbase q
  have hmean : |q - m| ≤ (∫ t in s..d, F t) / (v - u) := by
    calc
      |q - m| = |(∫ t in u..v, ∫ x, f t x ∂conjugateKernelMeasure g K T p t) -
          q * (v - u)| / (v - u) := by
        have hh : m - q = ((∫ t in u..v, ∫ x, f t x
            ∂conjugateKernelMeasure g K T p t) - q * (v - u)) / (v - u) := by
          dsimp only [m]
          field_simp [hlen.ne']
        rw [abs_sub_comm q m, hh, abs_div, abs_of_pos hlen]
      _ ≤ (∫ t in u..v, F t) / (v - u) :=
        div_le_div_of_nonneg_right happrox hlen.le
      _ ≤ _ := div_le_div_of_nonneg_right hmono hlen.le
  have hout : ContinuousOn (Function.uncurry (fun t x => |f t x - m|))
      (Icc s d ×ˢ univ) := (hf.sub continuousOn_const).abs
  have hconstc : ContinuousOn (Function.uncurry (fun (_t : ℝ) (_x : M) => |q - m|))
      (Icc s d ×ˢ univ) := continuousOn_const
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => |f t x - m|) e (fun _ _ => |q - m|) hout he hconstc 1
    (fun t _ x => by simpa only [one_mul, e] using abs_sub_le (f t x) q m)
  have hconst : (∫ t in s..d, ∫ _x, |q - m| ∂conjugateKernelMeasure g K T p t) =
      (d - s) * |q - m| := by
    calc
      _ = ∫ _t in s..d, |q - m| := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
        let := hK.isProbabilityMeasure_conjugate (has.trans ht'.1) (ht'.2.trans hdT.le) hTb p
        simp only [integral_const, probReal_univ, one_smul]
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [one_mul, hconst] at hb
  apply hb.trans
  have hh := mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr hsd)
  calc
    (∫ t in s..d, F t) + (d - s) * |q - m| ≤
        (∫ t in s..d, F t) + (d - s) * ((∫ t in s..d, F t) / (v - u)) :=
      add_le_add le_rfl hh
    _ = _ := by ring

end RicciFlow.Analysis.Heat.Evolving
