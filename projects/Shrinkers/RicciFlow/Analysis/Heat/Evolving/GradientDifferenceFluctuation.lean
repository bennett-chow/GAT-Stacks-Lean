/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.DifferencePairing
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Analysis.Heat.Evolving.MomentComparison

/-! # Aggregating three pairing errors into a gradient-difference error -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Three actual spacetime pairing errors give the difference-energy
error with coefficients `1,1,2`. Continuity up to the closed time endpoints,
and hence time integrability, is derived from the actual smooth data.
No sign assumption is made on the approximate constants or budgets. -/
theorem gradient_difference_error_continuousOn_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T A B C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (qii qjj qij : ℝ)
    (hA : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (u t) x - qii|
      ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hB : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (v t) x - qjj|
      ∂conjugateKernelMeasure g K T p t) ≤ B)
    (hC : (∫ t in s..d, ∫ x,
      |(g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (v t) x) - qij|
        ∂conjugateKernelMeasure g K T p t) ≤ C) :
    let F := fun t => ∫ x,
      |normGradSqFun (g t) (fun y => u t y - v t y) x - (qii + qjj - 2 * qij)|
        ∂conjugateKernelMeasure g K T p t
    ContinuousOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ A + B + 2 * C := by
  let eu := fun t x => |normGradSqFun (g t) (u t) x - qii|
  let ev := fun t x => |normGradSqFun (g t) (v t) x - qjj|
  let ep := fun t x =>
    |(g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (v t) x) - qij|
  let f := fun t x =>
    |normGradSqFun (g t) (fun y => u t y - v t y) x - (qii + qjj - 2 * qij)|
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have heuc : ContinuousOn (Function.uncurry eu) (Icc s d ×ˢ univ) :=
    ((gradient_norm_sq_continuousOn_family g hmetric u hu).sub continuousOn_const).abs
  have hevc : ContinuousOn (Function.uncurry ev) (Icc s d ×ˢ univ) :=
    ((gradient_norm_sq_continuousOn_family g hmetric v hv).sub continuousOn_const).abs
  have hepc : ContinuousOn (Function.uncurry ep) (Icc s d ×ˢ univ) :=
    ((gradient_pairing_continuousOn_family g hmetric u v hu hv).sub continuousOn_const).abs
  have hfc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ) :=
    ((gradient_norm_sq_continuousOn_family g hmetric (fun t x => u t x - v t x)
      (hu.sub hv)).sub continuousOn_const).abs
  have htwo : ContinuousOn (fun _ : ℝ × M => (2 : ℝ)) (Icc s d ×ˢ univ) :=
    continuousOn_const
  have h2ep : ContinuousOn (Function.uncurry (fun t x => 2 * ep t x))
      (Icc s d ×ˢ univ) := by
    convert htwo.mul hepc using 1
    funext z
    rfl
  have hd (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) (x : M) : MDifferentiableAt I 𝓘(ℝ) (w t) x := by
    have hh : ContMDiff I 𝓘(ℝ) ∞ (w t) := contMDiffOn_univ.mp
      (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    exact hh.mdifferentiableAt (by simp)
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p f
    (fun t x => eu t x + ev t x) (fun t x => 2 * ep t x)
    hfc (heuc.add hevc) h2ep 1 (fun t ht x => by
      simpa only [one_mul] using
        abs_normGradSqFun_sub_sub_le (g t) (hd u hu t ht x) (hd v hv t ht x) qii qjj qij)
  have hab := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => eu t x + ev t x) eu ev (heuc.add hevc) heuc hevc 1
      (fun t _ x => by simp only [one_mul, le_refl])
  simp only [one_mul] at hab hb
  simp only [integral_const_mul, intervalIntegral.integral_const_mul] at hb
  refine ⟨hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
    hTb p htime f hfc, ?_⟩
  exact hb.trans (add_le_add (hab.trans (add_le_add hA hB))
    (mul_le_mul_of_nonneg_left hC (by norm_num)))

end RicciFlow.Analysis.Heat.Evolving
