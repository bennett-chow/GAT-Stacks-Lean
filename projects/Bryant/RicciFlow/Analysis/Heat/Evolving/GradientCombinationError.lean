/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FiniteSumAbsoluteIntegral
import RicciFlow.Geometry.Operator.Gradient.FiniteCombinations
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity

/-! # Integrated gradient-pairing errors of actual finite combinations -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The error in the actual gradient pairing of two finite combinations
is bounded by the sum of the original errors with absolute coefficient
products. The comparison matrix is arbitrary; no definiteness, centering,
or sign assumptions are needed. All integrability is derived. -/
theorem integral_gradient_pairing_combination_error_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (u : ι → ℝ → M → ℝ) (v : κ → ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ))
    (hv : ∀ j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (v j))
      (Icc s d ×ˢ univ)) (c : ι → ℝ) (e : κ → ℝ) (Q : ι → κ → ℝ) :
    (∫ t in s..d, ∫ x, |(g t).inner x
      (gradientFun (g t) (∑ i, c i • u i t) x)
      (gradientFun (g t) (∑ j, e j • v j t) x) - ∑ i, ∑ j, c i * e j * Q i j|
        ∂conjugateKernelMeasure g K T p t) ≤
      ∑ i, ∑ j, |c i * e j| * (∫ t in s..d, ∫ x,
        |(g t).inner x (gradientFun (g t) (u i t) x)
          (gradientFun (g t) (v j t) x) - Q i j| ∂conjugateKernelMeasure g K T p t) := by
  classical
  let P := fun i j t x => (g t).inner x
    (gradientFun (g t) (u i t) x) (gradientFun (g t) (v j t) x)
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hPc (i : ι) (j : κ) : ContinuousOn (Function.uncurry (P i j))
      (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hmetric (u i) (v j) (hu i) (hv j)
  have hbound := moving_absolute_integral_sum_mul_le hK hg has hsd hdT hTb p
    (fun ij : ι × κ => fun t x => P ij.1 ij.2 t x - Q ij.1 ij.2)
    (fun ij => (hPc ij.1 ij.2).sub continuousOn_const) (fun ij => c ij.1 * e ij.2)
  simp only [Fintype.sum_prod_type] at hbound
  have hdiffu (i : ι) (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      MDifferentiableAt I 𝓘(ℝ) (u i t) x := by
    have hh : ContMDiff I 𝓘(ℝ) ∞ (u i t) :=
      contMDiffOn_univ.mp ((hu i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨ht, mem_univ _⟩))
    exact hh.mdifferentiableAt (by simp)
  have hdiffv (j : κ) (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      MDifferentiableAt I 𝓘(ℝ) (v j t) x := by
    have hh : ContMDiff I 𝓘(ℝ) ∞ (v j t) :=
      contMDiffOn_univ.mp ((hv j).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨ht, mem_univ _⟩))
    exact hh.mdifferentiableAt (by simp)
  convert hbound using 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
  apply integral_congr_ae
  filter_upwards with x
  rw [gradient_pairing_sum_smul (g t) (fun i => hdiffu i t ht' x)
    (fun j => hdiffv j t ht' x) c e]
  simp only [P, mul_sub, Finset.sum_sub_distrib]

end RicciFlow.Analysis.Heat.Evolving
