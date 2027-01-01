/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MeanVariation
import RicciFlow.Analysis.Heat.Evolving.SpacetimePoincare
import RicciFlow.Analysis.Heat.Evolving.MomentApproximation
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # A square-moment bound after subtracting one actual conjugate mean

Residual control bounds all later and earlier means relative to the
chosen one. Conjugate Poincare then gives a square-moment budget independent
of the original function's arbitrary additive constant.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Centering at any time in the band controls the second moment by
the actual L1 heat and unit-gradient-defect budgets. The super-Ricci
inequality is required up to the terminal pole; no bound on the original
function or its original mean is assumed. -/
theorem centered_spacetime_square_le_of_errors
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T w ρ δ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b) (hw : w ∈ Icc s d)
    (hSR : ∀ q ∈ Ioo s T, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : (∫ t in s..d, ∫ x,
      |derivWithin (fun r => u r x) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (u t) x| ∂conjugateKernelMeasure g K T p t) ≤ ρ)
    (hdef : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (u t) x - 1|
      ∂conjugateKernelMeasure g K T p t) ≤ δ) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let m := ∫ x, u w x ∂ν w
    (∫ t in s..d, ∫ x, (u t x - m) ^ 2 ∂ν t) ≤
      2 * (T - s) * (d - s + δ) + (d - s) * ρ ^ 2 := by
  dsimp only
  let ν := fun t => conjugateKernelMeasure g K T p t
  let m := ∫ x, u w x ∂ν w
  let v := fun t x => u t x - m
  have hsd : s ≤ d := hw.1.trans hw.2
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ) :=
    hu.sub contMDiffOn_const
  have hus (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hmean (t : ℝ) (ht : t ∈ Icc s d) : |∫ x, v t x ∂ν t| ≤ ρ := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hi : Integrable (u t) (ν t) :=
      (hus t ht).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : (∫ x, v t x ∂ν t) = (∫ x, u t x ∂ν t) - m := by
      dsimp only [v]
      rw [integral_sub hi (integrable_const m), integral_const, probReal_univ, one_smul]
    rw [he]
    exact (abs_conjugate_integral_sub_le_heat_residual hK hg has hdT hTb p u hu ht hw).trans hheat
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hGc := gradient_norm_sq_continuousOn_family g hmetric u hu
  have henergy := abs_moving_integral_sub_const_mul_length_le hK hg has hsd hdT hTb p
    (fun t x => normGradSqFun (g t) (u t) x) hGc 1
  simp only [one_mul] at henergy
  have hG : (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x ∂ν t) ≤ d - s + δ := by
    have hle := (le_abs_self _).trans (henergy.trans hdef)
    linarith only [hle]
  have hGeq : (∫ t in s..d, ∫ x, normGradSqFun (g t) (v t) x ∂ν t) =
      ∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x ∂ν t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
    apply integral_congr_ae
    filter_upwards with x
    exact normGradSqFun_sub_const (g t) ((hus t ht').mdifferentiableAt (by simp)) m
  have hvG : (∫ t in s..d, ∫ x, normGradSqFun (g t) (v t) x ∂ν t) ≤ d - s + δ :=
    hGeq.trans_le hG
  exact integral_sq_le_of_gradient_energy_and_mean_bound hK hg has hsd hdT hTb hSR p v hv
    hmean hvG

end RicciFlow.Analysis.Heat.Evolving
