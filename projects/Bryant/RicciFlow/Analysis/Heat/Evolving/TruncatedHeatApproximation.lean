/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.TruncationEstimates
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionApproximation
import RicciFlow.Analysis.Heat.Evolving.GradientEnergyTriangle

/-! # Approximating a test by the heat evolution of its truncation

This is the analytic construction used for strong-splitting existence.
It controls spacetime gradient error, without claiming uniform-in-time
square closeness to the original, possibly unbounded, test.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual heat evolution of truncated initial data approximates
the original test in spacetime gradient energy. The bound tends to zero
by choosing the truncation scale first and then the original error budget.
The heat and gradient-defect budgets are separate, as required by their
different scaling. No Ricci equation is needed once the square-moment
budget is available. -/
theorem truncated_kernelEvolution_gradient_error_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T Z C ρ δ B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hbound : ∀ x, |φ x| ≤ Z) (hd : ∀ x, deriv φ x ∈ Icc (0 : ℝ) 1)
    (hinner : ∀ x, |x| < Z / 2 → deriv φ x = 1)
    (hsecond : ∀ x, |deriv (deriv φ) x| ≤ C / Z)
    (hsecond_inner : ∀ x, |x| < Z / 2 → deriv (deriv φ) x = 0)
    (hheat : (∫ t in s..d, ∫ x,
      |derivWithin (fun r => u r x) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (u t) x| ∂conjugateKernelMeasure g K T p t) ≤ ρ)
    (hdef : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (u t) x - 1|
      ∂conjugateKernelMeasure g K T p t) ≤ δ)
    (hmoment : (∫ t in s..d, ∫ x, u t x ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ B) :
    let v := kernelEvolution g K s (fun x => φ (u s x))
    (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => v t y - u t y) x
      ∂conjugateKernelMeasure g K T p t) ≤
        4 * Z * ρ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B) := by
  dsimp only
  let q := fun t x => φ (u t x)
  let v := kernelEvolution g K s (q s)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let A := δ + (4 / Z ^ 2) * B
  have hq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (Icc s d ×ˢ univ) :=
    hφ.contMDiff.comp_contMDiffOn hu
  have hq₀ : ContMDiff I 𝓘(ℝ) ∞ (q s) :=
    contMDiffOn_univ.mp (hq.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨⟨le_rfl, hsd⟩, mem_univ _⟩))
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ) :=
    (hK.smoothInitial s ⟨has, hsd.trans_lt (hdT.trans_le hTb)⟩ (q s) hq₀).mono
      (prod_mono (Icc_subset_Icc le_rfl (hdT.le.trans hTb)) Subset.rfl)
  have hR := integral_truncation_heat_residual_le hK hg has hsd hdT hTb p u hu hφ hZ hC
    (fun x => by simpa only [abs_of_nonneg (hd x).1] using (hd x).2)
    hsecond hsecond_inner hdef hmoment
  have hRbound : (∫ t in s..d, ∫ x,
      |derivWithin (fun r => q r x) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (q t) x| ∂ν t) ≤ ρ + (C / Z) * A :=
    hR.trans (add_le_add hheat le_rfl)
  have he := kernelEvolution_square_energy_error_le hK hg has hsd hdT hTb p q hq
    (fun t _ x => hbound (u t x))
  have hfinal : 0 ≤ ∫ x, (v d x - q d x) ^ 2 ∂ν d := integral_nonneg (fun _ => sq_nonneg _)
  have henergy : 2 * (∫ t in s..d, ∫ x,
      normGradSqFun (g t) (fun y => v t y - q t y) x ∂ν t) ≤
      4 * Z * (ρ + (C / Z) * A) := by
    have hscaled := mul_le_mul_of_nonneg_left hRbound
      (show 0 ≤ 4 * Z from mul_nonneg (by norm_num) hZ.le)
    change (∫ x, (v d x - q d x) ^ 2 ∂ν d) + 2 * _ ≤ 4 * Z * _ at he
    linarith only [he, hfinal, hscaled]
  have htrunc := integral_truncation_gradient_error_le hK hg has hsd hdT hTb p u hu
    hφ hZ hd hinner hdef hmoment
  have hb := integral_gradient_difference_le_two hK hg has hsd hdT hTb p u v q hu hv hq
  have hh : (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => v t y - u t y) x ∂ν t) ≤
      4 * Z * (ρ + (C / Z) * A) + 2 * A := by
    change (∫ t in s..d, ∫ x,
      normGradSqFun (g t) (fun y => u t y - q t y) x ∂ν t) ≤ A at htrunc
    linarith only [hb, henergy, htrunc]
  refine hh.trans_eq ?_
  dsimp only [A]
  field_simp [hZ.ne']
  ring

end RicciFlow.Analysis.Heat.Evolving
