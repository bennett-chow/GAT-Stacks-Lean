/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ImproveCoordinateTail
import RicciFlow.Analysis.Heat.Evolving.CenteredSquareBound
import RicciFlow.Analysis.Parabolic.TruncationResidual
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Geometry.Operator.Gradient.TruncationError

/-! # Truncation errors controlled by a spacetime tail

Bamler III, proof of Claim 12.14 in `Lem_improve_coordinate`, from the spacetime
tail `A ≥ ∫∫ ψ(u)` of a weight `ψ` dominating the truncation defects. The mean of
`w = u - φ ∘ u` is controlled through its heat residual and the arithmetic-geometric
mean bound `|w| ≤ (λ ψ(u) + u² / λ) / 2`, and then the spacetime Poincaré inequality
bounds `∫∫ w²`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The heat residual of `ρ ∘ u` for `|ρ'| ≤ 1` and `|ρ''| ≤ c ψ`. -/
theorem abs_heat_residualWithin_comp_le_weight
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) {ρ ψ : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ) {J : Set ℝ} {t c : ℝ} (x : M)
    (hJ : UniqueDiffWithinAt ℝ J t) (hu : ContMDiff I 𝓘(ℝ) 2 (u t))
    (ht : DifferentiableWithinAt ℝ (fun r => u r x) J t)
    (hd : |deriv ρ (u t x)| ≤ 1) (hsecond : |deriv (deriv ρ) (u t x)| ≤ c * ψ (u t x)) :
    |derivWithin (fun r => ρ (u r x)) J t -
        laplacian (LeviCivita g) g (fun y => ρ (u t y)) x| ≤
      |derivWithin (fun r => u r x) J t - laplacian (LeviCivita g) g (u t) x| +
        c * ψ (u t x) * normGradSqFun g (u t) x := by
  have hG : 0 ≤ normGradSqFun g (u t) x := normGradSqFun_nonneg g (u t) x
  rw [heat_residualWithin_comp g u hρ x hJ hu ht]
  calc
    _ ≤ |deriv ρ (u t x) * (derivWithin (fun r => u r x) J t -
          laplacian (LeviCivita g) g (u t) x)| +
        |deriv (deriv ρ) (u t x) * normGradSqFun g (u t) x| := abs_sub _ _
    _ = |deriv ρ (u t x)| * |derivWithin (fun r => u r x) J t -
          laplacian (LeviCivita g) g (u t) x| +
        |deriv (deriv ρ) (u t x)| * normGradSqFun g (u t) x := by
      rw [abs_mul, abs_mul, abs_of_nonneg hG]
    _ ≤ _ := add_le_add
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hsecond hG)

/-- The integrated heat residual of `ρ ∘ u` for `|ρ'| ≤ 1` and `|ρ''| ≤ c ψ`. -/
theorem integral_heat_residual_comp_le_weight
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d c δb A : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s < d) (hdb : d < b) (x : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    {ρ ψ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hψc : Continuous ψ) (hc : 0 ≤ c)
    (hd : ∀ r, |deriv ρ r| ≤ 1) (hsecond : ∀ r, |deriv (deriv ρ) r| ≤ c * ψ r)
    (hres : (∫ t in s..d, ∫ z,
      |derivWithin (fun q => u q z) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (u t) z| ∂conjugateKernelMeasure g K b x t) ≤ δb)
    (hweight : (∫ t in s..d, ∫ z, ψ (u t z) * normGradSqFun (g t) (u t) z
      ∂conjugateKernelMeasure g K b x t) ≤ A) :
    (∫ t in s..d, ∫ z,
      |derivWithin (fun q => ρ (u q z)) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (fun w => ρ (u t w)) z|
      ∂conjugateKernelMeasure g K b x t) ≤ δb + c * A := by
  have htime : Icc s d ⊆ Icc a b := fun t ht => ⟨has.trans ht.1, ht.2.trans hdb.le⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry fun t z => ρ (u t z))
      (Icc s d ×ˢ univ) := hρ.contMDiff.comp_contMDiffOn hu
  have hGc := gradient_norm_sq_continuousOn_family g hmetric u hu
  have hb := moving_integral_le_const_mul_add hK hg has hsd.le hdb le_rfl x
    (fun t z => |derivWithin (fun q => ρ (u q z)) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (fun w => ρ (u t w)) z|)
    (fun t z => |derivWithin (fun q => u q z) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (u t) z|)
    (fun t z => c * (ψ (u t z) * normGradSqFun (g t) (u t) z))
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd) hmetric hv).continuousOn.abs
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd) hmetric hu).continuousOn.abs
    (((hψc.comp_continuousOn hu.continuousOn).mul hGc).const_mul c) 1 (fun t ht z => by
      have hus : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
        contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun _ _ => ⟨ht, mem_univ _⟩))
      have hut : DifferentiableOn ℝ (fun r => u r z) (Icc s d) := by
        have hh : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r => u r z) (Icc s d) :=
          hu.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, mem_univ _⟩)
        exact hh.contDiffOn.differentiableOn (by simp)
      have hh := abs_heat_residualWithin_comp_le_weight (g t) u (hρ.of_le (by simp)) z
        ((uniqueDiffOn_Icc hsd) t ht) (hus.of_le (by simp)) (hut t ht) (hd _) (hsecond _)
      rw [one_mul, ← mul_assoc]
      exact hh)
  simp only [one_mul, integral_const_mul, intervalIntegral.integral_const_mul] at hb
  exact hb.trans (add_le_add hres (mul_le_mul_of_nonneg_left hweight hc))

end RicciFlow.Bamler.Structure
