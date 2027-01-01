/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedGradient
import RicciFlow.Bamler.Entropy.PointedPerelman

/-!
# The weighted fourth-power gradient estimate for the actual kernel

Bamler III `eq_nabf4_nab2f2`, with explicit constant `4*(n+4)`.
This slice estimate needs neither the Ricci equation nor entropy bounds.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual-kernel weighted fourth-power gradient bound, at arbitrary
positive backward scale and for every exponent at most one quarter. -/
theorem integral_exp_kernelPotential_gradient_four_le_hessian
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T α : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) (hα : α ≤ 1 / 4) :
    let f := kernelPotential g K s T p
    (∫ x, Real.exp (α * f x) * (normGradSqFun (g s) f x) ^ 2
      ∂conjugateKernelMeasure g K T p s) ≤
    (4 * ((Module.finrank ℝ E : ℝ) + 4)) *
      ∫ x, Real.exp (α * f x) * normSq0S (g s) x 2 (hessTensorAt (g s) f x)
        ∂conjugateKernelMeasure g K T p s := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x s) :=
    (hK.smooth.contMDiff_spatial has hsT hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have he := integral_density_exp_gradient_four_le_hessian (g s) (Module.finrank ℝ E)
    (sub_pos.mpr hsT) hu (hK.positive s T has hsT hTb p) hα
  dsimp only at he ⊢
  rw [perelmanPotential_eq_kernelPotential hK has hsT hTb p] at he
  rw [conjugateKernelMeasure_of_lt g K hsT]
  simp_rw [integral_withDensity_eq_integral_toReal_smul
    hu.continuous.measurable.ennreal_ofReal (by simp)]
  simpa only [sliceVolume, ENNReal.toReal_ofReal (hK.positive s T has hsT hTb p _).le,
    smul_eq_mul, mul_assoc] using he

end RicciFlow.Bamler.Structure
