/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.C1LogSobolev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! # Actual conjugate-kernel entropy bounds for every power of positive C1 data -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Every real power of positive C1 data satisfies the actual kernel entropy-energy bound. -/
theorem kernelEvolution_power_entropy_of_pos_contMDiff_one
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 1 f) (hpos : ∀ y, 0 < f y)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (q : ℝ) :
    (∫ y, (f y) ^ q * Real.log ((f y) ^ q) ∂conjugateKernelMeasure g K t x s) -
      (∫ y, (f y) ^ q ∂conjugateKernelMeasure g K t x s) *
        Real.log (∫ y, (f y) ^ q ∂conjugateKernelMeasure g K t x s) ≤
      q ^ 2 * (t - s) * (∫ y, (f y) ^ (q - 2) *
        (g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y)
          ∂conjugateKernelMeasure g K t x s) := by
  let w : M → ℝ := fun y => (f y) ^ (q / 2)
  have hw : ContMDiff I 𝓘(ℝ) 1 w := by
    intro y
    exact (Real.contDiffAt_rpow_const (Or.inl (hpos y).ne')).comp_contMDiffAt hf.contMDiffAt
  have he (y : M) : (w y) ^ 2 = (f y) ^ q := by
    dsimp [w]
    rw [← Real.rpow_two, ← Real.rpow_mul (hpos y).le]
    congr 1
    ring
  have hd (y : M) :
      4 * (g s).inner y (gradientFun (g s) w y) (gradientFun (g s) w y) =
        q ^ 2 * ((f y) ^ (q - 2) *
          (g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y)) := by
    dsimp [w]
    rw [gradientFun_rpow (g s) (q / 2) (hf.mdifferentiable (by norm_num) y) (hpos y)]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hp : (f y) ^ (q / 2 - 1) * (f y) ^ (q / 2 - 1) = (f y) ^ (q - 2) := by
      rw [← Real.rpow_add (hpos y)]
      congr 1
      ring
    calc
      _ = q ^ 2 * ((f y) ^ (q / 2 - 1) * (f y) ^ (q / 2 - 1)) *
        (g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y) := by ring
      _ = _ := by rw [hp]; ring
  have hb := kernelEvolution_logSobolev_square_of_pos_contMDiff_one hK hg has hst htb
    w hw (fun y => Real.rpow_pos_of_pos (hpos y) _) hSR x
  simp_rw [he] at hb
  have henergy : 4 * (∫ y, (g s).inner y (gradientFun (g s) w y) (gradientFun (g s) w y)
      ∂conjugateKernelMeasure g K t x s) =
      q ^ 2 * (∫ y, (f y) ^ (q - 2) *
        (g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y)
          ∂conjugateKernelMeasure g K t x s) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hd)
  calc
    _ ≤ _ := hb
    _ = (t - s) * (4 * (∫ y, (g s).inner y
      (gradientFun (g s) w y) (gradientFun (g s) w y) ∂conjugateKernelMeasure g K t x s)) := by ring
    _ = _ := by rw [henergy]; ring
end
end RicciFlow.Analysis.Heat.Evolving
