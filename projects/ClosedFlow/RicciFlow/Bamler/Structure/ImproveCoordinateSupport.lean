/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ImproveCoordinateStatement
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Gradient.Affine
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # Support for improving an approximate coordinate

Constant translations preserve the error of `eq_Lem_improve_coordinate_1`, and the
nonnegative spacetime integral of a continuous nonnegative integrand is the real one.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Subtracting a constant leaves the error of `eq_Lem_improve_coordinate_1`
unchanged, including the within-band endpoint derivatives. -/
theorem improveCoordinateError_sub_const
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (b : ℝ) (x : M) (s d : ℝ) (y : ℝ → M → ℝ) (c : ℝ)
    (hy : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry y) (Icc s d ×ˢ univ)) :
    improveCoordinateError g K b x s d (fun t z => y t z - c) =
      improveCoordinateError g K b x s d y := by
  unfold improveCoordinateError
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply lintegral_congr
  intro z
  have hyt : ContMDiff I 𝓘(ℝ) ∞ (y t) :=
    contMDiffOn_univ.mp (hy.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  rw [derivWithin_sub_const]
  change ENNReal.ofReal (|derivWithin (fun q => y q z) _ t -
    laplacian (LeviCivita (g t)) (g t) (fun w => y t w - c) z| +
      |normGradSqFun (g t) (fun w => y t w - c) z - 1|) = _
  rw [laplacian_sub_const (LeviCivita (g t)) (g t) c
    (fun w => hyt.mdifferentiableAt (x := w) (by simp)) z,
    normGradSqFun_sub_const (g t) (hyt.mdifferentiableAt (by simp)) c]
  rfl

/-- The nonnegative spacetime integral of a continuous nonnegative integrand
against the conjugate kernel is the real interval integral. -/
theorem lintegral_moving_eq_ofReal
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdb : d < b) (x : M) (F : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
    (hF0 : ∀ t ∈ Icc s d, ∀ z, 0 ≤ F t z) :
    (∫⁻ t in Icc s d, ∫⁻ z, ENNReal.ofReal (F t z) ∂conjugateKernelMeasure g K b x t) =
      ENNReal.ofReal (∫ t in s..d, ∫ z, F t z ∂conjugateKernelMeasure g K b x t) := by
  have hJ : Icc s d ⊆ Icc a b := fun t ht => ⟨has.trans ht.1, ht.2.trans hdb.le⟩
  have hFi (t : ℝ) (ht : t ∈ Icc s d) :
      Integrable (F t) (conjugateKernelMeasure g K b x t) := by
    let := hK.isProbabilityMeasure_conjugate (hJ ht).1 (hJ ht).2 le_rfl x
    have hc : Continuous (F t) := continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hF)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdb)) le_rfl x hJ F hF
  have hi := hmean.integrableOn_Icc (μ := volume)
  have hnn : ∀ t ∈ Icc s d, 0 ≤ ∫ z, F t z ∂conjugateKernelMeasure g K b x t :=
    fun t ht => integral_nonneg (fun z => hF0 t ht z)
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫⁻ t in Icc s d, ENNReal.ofReal
        (∫ z, F t z ∂conjugateKernelMeasure g K b x t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact (ofReal_integral_eq_lintegral_ofReal (hFi t ht)
        (Filter.Eventually.of_forall (fun z => hF0 t ht z))).symm
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hi
        ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnn))).symm

end RicciFlow.Bamler.Structure
