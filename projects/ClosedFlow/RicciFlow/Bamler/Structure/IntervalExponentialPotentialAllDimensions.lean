/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalExponentialPotential
import RicciFlow.Bamler.Entropy.NashAllDimensions
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # The original exponential moment in every dimension -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual original exponential moment obeys the same scalar-floor bound in every dimension. -/
theorem integral_exp_kernelPotential_le_on_interval_all_dimensions
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {s T α Rmin : ℝ} (hs : s ∈ D.carrier) (hT : T ∈ D.carrier) (hsT : s < T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    (∫ x, Real.exp (α * kernelPotential S.base.metric K s T p x)
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
      Real.exp (((Module.finrank ℝ E : ℝ) - (T - s) * Rmin) * α) := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hk := hK s T hsT (hinterval.out hs hT)
    let : PreconnectedSpace M := hk.preconnectedSpace hsT
    have hf (x : M) :=
      kernelPotential_eq_zero_on_of_finrank_eq_zero hK hn hsT (hinterval.out hs hT) p x
    let := hk.isProbabilityMeasure_conjugate le_rfl hsT.le le_rfl p
    have hR0 := hR p
    rw [metricScalarAt_eq_zero_of_finrank_eq_zero _ hn] at hR0
    have hbudget : 1 ≤ Real.exp (((Module.finrank ℝ E : ℝ) - (T - s) * Rmin) * α) := by
      apply Real.one_le_exp_iff.mpr
      rw [hn, Nat.cast_zero]
      exact mul_nonneg
        (sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hsT).le hR0)) hα.1
    have he (x : M) : Real.exp (α * kernelPotential S.base.metric K s T p x) = 1 := by
      simp only [hf, mul_zero, Real.exp_zero]
    have hi : Integrable (fun x => Real.exp (α * kernelPotential S.base.metric K s T p x))
        (conjugateKernelMeasure S.base.metric K T p s) := by
      simp only [he]
      exact integrable_const _
    have hb := integral_mono hi
      (integrable_const (Real.exp (((Module.finrank ℝ E : ℝ) - (T - s) * Rmin) * α)))
      (fun x => (he x).trans_le hbudget)
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul] using hb
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact integral_exp_kernelPotential_le_on_interval
      S hinterval hregular hflow hK hs hT hsT p hα hR

end RicciFlow.Bamler.Structure
