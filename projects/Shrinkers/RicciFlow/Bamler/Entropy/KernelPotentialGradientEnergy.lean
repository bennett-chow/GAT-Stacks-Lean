/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Geometry.Operator.Gradient.ZeroDimension
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Gradient energy of the actual earlier-variable kernel potential

The sharp pointed Perelman energy and a scalar lower bound control the
potential gradient. Dimension zero is retained by its canonical vanishing.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A scalar lower bound on the actual earlier slice gives the potential
gradient-energy bound for every dimension and every signed lower bound.
There is no supplied target-energy, entropy, selfsimilarity or staticity premise. -/
theorem kernelPotential_gradient_energy_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s T Rmin : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier) (p : M)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    (∫ x, normGradSqFun (S.base.metric s) (kernelPotential S.base.metric K s T p) x
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (T - s)) - Rmin := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hR0 := hR p
    rw [metricScalarAt_eq_zero_of_finrank_eq_zero _ hn] at hR0
    simp only [normGradSqFun_eq_zero_of_finrank_eq_zero hn, integral_zero, hn,
      Nat.cast_zero, zero_div, zero_sub]
    exact neg_nonneg.mpr hR0
  · exact kernelPotential_energy_le_of_target_energy hK has hsT hTb p Rmin hR
      (kernelPotential_target_energy_le S hS hK hg has hsT hTb hflow hcarrier
        (Nat.pos_of_ne_zero hn) p)

end RicciFlow.Bamler.Entropy
