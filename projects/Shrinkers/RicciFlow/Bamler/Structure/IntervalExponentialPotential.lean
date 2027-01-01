/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ExponentialPotential
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # The sharp exponential moment at every admitted earlier time -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The original scalar lower bound controls the original kernel moment, including
an admitted initial time and both endpoint exponents. -/
theorem integral_exp_kernelPotential_le_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {s T α Rmin : ℝ} (hs : s ∈ D.carrier) (hT : T ∈ D.carrier) (hsT : s < T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    (∫ x, Real.exp (α * kernelPotential S.base.metric K s T p x)
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
      Real.exp (((Module.finrank ℝ E : ℝ) - (T - s) * Rmin) * α) := by
  have hslab : Icc s T ⊆ D.carrier := hinterval.out hs hT
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hsT hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric s T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo s T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  exact integral_exp_kernelPotential_le S hS hreg hg (hK s T hsT hslab)
    le_rfl hsT le_rfl p hα hR

end RicciFlow.Bamler.Structure
