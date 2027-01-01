/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ImprovedL2
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # The two improved weighted estimates on the original admitted interval -/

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


/-- Both weighted estimates retain the original interval, metric and full kernel.
All slab regularity and connectedness are derived from the primary data. -/
theorem improved_weighted_L2_estimates_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T r θ α Y : ℝ} (hr : 0 < r) (hslab : Icc (T - 2 * r ^ 2) T ⊆ D.carrier)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := fun t => kernelPotential S.base.metric K t T p
    let q := fun t => normGradSqFun (S.base.metric t) (f t)
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let t₀ := T - r ^ 2
    let τ₀ := T - t₀
    ((∫ t in (T - r ^ 2)..(T - θ * r ^ 2),
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
        q t x + (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)) *
        Real.exp (2 * α * f t x) ∂ν t) ≤
      improvedL2Constant (Module.finrank ℝ E) Y * |Real.log θ|) ∧
    ((∫ x, (τ₀ * |metricScalarAt (S.base.metric t₀) x| +
      τ₀ * |laplacian (LeviCivita (S.base.metric t₀)) (S.base.metric t₀) (f t₀) x| +
      τ₀ * q t₀ x + Real.exp (α * f t₀ x) + 1) * Real.exp (2 * α * f t₀ x) ∂ν t₀) ≤
      improvedL2Constant (Module.finrank ℝ E) Y) := by
  have haT : T - 2 * r ^ 2 < T := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval haT hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric (T - 2 * r ^ 2) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hKslab := hK (T - 2 * r ^ 2) T haT hslab
  have hreg : Ioo (T - 2 * r ^ 2) T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  let : PreconnectedSpace M := hKslab.preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  exact improved_weighted_L2_estimates S hS hreg hslab hg hKslab le_rfl hr le_rfl hθ p hα hN

end RicciFlow.Bamler.Structure
