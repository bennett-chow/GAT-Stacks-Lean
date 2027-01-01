/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonL1Threshold
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Scalar soliton L1 control at the earliest original admitted slice -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original full kernel and Ricci data supply every analytic slab input. -/
theorem integral_abs_scalar_defect_le_of_W_near_constant_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T τ₀ Y W δ : ℝ} (hτ₀ : 0 < τ₀)
    (hslab : Icc (T - τ₀) T ⊆ D.carrier) (p : M)
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) (hW : W ∈ Icc (-Y) 0)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p)
    (hnear : ∀ τ ∈ Icc (δ * τ₀) τ₀,
      |densityWEntropy (S.base.metric (T - τ)) τ (fun x => K p T x (T - τ)) - W| ≤ δ) :
    (∫ x, |perelmanDifferentialBracket (S.base.metric (T - τ₀)) τ₀
      (kernelPotential S.base.metric K (T - τ₀) T p) x - W|
      ∂conjugateKernelMeasure S.base.metric K T p (T - τ₀)) ≤
        scalarSolitonL1Error (Module.finrank ℝ E) Y δ := by
  have haT : T - τ₀ < T := sub_lt_self T hτ₀
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval haT hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric (T - τ₀) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hKslab := hK (T - τ₀) T haT hslab
  have hreg : Ioo (T - τ₀) T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  let : PreconnectedSpace M := hKslab.preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  exact integral_abs_scalar_defect_le_of_W_near_constant S hS hreg hslab hg hKslab
    le_rfl hτ₀ le_rfl p hδ hW hN hnear

end RicciFlow.Bamler.Structure
