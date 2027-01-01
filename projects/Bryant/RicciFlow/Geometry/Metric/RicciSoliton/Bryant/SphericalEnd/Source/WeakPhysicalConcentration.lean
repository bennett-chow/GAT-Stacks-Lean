/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakPhysicalKernelExistence
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingConcentration
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-! # Four-dimensional concentration for the original metric-flow kernel

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 3.36(B)
in the journal version, gives the independent-pair variance bound for a smooth
super Ricci flow. We apply the result on regular physical time slabs of the
closed source and identify its distance and both probability rows with those
in the source presentation used by the singularity-model blow-ups.
-/

open Set Filter MeasureTheory Bamler Bamler.SmoothFlow ProbabilityTheory
open Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Topology ContDiff Manifold ENNReal NNReal

noncomputable section
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- The dimensional variance inequality on every pair of interior physical
times, expressed with the two *original* metric-flow transition measures. -/
theorem ClosedFlowSource.physical_kernel_variance_le (S : ClosedFlowSource.{u})
    (s t : Ico 0 S.endTime) (hs : 0 < (s : ℝ)) (hst : s < t)
    (x y : S.flow.Slice t) :
    metricVariance (S.flow.kernel s t hst.le x) (S.flow.kernel s t hst.le y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((bamlerHn 4 : ℝ) * ((t : ℝ) - s)) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace t x
  let : SecondCountableTopology S.Space := (S.coords t).isEmbedding.secondCountableTopology
  let g := S.solution.family.metric
  obtain ⟨K,hK,hrow⟩ := S.exists_identified_physical_kernel s t hs hst x
  have hdom : Icc (s : ℝ) t ⊆ (RealTimeInterval.closedOpen 0 S.endTime S.positiveTime).carrier :=
    fun _ h => ⟨hs.le.trans h.1, h.2.trans_lt t.property.2⟩
  have hreg : Ioo (s : ℝ) t ⊆ (RealTimeInterval.closedOpen 0 S.endTime S.positiveTime).regular :=
    fun _ h => ⟨hs.trans h.1, h.2.trans t.property.2⟩
  have hg : MetricFamilySmoothOn (RealTimeInterval.closed s t hst.le) g :=
    (isSolutionOn_timeRestrict (D' := RealTimeInterval.closed s t hst.le)
      S.solves hdom hreg).smoothMetric
  have hsuper : IsSuperRicciFlowOn g (Ioo (s:ℝ) t) := by
    apply isSuperRicciFlowOn_of_hasDerivWithinAt_eq
    intro u hu p v
    have hd := S.solves.equation ⟨u,hreg hu⟩ p v v
    simpa only [g, SolutionOn.family_metric, RicciAtFamily.toTensorField, SolutionOn.ricciAt,
      SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using
      hd.mono (Ioo_subset_Icc_self.trans hdom)
  let e (r : Ico 0 S.endTime) (z : S.flow.Slice r) : RiemannianSlice (g r) :=
    RiemannianSlice.ofManifold (g r) ((S.coords r).symm z)
  have hi (r : Ico 0 S.endTime) : Isometry (e r) := by
    intro p q
    rw [RiemannianSlice.edist_eq]
    simpa [e, g, SolutionOn.family_metric] using
      (S.presentation.distance r ((S.coords r).symm p) ((S.coords r).symm q)).symm
  have he (p : S.flow.Slice t) : (S.flow.kernel s t hst.le p).map (e s) =
      (timeKernel (sliceVolume g) K s t ((S.coords t).symm p) :
        Measure (RiemannianSlice (g s))) := by
    have hr := congrArg ProbabilityMeasure.toMeasure
      (hrow s t le_rfl hst le_rfl ((S.coords t).symm p))
    have hr' : (S.flow.kernel s t hst.le p).map (S.coords s).symm =
        conjugateKernelMeasure g K t ((S.coords t).symm p) s := by
      simpa [g, transitionProbabilityIn, MetricFlow.kernelProbability] using hr
    change (S.flow.kernel s t hst.le p).map (S.coords s).symm = _
    rw [hr', conjugateKernelMeasure_of_lt _ _ hst, timeKernel_of_lt _ _ hst]
    ext A hA
    rw [densityKernel_apply _ (hK.smooth.contMDiff_spatial le_rfl hst le_rfl).continuous.measurable
      _ A, withDensity_apply _ hA]
  have hv := metricVariance_timeKernel_le hst.le hg hK hsuper le_rfl hst le_rfl
    ((S.coords t).symm x) ((S.coords t).symm y)
  rw [← he x, ← he y, metricVariance_map_isometry _ _ (hi s)] at hv
  simpa only [← show edist (e t x) (e t y) = edist x y from hi t x y,
    Euc, finrank_euclideanSpace_fin] using hv

/-- All regular times of the compact source carry the dimension-four
concentration constant, uniformly even as the physical endpoints are approached. -/
theorem ClosedFlowSource.isHConcentrated_regular (S : ClosedFlowSource.{u}) :
    (S.flow.restrict (Ioo_subset_Ico_self : Ioo 0 S.endTime ⊆ _)).IsHConcentrated (bamlerHn 4) := by
  intro s t hst x y
  rcases hst.lt_or_eq with h | rfl
  · exact S.physical_kernel_variance_le ⟨s,Ioo_subset_Ico_self s.2⟩
      ⟨t,Ioo_subset_Ico_self t.2⟩ s.2.1 h x y
  · rw [(S.flow.restrict Ioo_subset_Ico_self).kernel_refl, Kernel.id_apply, Kernel.id_apply,
      metricVariance_dirac_dirac]
    exact le_self_add

end BryantBlueprint
