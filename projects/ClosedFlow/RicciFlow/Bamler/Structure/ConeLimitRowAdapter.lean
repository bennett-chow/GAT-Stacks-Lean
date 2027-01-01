/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.UnitRegularSlab
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair

/-! # Closed source rows as metric-flow pairs on their regular kernel slab

First adapter of the shared cone-limit engine (coordination log
2026-11-28T19:35Z, layer E2): a closed unit Ricci source whose supplied
kernel slab `[kernelStart, time]` consists of regular times is a Ricci flow on
that slab, its supplied kernel is a full interval kernel there, and the
original metric flow `metricFlowOfRicciFlowOn` together with the conjugate heat
kernel based at the pole gives a metric-flow pair. Its distinguished
probabilities are exactly the original row conjugate measures, it satisfies
the compactness bounds of Bamler III, Definition 7.1 with `V = 0` and the
canonical `H_n`, and its pole slice is a single point. These are the row
inputs of the varying-interval compactness theorem (Bamler III, Theorem 7.6).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace ClosedUnitRicciSource

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The supplied kernel slab is nondegenerate and consists of regular times. -/
def HasRegularKernelSlab (X : ClosedUnitRicciSource.{u} E) : Prop :=
  X.kernelStart < X.time ∧ Icc X.kernelStart X.time ⊆ X.domain.regular

/-- On a regular kernel slab the original solution is a Ricci flow. -/
theorem isRicciFlowOn_kernelSlab (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn X.data.S.base.metric (Icc X.kernelStart X.time) :=
  X.data.isSolution.isRicciFlowOn_Icc
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular h.2)
    (h.2.trans X.domain.regular_subset) (Ioo_subset_Icc_self.trans h.2)

/-- On a regular kernel slab the supplied kernel is a full interval kernel. -/
theorem isEvolvingHeatKernelOn_kernelSlab (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) :
    IsEvolvingHeatKernelOn X.data.S.base.metric (Icc X.kernelStart X.time) X.kernel := by
  intro a b hab hsub
  have ha := (hsub (left_mem_Icc.mpr hab.le)).1
  have hb := (hsub (right_mem_Icc.mpr hab.le)).2
  exact X.isKernel.restrict
    (metricFamilyLocallySmoothOn_of_locallySmoothOn
      (X.isRicciFlowOn_kernelSlab h).metric_local_extension subset_rfl) ha hab hb

/-- The pole time is the greatest time of the kernel slab. -/
theorem isGreatest_kernelSlab (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) : IsGreatest (Icc X.kernelStart X.time) X.time :=
  isGreatest_Icc h.1.le

variable [NeZero (Module.finrank ℝ E)]

/-- The original metric flow of the row on its kernel slab, with its supplied kernel. -/
def kernelSlabFlow (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab) :
    MetricFlow.{u} (Icc X.kernelStart X.time) :=
  metricFlowOfRicciFlowOn ordConnected_Icc (X.isRicciFlowOn_kernelSlab h)
    (X.isEvolvingHeatKernelOn_kernelSlab h)

/-- The conjugate heat kernel based at the pole of the row. -/
def kernelSlabConjugate (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab) :
    (X.kernelSlabFlow h).ConjugateHeatFlow :=
  (X.kernelSlabFlow h).conjugateHeatKernelOfGreatest (X.isGreatest_kernelSlab h)
    (show X.data.M from X.data.basepoint)

/-- The metric-flow pair of the row: the support pair of the pole kernel. -/
def kernelSlabPair (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab) :
    MetricFlowPair.{u} (Icc X.kernelStart X.time) :=
  MetricFlowPair.ofConjugateHeatFlowSupport (X.kernelSlabConjugate h)

/-- The distinguished probabilities of the row flow are the original row
conjugate measures of the supplied kernel at the pole. -/
theorem kernelSlabConjugate_probability (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) (s : Icc X.kernelStart X.time) :
    ((X.kernelSlabConjugate h).probability s : Measure ((X.kernelSlabFlow h).Slice s)) =
      conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s := by
  exact (MetricFlow.conjugateHeatKernelOfGreatest_probability _ _ _ s).trans
    (metricFlowOfRicciFlowOn_kernel _ _ _ _ _)

/-- The row flow is `H_n`-concentrated. -/
theorem kernelSlabFlow_isHConcentrated (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) :
    (X.kernelSlabFlow h).IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_metricFlowOfRicciFlowOn _ _ _

/-- The row pair is defined at every time of its slab. -/
theorem kernelSlabPair_isFullyDefinedOn (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) :
    (X.kernelSlabPair h).IsFullyDefinedOn (Icc X.kernelStart X.time) :=
  MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport _ subset_rfl

/-- The row pair satisfies Bamler III, Definition 7.1, with `V = 0` and `H_n`. -/
theorem kernelSlabPair_compactnessBounds (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) {J : Set ℝ} (hJ : J ⊆ Icc X.kernelStart X.time)
    {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    (X.kernelSlabPair h).CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 b r :=
  MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    _ _ hJ (X.kernelSlabFlow_isHConcentrated h) hr hb

/-- The pole slice of the row pair is a single point. -/
theorem kernelSlabPair_hasSingletonSlice (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) : (X.kernelSlabPair h).HasSingletonSlice X.time :=
  MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest _ _

end ClosedUnitRicciSource

end RicciFlow.Bamler.Structure
