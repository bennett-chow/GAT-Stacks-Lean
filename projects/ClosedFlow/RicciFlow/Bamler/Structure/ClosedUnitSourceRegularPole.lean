/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedUnitSourceScaling
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Analysis.Heat.Evolving.KernelOverlapUniqueness
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # A new regular pole on the unchanged full closed Ricci source

The Ricci solution, carrier and spatial pole are unchanged. Only the earlier
kernel start and terminal time are selected inside the regular set. The kernel
is constructed there and agrees with the original supplied kernel on the exact
common positive-gap domain, without controlling either kernel outside its slab.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

/-- Construct the genuine regular-slab kernel at a new physical pole time,
retaining the entire original Ricci solution and carrier. -/
def ClosedUnitRicciSource.atRegularPole (X : ClosedUnitRicciSource.{u} E)
    (a T : ℝ) (haT : a < T) (hJ : Icc a T ⊆ X.domain.regular) :
    ClosedUnitRicciSource.{u} E where
  domain := X.domain
  data := X.data
  compact := X.compact
  connected := X.connected
  interval := X.interval
  regular := X.regular
  kernel := compactHeatKernel X.data.S.base.metric haT
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ)
  kernelStart := a
  time := T
  isKernel := isEvolvingHeatKernel_compactHeatKernel X.data.S.base.metric haT
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ)

/-- The constructed kernel at the new pole is identified with the original
supplied density on the WHOLE new positive-gap slab when it lies in the old one. -/
theorem ClosedUnitRicciSource.atRegularPole_kernel_eq
    (X : ClosedUnitRicciSource.{u} E) (a T : ℝ) (haT : a < T)
    (hJ : Icc a T ⊆ X.domain.regular) (ha : X.kernelStart ≤ a) (hT : T ≤ X.time)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htT : t ≤ T) (p y : X.data.M) :
    (X.atRegularPole a T haT hJ).kernel p t y s = X.kernel p t y s := by
  have hh := X.isKernel.eqOn_overlap (X.atRegularPole a T haT hJ).isKernel
  exact (hh (x := ((t, p), (s, y)))
    ⟨max_le (ha.trans has) has, hst, le_min (htT.trans hT) htT⟩).symm

/-- The actual new conjugate measure is the supplied original measure at its
new pole time; the earlier Riemannian volume is exactly the same. -/
theorem ClosedUnitRicciSource.atRegularPole_conjugateKernelMeasure_eq
    (X : ClosedUnitRicciSource.{u} E) (a T : ℝ) (haT : a < T)
    (hJ : Icc a T ⊆ X.domain.regular) (ha : X.kernelStart ≤ a) (hT : T ≤ X.time)
    {s : ℝ} (has : a ≤ s) (hsT : s < T) (p : X.data.M) :
    conjugateKernelMeasure X.data.S.base.metric (X.atRegularPole a T haT hJ).kernel T p s =
      conjugateKernelMeasure X.data.S.base.metric X.kernel T p s :=
  conjugateKernelMeasure_eq_of_kernel_row_eq X.data.S.base.metric
    (fun y => X.atRegularPole_kernel_eq a T haT hJ ha hT has hsT le_rfl p y)

/-- A regular original kernel slab remains regular on the entire canonically
rescaled kernel slab. The original carrier is never truncated. -/
theorem ClosedUnitRicciSource.parabolicAtPole_regular_slab
    (X : ClosedUnitRicciSource.{u} E) (c : ℝ) (hc : 0 < c) (hT : X.time ∈ X.domain.carrier)
    (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) :
    Icc (X.parabolicAtPole c hc hT hab hg).kernelStart
      (X.parabolicAtPole c hc hT hab hg).time ⊆
      (X.parabolicAtPole c hc hT hab hg).domain.regular := by
  intro t ht
  change X.time + t / c ∈ X.domain.regular
  apply hJ
  have hl : c * (X.kernelStart - X.time) ≤ t := ht.1
  have hu : t ≤ 0 := ht.2
  have hl' := div_le_div_of_nonneg_right hl hc.le
  rw [mul_div_cancel_left₀ _ hc.ne'] at hl'
  have hu' := div_le_div_of_nonneg_right hu hc.le
  rw [zero_div] at hu'
  constructor <;> linarith only [hl', hu']

end RicciFlow.Bamler.Structure
