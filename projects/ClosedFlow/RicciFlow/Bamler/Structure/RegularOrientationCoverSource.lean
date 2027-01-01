/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitSplitStaticReduction
import RicciFlow.Bamler.Structure.AlmostStaticLocalPullback
import RicciFlow.Bamler.Structure.StrongSplittingLocalPullback
import RicciFlow.Analysis.Heat.Evolving.OrientationCoverKernelExistence
import RicciFlow.Bamler.Regularity.CurvatureRadiusCovering
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import DifferentialGeometry.Topology.Manifold.OrientationCoverOriented

/-! # Actual closed orientation-cover rows on regular kernel slabs

The canonical metric pullback retains the ENTIRE original Ricci carrier.
Nonorientability supplies connectedness; the lifted kernel is then constructed
from the proved compact kernel theorem on the genuine regular slab. The exact
ordinary-volume two-pole identity is derived for that same kernel.

This first construction uses a common universe for the model and source.
It does not assert the unrestricted endpoint normalization producer.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (X : ClosedUnitRicciSource.{u} E) (hdim : Module.finrank ℝ E = 4)
local instance : ChartedSpace E (tangentOrientationCover (M := X.data.M) hdim) :=
  tangentOrientationChartedSpace hdim
local instance : IsManifold 𝓘(ℝ, E) ∞ (tangentOrientationCover (M := X.data.M) hdim) :=
  tangentOrientation_isManifold hdim
local instance : T2Space (tangentOrientationCover (M := X.data.M) hdim) :=
  tangentOrientationCover_t2Space hdim
local instance : CompactSpace (tangentOrientationCover (M := X.data.M) hdim) :=
  tangentOrientationCover_compactSpace hdim

/-- The canonical actual closed nonorientable double-cover source; its full
kernel is CONSTRUCTED on the regular supplied slab, with the original domain
and physical pole time unchanged. -/
def ClosedUnitRicciSource.orientationCoverOnRegularSlab
    (hno : ¬ Nonempty (ManifoldOrientation 𝓘(ℝ, E) X.data.M 4))
    (hab : X.kernelStart < X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) : ClosedUnitRicciSource.{u} E := by
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  letI := tangentOrientationCover_connected_of_nonorientable hdim
    (fun h => hno ((nonempty_manifoldOrientation_iff_exists_compatibleOrientation hdim).mpr h))
  let π := tangentOrientationProjection (M := X.data.M) hdim
  let hp := tangentOrientationProjection_isLocalDiffeomorph (M := X.data.M) hdim
  let S := X.data.S.localPullback π hp
  have hS : IsSolutionOn S := X.data.isSolution.localPullback π hp
  have hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  let q : tangentOrientationCover (M := X.data.M) hdim :=
    ⟨X.data.basepoint, ((Module.finBasis ℝ E).reindex (finCongr hdim)).orientation⟩
  exact {
    domain := X.domain
    data := {
      M := tangentOrientationCover (M := X.data.M) hdim
      topology := (DifferentialGeometry.VectorBundle.orientationCore
        (tangentBundleCore 𝓘(ℝ, E) X.data.M) hdim).toTopologicalSpace
      charted := tangentOrientationChartedSpace hdim
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := q
      S := S
      isSolution := hS }
    compact := inferInstance
    connected := inferInstance
    interval := X.interval
    regular := X.regular
    kernel := compactHeatKernel S.base.metric hab hg
    kernelStart := X.kernelStart
    time := X.time
    isKernel := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg }

/-- The actual constructed orientation-cover source has its canonical tangent
orientation, obtained internally from the covering's compatible section. -/
def ClosedUnitRicciSource.orientationCoverOnRegularSlab_orientation
    (hno : ¬ Nonempty (ManifoldOrientation 𝓘(ℝ, E) X.data.M 4))
    (hab : X.kernelStart < X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) :
    ManifoldOrientation 𝓘(ℝ, E) (X.orientationCoverOnRegularSlab hdim hno hab hJ).data.M 4 :=
  Classical.choice (exists_manifoldOrientation_of_compatibleOrientation hdim
    (tangentOrientationCanonical hdim) (tangentOrientationCanonical_compatible hdim))

/-- All fields of the unscaled orientation-cover comparison are derived,
including the full original curvature radius and both actual lifted poles. -/
def ClosedUnitRicciSource.orientationCoverOnRegularSlab_comparison
    (hno : ¬ Nonempty (ManifoldOrientation 𝓘(ℝ, E) X.data.M 4))
    (hab : X.kernelStart < X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) :
    ParabolicCoverComparison X (X.orientationCoverOnRegularSlab hdim hno hab hJ) := by
  dsimp only [ClosedUnitRicciSource.orientationCoverOnRegularSlab]
  let Y := X.orientationCoverOnRegularSlab hdim hno hab hJ
  let π := tangentOrientationProjection (M := X.data.M) hdim
  let hp := tangentOrientationProjection_isLocalDiffeomorph (M := X.data.M) hdim
  let q : tangentOrientationCover (M := X.data.M) hdim :=
    ⟨X.data.basepoint, ((Module.finBasis ℝ E).reindex (finCongr hdim)).orientation⟩
  have hpole : π q = X.data.basepoint := rfl
  have hproj : tangentOrientationProjection hdim q = X.data.basepoint := rfl
  have hLift : IsEvolvingHeatKernel (fun r => localPullMetric (X.data.S.base.metric r) π hp)
      X.kernelStart X.time Y.kernel := by
    change IsEvolvingHeatKernel (X.data.S.localPullback π hp).base.metric
      X.kernelStart X.time Y.kernel
    exact Y.isKernel
  have hclock (r : ℝ) : X.time + (r - X.time) / 1 = r := by ring
  refine {
    scale := 1
    scale_pos := zero_lt_one
    cover := π
    covering := tangentOrientationProjection_isCoveringMap hdim
    surjective := ?_
    localDiffeomorph := hp
    fibers := ?_
    pole := rfl
    time_domain := ?_
    kernel_start := hclock X.kernelStart
    metric := ?_
    radius := ?_
    kernel_lift_law := ?_ }
  · intro x
    exact ⟨⟨x, ((Module.finBasis ℝ E).reindex (finCongr hdim)).orientation⟩, rfl⟩
  · intro x
    let e : (π ⁻¹' {x}) ≃ Bool := tangentOrientationFiberEquivBool hdim x
    have hf : Finite (π ⁻¹' {x}) := Finite.of_injective e e.injective
    refine ⟨Set.finite_coe_iff.mp hf, ?_⟩
    rw [← Nat.card_coe_set_eq]
    have hh := Nat.card_congr e
    simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using hh.le
  · ext t
    change (X.time + (t - X.time) / 1 ∈ X.domain.carrier) ↔ t ∈ X.domain.carrier
    rw [hclock]
  · intro r _ y v w
    change (localPullMetric (X.data.S.base.metric r) π hp).inner y v w = _
    rw [one_mul, hclock]
    exact localPullMetric_inner (X.data.S.base.metric r) π hp y v w
  · have hh := RicciFlow.Bamler.Regularity.curvatureRadius_localPullback X.data.S π hp
      (tangentOrientationProjection_isCoveringMap hdim) q X.time
    change curvatureRadius (X.data.S.localPullback π hp) q X.time =
      ENNReal.ofReal (Real.sqrt 1) * curvatureRadius X.data.S X.data.basepoint X.time
    rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, hh, hpole]
  · refine Or.inr ⟨tangentOrientationDeck hdim q,
      tangentOrientationDeck_ne_self hdim _, rfl, ?_⟩
    intro s hs y
    have hh := IsEvolvingHeatKernel.two_pole_sum_orientation_cover hdim X.isKernel
      hLift hs.1 hs.2 le_rfl q y
    change Y.kernel q X.time y s + Y.kernel (tangentOrientationDeck hdim q) X.time y s =
      (1 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        X.kernel X.data.basepoint X.time (π y) (X.time + (s - X.time) / 1)
    simpa only [Real.one_rpow, one_mul, hclock, hproj] using hh

/-- The original unit entropy budget is preserved (and may improve) on the
same constructed lifted pole; equality of base and lifted entropies is not used. -/
theorem ClosedUnitRicciSource.entropy_le_orientationCoverOnRegularSlab
    (hno : ¬ Nonempty (ManifoldOrientation 𝓘(ℝ, E) X.data.M 4))
    (hab : X.kernelStart < X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hunit : X.kernelStart ≤ X.time - 1) :
    X.entropy ≤ (X.orientationCoverOnRegularSlab hdim hno hab hJ).entropy := by
  let Y := X.orientationCoverOnRegularSlab hdim hno hab hJ
  let π := tangentOrientationProjection (M := X.data.M) hdim
  let hp := tangentOrientationProjection_isLocalDiffeomorph (M := X.data.M) hdim
  let q : tangentOrientationCover (M := X.data.M) hdim :=
    ⟨X.data.basepoint, ((Module.finBasis ℝ E).reindex (finCongr hdim)).orientation⟩
  have hLift : IsEvolvingHeatKernel (fun r => localPullMetric (X.data.S.base.metric r) π hp)
      X.kernelStart X.time Y.kernel := by
    change IsEvolvingHeatKernel (X.data.S.localPullback π hp).base.metric
      X.kernelStart X.time Y.kernel
    exact Y.isKernel
  have hh := pointedNashEntropy_le_of_timewise_local_isometry X.isKernel hLift hunit
    (sub_lt_self _ (by norm_num : (0 : ℝ) < 1)) le_rfl hp
    (fun r _ => localPullMetric_inner (X.data.S.base.metric r) π hp) q
  change pointedNashEntropy X.data.S.base.metric X.kernel (X.time - 1) X.time
      X.data.basepoint ≤ pointedNashEntropy (fun r => localPullMetric (X.data.S.base.metric r) π hp)
        Y.kernel (X.time - 1) X.time q
  have hproj : tangentOrientationProjection hdim q = X.data.basepoint := rfl
  simpa only [hproj] using hh

/-- The actual bad row lifts with the SAME tolerance, entropy budget, full
source radius, one strong coordinate and all three literal static fields.
Neither a lifted flow nor a lifted kernel is a caller-supplied input. -/
def UnitOneSplitStaticCounterexample.orientationCoverOnRegularSlab
    {A : ℝ} (C : UnitOneSplitStaticCounterexample.{u} E A)
    (hno : ¬ Nonempty (ManifoldOrientation 𝓘(ℝ, E) C.source.data.M 4))
    (hJ : Icc C.source.kernelStart C.source.time ⊆ C.source.domain.regular) :
    UnitOneSplitStaticCounterexample.{u} E A := by
  let X := C.source
  have hab : X.kernelStart < X.time :=
    C.kernel_start_before_unit.trans_lt (sub_lt_self _ (by norm_num : (0 : ℝ) < 1))
  let Y := X.orientationCoverOnRegularSlab hdim hno hab hJ
  let π := tangentOrientationProjection (M := X.data.M) hdim
  let hp := tangentOrientationProjection_isLocalDiffeomorph (M := X.data.M) hdim
  have hLift : IsEvolvingHeatKernel (X.data.S.localPullback π hp).base.metric
      X.kernelStart X.time Y.kernel := Y.isKernel
  have hsplit : Y.oneSplit C.tolerance :=
    IsStronglySplit.localPullback π hp X.isKernel hLift C.kernel_start_before le_rfl
      ⟨C.positive, C.small⟩ (by norm_num) C.split
  have hstatic : Y.almostStatic C.tolerance :=
    IsAlmostStatic.localPullback π hp C.static X.isKernel hLift C.kernel_start_before le_rfl
  have hN : -A ≤ Y.entropy := C.entropy_lower.trans
    (X.entropy_le_orientationCoverOnRegularSlab hdim hno hab hJ C.kernel_start_before_unit)
  have hR : Y.radius = X.radius := by
    have hh := (X.orientationCoverOnRegularSlab_comparison hdim hno hab hJ).radius
    change Y.radius = ENNReal.ofReal (Real.sqrt 1) * X.radius at hh
    simpa only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] using hh
  refine ⟨C.tolerance, C.positive, C.small, Y, C.kernel_start_before, hN, hsplit, hstatic, ?_⟩
  rw [hR]
  exact C.bad_radius

/-- Lifting the actual counterexample retains its exact tolerance. -/
@[simp] theorem UnitOneSplitStaticCounterexample.orientationCoverOnRegularSlab_tolerance
    {A : ℝ} (C : UnitOneSplitStaticCounterexample.{u} E A)
    (hno : ¬ Nonempty (ManifoldOrientation 𝓘(ℝ, E) C.source.data.M 4))
    (hJ : Icc C.source.kernelStart C.source.time ⊆ C.source.domain.regular) :
    (C.orientationCoverOnRegularSlab hdim hno hJ).tolerance = C.tolerance := rfl

end RicciFlow.Bamler.Structure
