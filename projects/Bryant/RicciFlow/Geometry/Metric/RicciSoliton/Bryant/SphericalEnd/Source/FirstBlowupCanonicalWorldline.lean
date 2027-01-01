/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSmoothConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric
import RicciFlow.Bamler.Spacetime.ChartWorldlineSynchronization
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartContinuity

/-! # A common canonical spatial gauge throughout each first-limit parabolic chart -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

include H hB he in
/-- Coordinates of a strict-past regular chart in the canonical steady flow do
not depend on the time along a worldline. Equivalently, its original stationary
coordinates at two different times differ by the actual gradient soliton action. -/
theorem firstBlowup_canonical_worldline (φ : (Q).flow.RegularChart)
    {c d : ℝ} (hφ : Icc c d ⊆ φ.openTimes) (hd : d < b)
    (x : φ.Carrier) (s t : Icc c d) :
    letI := H.connected
    let γ (r : Icc c d) : M := (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady r).symm
      ((e ⟨r, P.subset (hW (φ.times_subset (hφ r.2).1))⟩).symm (φ.slice ⟨r, (hφ r.2).1⟩ x).val)
    γ s = γ t := by
  let := H.connected
  intro γ
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let ψ := P.closedPointedPastRegularChart hb q hW hT (H.physicalCanonicalRegularChart hB hdom e he)
  have hconc := S.isHConcentrated_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  have hTI : (Q).flow.TransitionsTimeIndependent :=
    transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
      ((MetricFlow.IsHConcentrated.restrict P.flow hconc hW).restrictSupport ν)
  have hψ (r : ℝ) (hr : r ∈ Icc c d) : r ∈ ψ.openTimes := by
    have hrab := φ.times_subset (hφ hr).1
    have hrb := hr.2.trans_lt hd
    have hr₀ := P.subset (hW hrab)
    refine ⟨⟨hr₀, hrab.1, hrb⟩, ?_⟩
    exact mem_nhdsWithin_of_mem_nhds (inter_mem (isOpen_Iio.mem_nhds hr₀)
      (isOpen_Ioo.mem_nhds (show r ∈ Ioo a b from ⟨hrab.1, hrb⟩)))
  apply hTI.chart_worldline_eq φ ψ hφ hψ x γ _ s t
  intro r
  apply congrArg (fun y : (Q).flow.Slice ⟨r, φ.times_subset (hφ r.2).1⟩ =>
    (⟨⟨r, φ.times_subset (hφ r.2).1⟩, y⟩ : (Q).flow.SpaceTime))
  apply Subtype.ext
  let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady r
  let τ : Iio (0 : ℝ) := ⟨r, P.subset (hW (φ.times_subset (hφ r.2).1))⟩
  let σ : φ.times := ⟨r, (hφ r.2).1⟩
  change (φ.slice σ x).val = e τ (Φ (Φ.symm ((e τ).symm (φ.slice σ x).val)))
  exact ((congrArg (e τ) (Φ.apply_symm_apply _)).trans ((e τ).apply_symm_apply _)).symm

include H hB he in
/-- The spatial embedding into the canonical steady manifold chosen at one time
pulls back the canonical metric correctly at every time in the same chart slab. -/
theorem firstBlowup_canonical_metric_in_fixed_chart (φ : (Q).flow.RegularChart)
    {c d : ℝ} (hφ : Icc c d ⊆ φ.openTimes) (hd : d < b)
    (x : φ.Carrier) (r : Icc c d) :
    letI := H.connected
    let π (s : Icc c d) (z : φ.Carrier) : M :=
      (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady s).symm
        ((e ⟨s, P.subset (hW (φ.times_subset (hφ s.2).1))⟩).symm
        (φ.slice ⟨s, (hφ s.2).1⟩ z).val)
    Function.Injective (π r) ∧ ∃ h : IsLocalDiffeomorph (𝓡 φ.dim) I₄ ∞ (π r),
      ∀ s : Icc c d, localPullMetric (canonicalMetricFamily g (-f) 0 H.complete H.steady s)
        (π r) h = φ.metric s := by
  let := H.connected
  intro π
  have hconst (s : Icc c d) : π s = π r := funext fun z =>
    H.firstBlowup_canonical_worldline hB hdom e he hb q hW hT φ hφ hd z s r
  have hpi (s : Icc c d) : Function.Injective (π r) ∧
      ∃ h : IsLocalDiffeomorph (𝓡 φ.dim) I₄ ∞ (π r),
        localPullMetric (canonicalMetricFamily g (-f) 0 H.complete H.steady s) (π r) h =
          φ.metric s := by
    rw [← hconst s]
    let τ : Iio (0 : ℝ) := ⟨s, P.subset (hW (φ.times_subset (hφ s.2).1))⟩
    let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady s
    let σ : φ.times := ⟨s, (hφ s.2).1⟩
    obtain ⟨hdim, hi, _⟩ := H.limitChart_pullMetric hB hdom e he hb q hW hT φ σ
      (s.2.2.trans_lt hd) x
    apply chart_pullMetric φ _ σ (π s) hdim (Φ.symm.injective.comp hi)
    intro x y
    have h := (H.physicalCanonicalCoordinates_edist hdom e he τ (π s x) (π s y)).symm
    have hv (z : φ.Carrier) : e τ (Φ (π s z)) = (φ.slice σ z).val :=
      (congrArg (e τ) (Φ.apply_symm_apply _)).trans ((e τ).apply_symm_apply _)
    exact h.trans (congrArg₂ (fun v w : (P.flow.restrict hdom).Slice τ => edist v w) (hv x) (hv y))
  exact ⟨(hpi r).1, (hpi r).2.choose, fun s => (hpi s).2.choose_spec⟩

end BryantBlueprint.SmoothCylindricalModel
