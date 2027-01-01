/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeBranchBox
import RicciFlow.Analysis.Heat.Evolving.ParabolicVitali

/-! # Charged Vitali on one actual closed row

If every bad center carries a positive-mass P-star ball whose fivefold
projected box is at most `K` times that mass, the projected bad image has
outer measure at most `K` times the total mass. The radii are chosen
pointwise; no measurability of the bad set or its image is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Charged Vitali with pointwise chosen radii on an actual closed row. -/
theorem ClosedUnitRicciSource.volume_image_le_of_charged_centers
    (X : ClosedUnitRicciSource.{u} E)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (μ : Measure (X.data.M × ℝ)) [IsFiniteMeasure μ]
    (Φ : X.data.M × ℝ → ℝ × (ℝ × ℝ)) (S : Set (X.data.M × ℝ)) (Rmax K : ℝ≥0)
    (hcenter : ∀ x ∈ S, ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ x.2 ≤ X.time ∧
      X.kernelStart ≤ x.2 - ((5 * R) ^ 2 : ℝ≥0) ∧
      0 < μ (kernelParabolicBall X.isKernel x R) ∧
      (volume.prod (volume.prod volume)) (Φ '' kernelParabolicBall X.isKernel x (5 * R)) ≤
        (K : ℝ≥0∞) * μ (kernelParabolicBall X.isKernel x R)) :
    (volume.prod (volume.prod volume)) (Φ '' S) ≤ (K : ℝ≥0∞) * μ univ := by
  classical
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time,
      ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hJ (Ioo_subset_Icc_self hr)⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  let r : X.data.M × ℝ → ℝ≥0 := fun x =>
    if hx : x ∈ S then Classical.choose (hcenter x hx) else 1
  have hr : ∀ x ∈ S, 0 < r x ∧ r x ≤ Rmax ∧ x.2 ≤ X.time ∧
      X.kernelStart ≤ x.2 - ((5 * r x) ^ 2 : ℝ≥0) ∧
      0 < μ (kernelParabolicBall X.isKernel x (r x)) ∧
      (volume.prod (volume.prod volume)) (Φ '' kernelParabolicBall X.isKernel x (5 * r x)) ≤
        (K : ℝ≥0∞) * μ (kernelParabolicBall X.isKernel x (r x)) := by
    intro x hx
    have hrx : r x = Classical.choose (hcenter x hx) := by
      simp only [r, hx, ↓reduceDIte]
    rw [hrx]
    exact Classical.choose_spec (hcenter x hx)
  exact measure_image_le_of_actual_kernelParabolicBall_charges X.isKernel hg hSR μ
    (volume.prod (volume.prod volume)) Φ S r Rmax K
    (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1) (fun x hx => (hr x hx).2.2.1)
    (fun x hx => (hr x hx).2.2.2.1) (fun x hx => (hr x hx).2.2.2.2.1)
    (fun x hx => (hr x hx).2.2.2.2.2)

end RicciFlow.Bamler.Structure
