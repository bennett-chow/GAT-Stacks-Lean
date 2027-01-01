/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCommon

/-! # Full measure holomorphic windows -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- A dense regular locus locally cut out by nonvanishing
has a single principal subopen of full measure on each chart ball. -/
def nativeDiscMarkingWindowContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] (Z : Set Y) (c : OpenPartialHomeomorph Y E)
    (U : Set E), Dense Z → IsOpen U → U ⊆ c.target →
    (∀ z ∈ U, c.symm z ∈ Z → ∃ f : E → ℂ, f z ≠ 0 ∧
      ∀ w ∈ U, ContDiffAt ℂ ∞ f w ∧ (f w ≠ 0 → c.symm w ∈ Z)) →
    ∀ y : E, ∀ s : ℝ, 0 < s → Metric.closedBall y s ⊆ U →
    letI : MeasurableSpace E := borel E
    ∃ f : E → ℂ, AnalyticOnNhd ℂ f (Metric.closedBall y s) ∧
      (∃ z ∈ Metric.ball y s, f z ≠ 0) ∧
      (∀ w ∈ U, f w ≠ 0 → c.symm w ∈ Z) ∧
      ∀ μ : Measure E, Measure.IsAddHaarMeasure μ →
        ∀ᵐ z ∂μ.restrict (Metric.ball y s), f z ≠ 0

open private zero_volume from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenFull
open Metric

/-- Choose the nonvanishing point by density, before selecting
the function and before the Haar volume is specified. -/
theorem native_disc_marking_window : nativeDiscMarkingWindowContract := by
  intro E _ _ _ Y _ Z c U hd hu ht h y s hs hb
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hy := ht (hb (mem_closedBall_self hs.le))
  have hn : c.source ∩ c ⁻¹' ball y s ∈ 𝓝 (c.symm y) :=
    inter_mem (c.open_source.mem_nhds (c.map_target hy))
      ((c.continuousAt (c.map_target hy)).preimage_mem_nhds
        (by rw [c.right_inv hy]; exact ball_mem_nhds _ hs))
  obtain ⟨x, ⟨hx, hxb⟩, hxz⟩ := mem_closure_iff_nhds.mp (hd (c.symm y)) _ hn
  have hu' : ball y s ⊆ U := ball_subset_closedBall.trans hb
  obtain ⟨f, hf, hr⟩ := h (c x) (hu' hxb) (by rwa [c.left_inv hx])
  have ha := native_disc_chart_analytic f U hu (fun z hz => (hr z hz).1)
  refine ⟨f, ha.mono hb, ⟨c x, hxb, hf⟩, fun w hw => (hr w hw).2, ?_⟩
  intro μ hμ
  let B := ball y s ∩ f ⁻¹' {0}
  have hm : MeasurableSet B := by
    have hp := (ha.continuousOn.mono hu').isOpen_inter_preimage isOpen_ball
      (isClosed_singleton (x := (0 : ℂ))).isOpen_compl
    have he : B = ball y s \ (ball y s ∩ f ⁻¹' {0}ᶜ) := by
      ext z
      simp only [B, mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff]
      tauto
    rw [he]
    exact measurableSet_ball.diff hp.measurableSet
  have hn' : μ B = 0 := zero_volume μ isOpen_ball (convex_ball _ _) hm hxb hf
    (fun z hz => (ha z (hu' hz)).differentiableAt) (fun _ h => h)
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hn')] with z hz hz'
  exact fun he => hz' ⟨hz, he⟩

end DifferentialGeometry.PDE.RicciFlow
end
