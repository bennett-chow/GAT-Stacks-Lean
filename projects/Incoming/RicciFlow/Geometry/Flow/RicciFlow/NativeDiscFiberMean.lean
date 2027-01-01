/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCircleOrder

/-! # Submean and a maximum on a fiber disc -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Remove a constant correction on a fiber disc. At a
maximum, the boundary value at parameter one agrees with
the center by upper semicontinuity and positive angular mass. -/
def nativeDiscFiberMeanContract : Prop :=
  ∀ (W Q : ℂ → ℝ) (R : ℝ), 1 < R →
    (∀ z ∈ Metric.ball (0 : ℂ) R, UpperSemicontinuousAt W z) →
    (∃ B : ℝ, ∀ z, |W z| ≤ B) →
    (∀ z ∈ Metric.ball (0 : ℂ) R, Q z = Q 0) →
    W 0 + Q 0 ≤ Real.circleAverage (fun z => W z + Q z) 0 1 →
    W 0 ≤ Real.circleAverage W 0 1 ∧
    ((∀ z ∈ Metric.sphere (0 : ℂ) 1, W z ≤ W 0) → W 1 = W 0)

open Metric
open private angles angle_average angle_mem
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTerminalCircle

private local instance : IsFiniteMeasure angles := Real.isFiniteMeasure_restrict_Ioc _ _

private lemma full_angle (f : ℝ → ℝ) (b : ℝ) (hf : UpperSemicontinuous f)
    (hi : Integrable f angles) (hb : ∀ s, f s ≤ b)
    (hl : 2 * Real.pi * b ≤ ∫ s, f s ∂angles) : f 0 = b := by
  have hc := angle_average (fun _ => b)
  rw [Real.circleAverage_const] at hc
  have ha : f ≤ᵐ[angles] fun _ => b := ae_of_all _ hb
  have he : f =ᵐ[angles] fun _ => b :=
    (integral_eq_iff_of_ae_le hi (integrable_const b) ha).mp
      (le_antisymm (integral_mono_ae hi (integrable_const b) ha) (hc.symm.trans_le hl))
  refine le_antisymm (hb 0) ?_
  by_contra! hx
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < b ∧ s ∈ Ioc (0 : ℝ) (2 * Real.pi) :=
    ((hf _ b hx).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (by positivity))
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hs : Ioo 0 r ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun _ h => (hr' h).2
  have hp : 0 < (volume : Measure ℝ) (Ioo 0 r) :=
    isOpen_Ioo.measure_pos _ (Set.nonempty_Ioo.mpr hr)
  obtain ⟨s, hsr, heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae_restrict_of_subset hs he)
  exact (hr' hsr).1.ne heq

/-- The correction has exactly its center value at all samples.
Equality in the integral forces equality almost everywhere, and
a strict drop at parameter one would persist on a short arc. -/
theorem native_disc_fiber_mean : nativeDiscFiberMeanContract := by
  intro W Q R hr hu hb hq hw
  let f := fun s => W (circleMap 0 1 s)
  have hf : UpperSemicontinuous f := fun s =>
    UpperSemicontinuousAt.comp (hu _ (angle_mem R hr s))
      (continuous_circleMap 0 1).continuousAt
  obtain ⟨B, hB⟩ := hb
  have hi : Integrable f angles := (integrable_const B).mono'
    hf.measurable.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs]
      exact hB _)
  have hp : 0 < 2 * Real.pi := by positivity
  have hc := angle_average (fun _ => Q 0)
  rw [Real.circleAverage_const] at hc
  have h := mul_le_mul_of_nonneg_left hw hp.le
  rw [mul_add, angle_average, hc] at h
  have he : (fun s => W (circleMap 0 1 s) + Q (circleMap 0 1 s)) =
      fun s => f s + Q 0 := funext fun s => congrArg (f s + ·) (hq _ (angle_mem R hr s))
  rw [he, integral_add hi (integrable_const (Q 0))] at h
  have hlo := le_of_add_le_add_right h
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [angle_average]
    exact hlo
  intro hmax
  have hle (s) : f s ≤ W 0 := hmax _ (by
    simp only [mem_sphere, dist_zero_right, norm_circleMap_zero, abs_one])
  simpa only [f, circleMap, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, zero_add] using full_angle f (W 0) hf hi hle hlo

end DifferentialGeometry.PDE.RicciFlow
end
