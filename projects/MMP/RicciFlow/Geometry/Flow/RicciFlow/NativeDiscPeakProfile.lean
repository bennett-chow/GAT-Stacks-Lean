/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSmoothMean

/-! # Nonnegative truncations of chart submeans -/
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

/-- Take the positive part before smoothing. The truncation
preserves the line inequality on the same compact margins. -/
def nativeDiscPeakProfileContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [MeasurableSpace N] [BorelSpace N] (D : Set N) (V : N → ℝ),
    Measurable V → (∀ x ∈ D, UpperSemicontinuousAt V x) →
    (∀ K : Set N, IsCompact K → K ⊆ D →
      ∃ R M : ℝ, 0 < R ∧ ∀ p ∈ K, ∀ z ∈ Metric.ball p R,
        z ∈ D ∧ |V z| ≤ M ∧
        V p ≤ Real.circleAverage (fun a : ℂ => V (p + a • (z - p))) 0 1) →
    ∀ (a : ℝ) (n : ℕ),
    let P := fun z => max 0 (1 + (n : ℝ) * (V z - a))
    Measurable P ∧ (∀ x ∈ D, UpperSemicontinuousAt P x) ∧
    ∀ K : Set N, IsCompact K → K ⊆ D →
      ∃ R M : ℝ, 0 < R ∧ ∀ p ∈ K, ∀ z ∈ Metric.ball p R,
        z ∈ D ∧ |P z| ≤ M ∧
        P p ≤ Real.circleAverage (fun a : ℂ => P (p + a • (z - p))) 0 1

open Metric
open private angles angle_average from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTerminalCircle

private local instance : IsFiniteMeasure angles := Real.isFiniteMeasure_restrict_Ioc _ _

private lemma peak_mean (W : ℂ → ℝ) (b a : ℝ) (n : ℕ)
    (h : b ≤ Real.circleAverage W 0 1)
    (hi : Integrable (fun θ => W (circleMap 0 1 θ)) angles) :
    max 0 (1 + (n : ℝ) * (b - a)) ≤
      Real.circleAverage (fun z => max 0 (1 + (n : ℝ) * (W z - a))) 0 1 := by
  let U := fun θ => 1 + (n : ℝ) * (W (circleMap 0 1 θ) - a)
  have hu : Integrable U angles :=
    (integrable_const _).add ((hi.sub (integrable_const a)).const_mul _)
  have hp : 0 < 2 * Real.pi := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [angle_average, mul_max_of_nonneg _ _ hp.le, mul_zero]
  refine max_le (integral_nonneg fun _ => le_max_left _ _) ?_
  have hm : (∫ θ, U θ ∂angles) ≤ ∫ θ, max 0 (U θ) ∂angles :=
    integral_mono hu ((integrable_const (0 : ℝ)).sup hu) (fun _ => le_max_right _ _)
  apply le_trans _ hm
  have hc (v : ℝ) : (∫ _ : ℝ, v ∂angles) = 2 * Real.pi * v := by
    rw [← angle_average (fun _ => v), Real.circleAverage_const]
  have ht := mul_le_mul_of_nonneg_left h hp.le
  rw [angle_average] at ht
  unfold U
  have hj : Integrable (fun θ => W (circleMap 0 1 θ) - a) angles :=
    hi.sub (integrable_const a)
  rw [integral_add (integrable_const _) (hj.const_mul _),
    integral_const_mul, integral_sub hi (integrable_const a), hc, hc]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]

/-- Positivity of the slope gives upper semicontinuity.
The averaged maximum dominates both of its affine branches. -/
theorem native_disc_peak_profile : nativeDiscPeakProfileContract := by
  intro N _ _ _ _ _ D V hm hu hK a n P
  let g := fun v : ℝ => max 0 (1 + (n : ℝ) * (v - a))
  have hg : Continuous g := by unfold g; fun_prop
  have hmono : Monotone g := by
    intro x y h
    unfold g
    gcongr
  refine ⟨hg.measurable.comp hm, ?_, ?_⟩
  · intro x hx b hb
    have ht : Tendsto g (𝓝[>] (V x)) (𝓝 (g (V x))) :=
      (hg.tendsto _).mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ c in 𝓝[>] (V x), V x < c := self_mem_nhdsWithin
    obtain ⟨c, hc, hc'⟩ := (he.and (ht.eventually (gt_mem_nhds hb))).exists
    filter_upwards [hu x hx c hc] with y hy
    exact (hmono hy.le).trans_lt hc'
  intro K hk hkd
  obtain ⟨R, M, hR, hb⟩ := hK K hk hkd
  refine ⟨R, g M, hR, ?_⟩
  intro p hp z hz
  obtain ⟨hd, hv, hi⟩ := hb p hp z hz
  have hpos : 0 ≤ P z := le_max_left _ _
  refine ⟨hd, (abs_of_nonneg hpos).trans_le (hmono (le_of_abs_le hv)), ?_⟩
  apply peak_mean (fun b => V (p + b • (z - p))) (V p) a n hi
  have hc : Continuous (fun θ => p + circleMap 0 1 θ • (z - p)) :=
    continuous_const.add ((continuous_circleMap 0 1).smul continuous_const)
  refine Integrable.of_bound (hm.comp hc.measurable).aestronglyMeasurable M ?_
  refine ae_of_all _ fun θ => (Real.norm_eq_abs _).trans_le (hb p hp _ ?_).2.1
  rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_circleMap_zero, abs_one,
    one_mul, ← dist_eq_norm, ← mem_ball]

end DifferentialGeometry.PDE.RicciFlow
end
