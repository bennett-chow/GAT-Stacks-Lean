/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingEnergy

/-! # Recentering at a singular coordinate -/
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

/-- Recenter the full chart, including the inverse and the potential, at
a possibly singular point. Recover all translated circle and metric tests. -/
def nativeDiscMarkingRecenterContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {W : Type*} [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℝ, E) ∞ W]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) W) (G : E → W)
    (f : E → ℂ) (v : E → ℝ) (y : E) (s : ℝ),
    letI : MeasurableSpace E := borel E
    let B := Metric.ball y s
    Measurable v → (∃ M : ℝ, ∀ z ∈ B, |v z| ≤ M) →
    (∀ z ∈ B, UpperSemicontinuousAt v z) →
    (∀ x d : E, ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ B) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) →
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → (∃ p ∈ B, f p ≠ 0) →
    (∀ z ∈ B, f z ≠ 0 → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 G z ∧ ContDiffAt ℝ 2 v z ∧
      ∀ w : E, let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G z w
               h.inner (G z) d d = nativeDiscLevi v z w) →
    ∀ (a : E) (R : ℝ), 0 < R → Metric.closedBall a R ⊆ B →
      let g := fun z => f (a + z)
      let V := fun z => v (a + z)
      let F := fun z => G (a + z)
      Measurable V ∧ (∃ M : ℝ, ∀ z, ‖z‖ ≤ R → |V z| ≤ M) ∧
      UpperSemicontinuousOn V (Metric.closedBall 0 R) ∧
      (∀ (x d : E) (c : ℂ) (t : ℝ), 0 < t → ‖x + c • d‖ + t * ‖d‖ ≤ R →
        CircleIntegrable (fun w => V (x + w • d)) c t ∧
        V (x + c • d) ≤ Real.circleAverage (fun w => V (x + w • d)) c t) ∧
      AnalyticOnNhd ℂ g (Metric.closedBall 0 R) ∧
      (∀ t : ℝ, 0 < t → ∃ p ∈ Metric.ball (0 : E) t, g p ≠ 0) ∧
      ∀ z : E, ‖z‖ < R → g z ≠ 0 →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 F z ∧ ContDiffAt ℝ 2 V z ∧
        ∀ w : E, let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F z w
                 h.inner (F z) d d = nativeDiscLevi V z w

open Metric

private theorem shifted_mean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [MeasurableSpace F] [BorelSpace F] (v : F → ℝ) (R M : ℝ)
    (hm : Measurable v) (hb : ∀ z, ‖z‖ ≤ R → |v z| ≤ M)
    (hs : ∀ x d : F, ∀ t : ℝ, 0 < t →
      (∀ z ∈ closedBall (0 : ℂ) t, ‖x + z • d‖ ≤ R) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 t)
    (x d : F) (c : ℂ) (t : ℝ) (ht : 0 < t) (h : ‖x + c • d‖ + t * ‖d‖ ≤ R) :
    CircleIntegrable (fun w => v (x + w • d)) c t ∧
    v (x + c • d) ≤ Real.circleAverage (fun w => v (x + w • d)) c t := by
  have hsub (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) t) : ‖x + c • d + z • d‖ ≤ R := by
    rw [mem_closedBall, dist_zero_right] at hz
    refine (norm_add_le _ _).trans (le_trans ?_ h)
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hi : CircleIntegrable (fun z : ℂ => v (x + c • d + z • d)) 0 t := by
    rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    have hm' : Measurable (fun θ : ℝ => v (x + c • d + circleMap 0 t θ • d)) :=
      hm.comp (continuous_const.add ((continuous_circleMap _ _).smul continuous_const)).measurable
    exact Integrable.of_bound hm'.aestronglyMeasurable M (ae_of_all _ fun θ =>
      (Real.norm_eq_abs _).trans_le (hb _ (hsub _ (circleMap_mem_closedBall _ ht.le θ))))
  have he (z : ℂ) : x + (z + c) • d = x + c • d + z • d := by
    rw [add_comm z c, add_smul, add_assoc]
  constructor
  · rw [circleIntegrable_def] at hi ⊢
    have ht' (θ : ℝ) : circleMap c t θ = circleMap 0 t θ + c := by
      simp only [circleMap, zero_add, add_comm c]
    simpa only [ht', he] using hi
  · have h' := hs _ _ t ht hsub
    rw [Real.circleAverage_fun_sub hi (circleIntegrable_const _ _ _),
      Real.circleAverage_const] at h'
    rw [← Real.circleAverage_map_add_const]
    simpa only [he] using sub_nonneg.mp h'

/-- Translation preserves the metric and changes neither the directions
nor the radius in the circle inequality. Analytic uniqueness supplies a
regular test point without assuming regularity of the new center. -/
theorem native_disc_marking_recenter : nativeDiscMarkingRecenterContract := by
  intro E _ _ _ W _ _ _ h G f v y s B hv hbd hsc hc hf hn hmet a R hR hsub g V F
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨M, hM⟩ := hbd
  let T := fun z => a + z
  have ht : ContDiff ℂ ∞ T := contDiff_const.add contDiff_id
  have hmem (z) (hz : ‖z‖ ≤ R) : a + z ∈ B :=
    hsub (by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have hm : Measurable V := hv.comp ht.continuous.measurable
  have hb (z) (hz : ‖z‖ ≤ R) : |V z| ≤ M := hM _ (hmem z hz)
  refine ⟨hm, ⟨M, hb⟩, ?_, shifted_mean V R M hm hb ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have hu : UpperSemicontinuousAt V z := (hsc _ (hmem z hz)).comp ht.continuous.continuousAt
    exact hu.upperSemicontinuousWithinAt _
  · intro x d t ht' hdisc
    have he := hc (a + x) d t ht' (fun z hz => by
      rw [add_assoc]
      exact hmem _ (hdisc z hz))
    simpa only [V, add_assoc] using he
  · intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (hf _ (ball_subset_closedBall (hmem z hz))).comp
      (analyticAt_const.add analyticAt_id)
  · intro t ht'
    by_contra! hz
    have ha : a ∈ closedBall y s :=
      ball_subset_closedBall (hsub (mem_closedBall_self hR.le))
    have he : f =ᶠ[𝓝 a] (fun _ => 0) := by
      filter_upwards [ball_mem_nhds a ht'] with z hza
      have hzero := hz (z - a) (by rwa [mem_ball, dist_zero_right, ← dist_eq_norm])
      simpa only [g, add_comm a, sub_add_cancel] using hzero
    obtain ⟨z, hzb, hne⟩ := hn
    exact hne (hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_closedBall _ _).isPreconnected ha he (ball_subset_closedBall hzb))
  · intro z hz hne
    obtain ⟨hG, hV, h₁⟩ := hmet _ (hmem z hz.le) hne
    obtain ⟨h₂, h₃⟩ := native_disc_pullback T v z (ht.of_le (by simp)).contDiffAt hV
    have hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 T z :=
      contMDiffAt_iff_contDiffAt.mpr ((ht.restrict_scalars ℝ).of_le (by simp)).contDiffAt
    refine ⟨hG.comp z hh, h₂, fun w => ?_⟩
    have hcomp := mfderiv_comp z (hG.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, (ht.differentiable (by simp) z).fderiv_restrictScalars ℝ] at hcomp
    change h.inner (G (T z)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (G ∘ T) z w)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (G ∘ T) z w) =
      nativeDiscLevi (v ∘ T) z w
    rw [hcomp, h₃]
    exact h₁ _

end DifferentialGeometry.PDE.RicciFlow
end
