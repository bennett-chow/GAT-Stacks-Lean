/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSample

/-! # Two laws in a common marking chart -/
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

/-- Compare the source displacement and its pushforward in one normalization.
Both displacement laws are absolutely continuous, and both clocks are the
same positive radius. The coordinate change preserves the underlying point. -/
def nativeDiscMarkingPairContract : Prop :=
  ∀ {E A Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [BorelSpace A]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] (e : E ≃ₗᵢ[ℂ] A)
    (T : E → E) (Q₁ Q₂ : E → Y) (a b : E) (r J K : ℝ), 0 < r →
    1 ≤ J → 5 ≤ K →
    let t := (K - 1) * r / 2
    let m := ρ.real (Metric.ball 0 t)
    let σ := ρ.restrict (Metric.ball 0 (t - r))
    let B := J * ρ.real (Metric.ball 0 ((K - 1) / 2))
    (∀ x ∈ Metric.ball b r, Q₁ (T x) = Q₂ x ∧ dist (T x) a < t - r) →
    ∀ (law : Measure A) (C : ℝ), nativeDiscLaw (ρ.map e) law C →
      let S := fun z => e.symm (r • z)
      let F := fun z => T (e.symm (e b + r • z)) - a
      AEMeasurable F law → law.map F ≤ ENNReal.ofReal (C * B / m) • σ →
      AEMeasurable S law ∧ IsProbabilityMeasure (law.map S) ∧ IsProbabilityMeasure (law.map F) ∧
      law.map S ≤ ENNReal.ofReal (C * B / m) • σ ∧ law.map S ≪ ρ ∧ law.map F ≪ ρ ∧
      (∀ᵐ z ∂law, ‖S z‖ < K * r) ∧ (∀ᵐ z ∂law, ‖F z‖ < K * r) ∧
      ∀ᵐ z ∂law, Q₁ (a + F z) = Q₂ (b + S z)

open private source_law transition_scale from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTransport
open Metric

/-- Both laws fit inside the same ball with the same density coefficient.
The harmless values off the domain of the transition are never sampled. -/
theorem native_disc_marking_pair : nativeDiscMarkingPairContract := by
  intro E A Y _ _ _ _ _ _ _ _ _ _ ρ _ e T Q₁ Q₂ a b r J K hr hJ hK t m σ B hT
    law C hl S F hf hdom
  have hm : AEMeasurable S law := by unfold S; fun_prop
  have h₀ : 3 < K := by linarith
  have h₁ : 0 < J := by linarith
  have h₂ : r ≤ t - r := by unfold t; nlinarith
  have h₃ : t - r < K * r := by unfold t; nlinarith
  have hd : law.map S ≤ ENNReal.ofReal (C * B / m) • σ := by
    have h := source_law ρ e 0 r hr law C hl
    simp only [e.map_zero, zero_add] at h
    refine h.trans ?_
    unfold B m
    rw [← transition_scale ρ C J r K hr h₀ h₁.le, ← smul_smul]
    refine Measure.le_iff.mpr fun s _ => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    apply mul_le_mul_right
    have hle : ρ.restrict (ball 0 r) ≤ σ := Measure.restrict_mono_set _ (ball_subset_ball h₂)
    refine (hle s).trans ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left (by simp) (by simpa using ENNReal.ofReal_le_ofReal hJ)
  have hs : law.map S ≪ ρ :=
    (Measure.absolutelyContinuous_of_le_smul hd).trans Measure.absolutelyContinuous_restrict
  have ht : law.map F ≪ ρ :=
    (Measure.absolutelyContinuous_of_le_smul hdom).trans Measure.absolutelyContinuous_restrict
  have hr' : ∀ᵐ z ∂law, ‖S z‖ < r := by
    filter_upwards [hl.2.2.2.1] with z hz
    simp only [S, e.symm.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hz
  have hfit : ∀ᵐ z ∂law, ‖F z‖ < K * r ∧ Q₁ (a + F z) = Q₂ (b + S z) := by
    filter_upwards [hr'] with z hz
    obtain ⟨hx, hy⟩ := hT (b + S z) (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])
    have he : F z = T (b + S z) - a := by
      simp only [F, S, map_add, e.symm_apply_apply]
    rw [he, ← dist_eq_norm, add_comm a, sub_add_cancel]
    exact ⟨hy.trans h₃, hx⟩
  exact ⟨hm, (Measure.isProbabilityMeasure_map_iff hm).mpr hl.2.1,
    (Measure.isProbabilityMeasure_map_iff hf).mpr hl.2.1, hd, hs, ht,
    hr'.mono fun _ hz => hz.trans_le (h₂.trans h₃.le), hfit.mono fun _ h => h.1,
    hfit.mono fun _ h => h.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
