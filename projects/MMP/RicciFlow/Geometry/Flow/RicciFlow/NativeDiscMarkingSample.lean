/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTransport

/-! # Identification of displaced samples -/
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

/-- A sample absolutely continuous in a small coordinate ball avoids the
deleted locus. Its local potential differs from the common sample plus
the frozen smooth term by at most a constant times the displacement. -/
def nativeDiscMarkingSampleContract : Prop :=
  ∀ {E A Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] (ρ : Measure E)
    [Measure.IsAddHaarMeasure ρ] (y : E) (s : ℝ) (G : E → Y) (H : Y → ℝ)
    (P v : E → ℝ) (f : E → ℂ), 0 < s → Measurable v →
    (∃ M : ℝ, ∀ x ∈ Metric.ball y s, |v x| ≤ M) →
    (∀ x ∈ Metric.ball y s, v x = H (G x) + P x) →
    (∀ x ∈ Metric.closedBall y s, ContDiffAt ℝ 1 P x) →
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → (∃ x ∈ Metric.ball y s, f x ≠ 0) →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Metric.closedBall y (s / 2),
      ∀ R ∈ Ioo (0 : ℝ) (s / 2), ∀ (law : Measure A) [IsProbabilityMeasure law] (F : A → E),
        AEMeasurable F law → law.map F ≪ ρ → (∀ᵐ z ∂law, ‖F z‖ < R) →
        let I := ∫ x, v (a + x) ∂law.map F
        I = (∫ z, v (a + F z) ∂law) ∧
        |I - P a - ∫ z, H (G (a + F z)) ∂law| ≤ L * R ∧
        ∀ (u : E → ℝ) (D : Y → ℝ), Measurable u →
          (∀ x ∈ Metric.ball y s, f x ≠ 0 → u x = D (G x)) →
          let J := ∫ x, u (a + x) ∂law.map F
          J = (∫ z, u (a + F z) ∂law) ∧ J = ∫ z, D (G (a + F z)) ∂law

open private zero_volume from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenFull
open Metric

private theorem potential_sample {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {A : Type*} [MeasurableSpace A]
    (law : Measure A) [IsProbabilityMeasure law] (X : A → F) (y a : F)
    (P v H : F → ℝ) (s L R M : ℝ) (hm : AEMeasurable X law) (hv : Measurable v)
    (hb : ∀ x ∈ ball y s, |v x| ≤ M) (he : ∀ x ∈ ball y s, v x = H x + P x)
    (hp : ContinuousOn P (ball y s)) (hx : ∀ᵐ w ∂law, X w ∈ ball y s)
    (hl : ∀ᵐ w ∂law, |P (X w) - P a| ≤ L * R) :
    |(∫ w, v (X w) ∂law) - P a - ∫ w, H (X w) ∂law| ≤ L * R := by
  classical
  have hvi : Integrable (fun w => v (X w)) law := by
    apply Integrable.of_bound (hv.comp_aemeasurable hm).aestronglyMeasurable M
    filter_upwards [hx] with w hw using (Real.norm_eq_abs _).trans_le (hb _ hw)
  have hpm : AEMeasurable (fun w => P (X w)) law := by
    have hi : Measurable ((ball y s).indicator P) :=
      hp.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_ball
    apply (hi.comp_aemeasurable hm).congr
    filter_upwards [hx] with w hw using indicator_of_mem hw _
  have hpi : Integrable (fun w => P (X w) - P a) law := by
    apply Integrable.of_bound (hpm.sub_const _).aestronglyMeasurable (L * R)
    filter_upwards [hl] with w hw using (Real.norm_eq_abs _).trans_le hw
  have heq : (fun w => H (X w)) =ᵐ[law] fun w => v (X w) - P a - (P (X w) - P a) := by
    filter_upwards [hx] with w hw
    rw [he _ hw]
    ring
  have hv' : Integrable (fun w => v (X w) - P a) law := hvi.sub (integrable_const _)
  rw [integral_congr_ae heq, integral_sub hv' hpi,
    integral_sub hvi (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_sub_cancel, ← Real.norm_eq_abs]
  have hbound : ∀ᵐ w ∂law, ‖P (X w) - P a‖ ≤ L * R := by
    simpa only [Real.norm_eq_abs] using hl
  simpa using norm_integral_le_of_norm_le_const hbound

/-- Absolute continuity avoids the translated analytic cut, including
when the center itself is singular. Freeze the smooth term at the center. -/
theorem native_disc_marking_sample : nativeDiscMarkingSampleContract := by
  intro E A Y _ _ _ _ _ _ ρ _ y s G H P v f hs hv hbd he hp hf hn
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨x, hx, hne⟩ := hn
  let B := ball y s ∩ f ⁻¹' {0}
  have hm : MeasurableSet B := by
    have ho := (hf.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage
      isOpen_ball (isClosed_singleton (x := (0 : ℂ))).isOpen_compl
    have hdiff : B = ball y s \ (ball y s ∩ f ⁻¹' {0}ᶜ) := by
      ext z
      simp only [B, mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff]
      tauto
    rw [hdiff]
    exact measurableSet_ball.diff ho.measurableSet
  have hnull : ρ B = 0 :=
    zero_volume ρ isOpen_ball (convex_ball _ _) hm hx hne
      (fun z hz => (hf z (ball_subset_closedBall hz)).differentiableAt) (fun _ h => h)
  have hpc : ContDiffOn ℝ 1 P (closedBall y s) := fun z hz => (hp z hz).contDiffWithinAt
  obtain ⟨L, hL⟩ :=
    hpc.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro a ha R hR law _ F hF hac hsmall I
  have hfit : ∀ᵐ w ∂law, a + F w ∈ ball y s := by
    filter_upwards [hsmall] with w hw
    refine mem_ball.mpr ((dist_triangle (a + F w) a y).trans_lt ?_)
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith [hR.2, mem_closedBall.mp ha]
  have hmap (u : E → ℝ) (hu : Measurable u) :
      (∫ x, u (a + x) ∂law.map F) = ∫ w, u (a + F w) ∂law :=
    integral_map hF (hu.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  refine ⟨hmap _ hv, ?_, ?_⟩
  · unfold I
    rw [hmap _ hv]
    refine potential_sample law (fun z => a + F z) y a P v (H ∘ G) s L R M
      (aemeasurable_const.add hF) hv hM he (hpc.continuousOn.mono ball_subset_closedBall) hfit ?_
    filter_upwards [hsmall, hfit] with w hw hwa
    have ha' : a ∈ closedBall y s :=
      closedBall_subset_closedBall (half_le_self hs.le) ha
    have h := hL.dist_le_mul _ (ball_subset_closedBall hwa) a ha'
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw.le L.coe_nonneg)
  · intro u D hu hD J
    refine ⟨hmap _ hu, (hmap _ hu).trans (integral_congr_ae ?_)⟩
    have hn' : law.map F ((fun z => a + z) ⁻¹' B) = 0 := by
      apply hac
      rw [measure_preimage_add, hnull]
    have hn'' := ae_of_ae_map hF (measure_eq_zero_iff_ae_notMem.mp hn')
    filter_upwards [hfit, hn''] with w hw hw'
    exact hD _ hw (fun h => hw' ⟨hw, h⟩)

end DifferentialGeometry.PDE.RicciFlow
end
