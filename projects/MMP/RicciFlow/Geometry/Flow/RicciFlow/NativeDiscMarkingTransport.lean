/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRecenter

/-! # Transport of averaging measures through a smooth chart change -/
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

/-- Transport a law through a smooth transition at every center of a compact
set. Its density bound is normalized at a single enlarged radius. -/
def nativeDiscMarkingTransportContract : Prop :=
  ∀ {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [BorelSpace A]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] (e : E ≃ₗᵢ[ℂ] A)
    (T : OpenPartialHomeomorph E E) (S : Set E), IsCompact S → S ⊆ T.source →
    (∀ x ∈ T.source, ContDiffAt ℝ 1 T x) →
    (∀ x ∈ T.target, ContDiffAt ℝ 1 T.symm x) →
    ∃ δ J : ℝ, 0 < δ ∧ 3 < J ∧ ∀ a ∈ S, ∀ r ∈ Ioo (0 : ℝ) δ,
      Metric.ball a r ⊆ T.source ∧
      ∀ K : ℝ, J ≤ K →
        let t := (K - 1) * r / 2
        let m := ρ.real (Metric.ball 0 t)
        let σ := ρ.restrict (Metric.ball 0 (t - r))
        let B := J * ρ.real (Metric.ball 0 ((K - 1) / 2))
        (∀ x ∈ Metric.ball a r, dist (T x) (T a) < t - r) ∧
        ∀ (law : Measure A) (C : ℝ), nativeDiscLaw (ρ.map e) law C →
          let F := fun w => T (e.symm (e a + r • w)) - T a
          AEMeasurable F law ∧ IsProbabilityMeasure (law.map F) ∧
            law.map F ≤ ENNReal.ofReal (C * B / m) • σ

open Metric

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [MeasurableSpace F] [BorelSpace F]

private theorem transition_jacobian (ρ : Measure F) [Measure.IsAddHaarMeasure ρ]
    (T : OpenPartialHomeomorph F F) (a : F) (r R J : ℝ)
    (hs : ball a r ⊆ T.source) (ht : ∀ x ∈ ball a r, dist (T x) (T a) < R)
    (hd : ∀ y ∈ T.target, ContDiffAt ℝ 1 T.symm y)
    (hb : ∀ y ∈ T '' ball a r, |(fderiv ℝ T.symm y).det| ≤ J) :
    (ρ.restrict (ball a r)).map (fun x => T x - T a) ≤
      ENNReal.ofReal J • ρ.restrict (ball 0 R) := by
  have hm : AEMeasurable (fun x => T x - T a) (ρ.restrict (ball a r)) :=
    ((T.continuousOn.mono hs).sub continuousOn_const).aemeasurable measurableSet_ball
  refine Measure.le_iff.mpr fun s hsm => ?_
  rw [Measure.map_apply_of_aemeasurable hm hsm, Measure.restrict_apply' measurableSet_ball,
    Measure.smul_apply, Measure.restrict_apply hsm, smul_eq_mul]
  let D := (fun y => y + -T a) ⁻¹' (s ∩ ball 0 R)
  let B := D ∩ T '' ball a r
  have hmD : MeasurableSet D :=
    (measurable_id.add_const _) (hsm.inter measurableSet_ball)
  have hmB : MeasurableSet B :=
    hmD.inter (T.isOpen_image_of_subset_source isOpen_ball hs).measurableSet
  have hin : (fun x => T x - T a) ⁻¹' s ∩ ball a r ⊆ T.symm '' B := by
    intro x hx
    refine ⟨T x, ⟨?_, mem_image_of_mem _ hx.2⟩, T.left_inv (hs hx.2)⟩
    change T x + -T a ∈ s ∩ ball 0 R
    rw [← sub_eq_add_neg]
    exact ⟨hx.1, by rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact ht x hx.2⟩
  have hbf : ∀ y ∈ B, HasFDerivWithinAt T.symm (fderiv ℝ T.symm y) B y := by
    rintro y ⟨_, x, hx, rfl⟩
    exact ((hd _ (T.map_source (hs hx))).differentiableAt one_ne_zero).hasFDerivAt
      |>.hasFDerivWithinAt
  refine (measure_mono hin).trans ((addHaar_image_le_lintegral_abs_det_fderiv ρ hmB hbf).trans ?_)
  calc
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal J ∂ρ :=
      setLIntegral_mono' hmB fun y hy => ENNReal.ofReal_le_ofReal (hb y hy.2)
    _ = ENNReal.ofReal J * ρ B := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal J * ρ D := mul_le_mul_right (measure_mono inter_subset_left) _
    _ = _ := by unfold D; rw [measure_preimage_add_right]

omit [FiniteDimensional ℂ F] in
private theorem source_law {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [MeasurableSpace A] [BorelSpace A]
    (ρ : Measure F) (e : F ≃ₗᵢ[ℂ] A) (a : F) (r : ℝ) (hr : 0 < r)
    (law : Measure A) (C : ℝ) (hl : nativeDiscLaw (ρ.map e) law C) :
    law.map (fun w => e.symm (e a + r • w)) ≤
      ENNReal.ofReal ((r ^ Module.finrank ℝ F)⁻¹ * C) • ρ.restrict (ball a r) := by
  have h := hl.2.2.2.2.2.1 (e a) (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
  have hd := (e.toLinearEquiv.restrictScalars ℝ).finrank_eq
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.coe_smul, ← hd] at h
  have hm := e.symm.continuous.measurable
  have h' := Measure.map_mono h hm
  have hf : Measurable (fun w : A => e a + r • w) := by fun_prop
  rw [Measure.map_map hm hf,
    Measure.map_smul _ hm.aemeasurable] at h'
  have he : ((ρ.map e).restrict (ball (e a) r)).map e.symm = ρ.restrict (ball a r) := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
      Measure.map_apply e.continuous.measurable ((hm hs).inter measurableSet_ball),
      Measure.restrict_apply hs]
    congr 1
    ext x
    simp only [mem_preimage, mem_inter_iff, e.symm_apply_apply, mem_ball, e.isometry.dist_eq]
  rw [he] at h'
  exact h'

private theorem transition_scale (ρ : Measure F) [Measure.IsAddHaarMeasure ρ]
    (C J r K : ℝ) (hr : 0 < r) (hK : 3 < K) (hJ : 0 ≤ J) :
    ENNReal.ofReal ((r ^ Module.finrank ℝ F)⁻¹ * C) * ENNReal.ofReal J =
      ENNReal.ofReal (C * (J * ρ.real (ball 0 ((K - 1) / 2))) /
        ρ.real (ball 0 ((K - 1) * r / 2))) := by
  have hm : 0 < ρ.real (ball 0 ((K - 1) / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos ρ _ (by linarith)).ne' measure_ball_lt_top.ne
  have he : ρ.real (ball 0 ((K - 1) * r / 2)) =
      r ^ Module.finrank ℝ F * ρ.real (ball 0 ((K - 1) / 2)) := by
    rw [show (K - 1) * r / 2 = r * ((K - 1) / 2) by ring, measureReal_def,
      Measure.addHaar_ball_mul_of_pos ρ _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  rw [he, ← ENNReal.ofReal_mul' hJ]
  congr 1
  field_simp

end

/-- The forward Lipschitz bound controls the support. The determinant of the
inverse on the image of the same compact neighborhood controls its density. -/
theorem native_disc_marking_transport : nativeDiscMarkingTransportContract := by
  intro E A _ _ _ _ _ _ _ _ _ _ ρ _ e T S hS hs ht hi
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open T.open_source hs
  let D := cthickening δ S
  have hc : IsCompact D := hS.cthickening
  have hl : LocallyLipschitzOn D T := by
    intro x hx
    obtain ⟨L, U, hu, hv⟩ := (ht _ (hsub hx)).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hu, hv⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hc
  have hf : ContinuousOn (fun y => (fderiv ℝ T.symm y).det) (T '' D) := by
    rintro y ⟨x, hx, rfl⟩
    have hm := (hi _ (T.map_source (hsub hx))).continuousAt_fderiv one_ne_zero
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp hm).continuousWithinAt
  obtain ⟨M, hM⟩ := (hc.image_of_continuousOn
    (T.continuousOn.mono hsub)).exists_bound_of_continuousOn hf
  let J : ℝ := max M (2 * L + 4)
  have hJ : 3 < J := lt_of_lt_of_le (by have := L.coe_nonneg; linarith) (le_max_right _ _)
  have hj : 0 ≤ J := by linarith
  refine ⟨δ, J, hδ, hJ, ?_⟩
  intro a ha r hr
  have hr' := hr.1
  have hb : ball a r ⊆ D := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall hr.2.le).trans (closedBall_subset_cthickening ha δ))
  have ho := hb.trans hsub
  refine ⟨ho, ?_⟩
  intro K hK t m σ B
  have hfit : ∀ x ∈ ball a r, dist (T x) (T a) < t - r := by
    intro x hx
    have hm : (2 : ℝ) * L + 4 ≤ K := (le_max_right M _).trans hK
    apply (hL.dist_le_mul x (hb hx) a (hb (mem_ball_self hr'))).trans_lt
    have h₀ := mul_le_mul_of_nonneg_left (mem_ball.mp hx).le L.coe_nonneg
    unfold t
    nlinarith [mul_le_mul_of_nonneg_right hm hr'.le]
  refine ⟨hfit, ?_⟩
  intro law C hlaw F
  let f := fun w => e.symm (e a + r • w)
  let g := fun x => T x - T a
  have hm : Measurable f := by unfold f; fun_prop
  have hg : AEMeasurable g (ρ.restrict (ball a r)) :=
    ((T.continuousOn.mono ho).sub continuousOn_const).aemeasurable measurableSet_ball
  have hsrc := source_law ρ e a r hr' law C hlaw
  have hmg := (hg.smul_measure _).mono_measure hsrc
  have hF : AEMeasurable F law := hmg.comp_measurable hm
  refine ⟨hF, (Measure.isProbabilityMeasure_map_iff hF).mpr hlaw.2.1, ?_⟩
  have hb' : ∀ y ∈ T '' ball a r, |(fderiv ℝ T.symm y).det| ≤ J := by
    intro y hy
    rw [← Real.norm_eq_abs]
    exact (hM y (image_mono hb hy)).trans (le_max_left _ _)
  have he := transition_jacobian ρ T a r (t - r) J ho hfit hi hb'
  have hpush := Measure.map_mono_of_aemeasurable hsrc (hg.smul_measure _)
  rw [Measure.map_smul _ hg, AEMeasurable.map_map_of_aemeasurable hmg hm.aemeasurable] at hpush
  refine hpush.trans ?_
  have hscl := transition_scale ρ C J r K hr' (hJ.trans_le hK) hj
  unfold B m
  rw [← hscl, ← smul_smul]
  refine Measure.le_iff.mpr fun U _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (he U) _

end DifferentialGeometry.PDE.RicciFlow
end
