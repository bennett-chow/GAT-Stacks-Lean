/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactInitialLift
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Strong time derivative recovered by dense scalar tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The weakly continuous values are the actual primitive. Each scalar
test may use its own exceptional set for identifying the derivative.
Interior differentiability of the tests is required at every interior time. -/
def nativeTestedPrimitiveContract : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ (v : ℕ → H), DenseRange v →
    ∀ (u D : ℝ → H) (G : ℝ → ℝ), IntegrableOn G (Ioo 0 T) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖D t‖ ^ 2 ≤ G t) →
      (∀ i,
        let f := fun t => ⟪v i, u t⟫_ℝ
        ContinuousOn f (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), deriv f t = ⟪v i, D t⟫_ℝ) →
      MemLp D 2 (timeMeasure T) ∧ AbsolutelyContinuousOnInterval u 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t = u 0 + ∫ r in (0 : ℝ)..t, D r) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt u (D t) t

private lemma measurable_tests (T : ℝ) (v : ℕ → H) (hv : DenseRange v) (D : ℝ → H)
    (hd : ∀ i, AEStronglyMeasurable (fun t => ⟪v i, D t⟫_ℝ) (timeMeasure T)) :
    AEStronglyMeasurable D (timeMeasure T) := by
  let : TopologicalSpace.SeparableSpace H := TopologicalSpace.SeparableSpace.of_denseRange v hv
  have hm (x : H) : AEStronglyMeasurable (fun t => ⟪D t, x⟫_ℝ) (timeMeasure T) := by
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp (hv x)
    have hi (i : ℕ) : AEStronglyMeasurable (fun t => ⟪D t, y i⟫_ℝ) (timeMeasure T) := by
      obtain ⟨j, hj⟩ := hy i
      rw [← hj]
      exact (hd j).congr (ae_of_all _ fun _ => real_inner_comm _ _)
    exact aestronglyMeasurable_of_tendsto_ae atTop hi
      (ae_of_all _ fun _ => tendsto_const_nhds.inner hlim)
  have hh := dualRepresentative_aestronglyMeasurable_of_apply_aestronglyMeasurable
    (T := T) (fun t => InnerProductSpace.toDual ℝ H (D t)) hm
  exact hh.congr (ae_of_all _ fun _ => (InnerProductSpace.toDual ℝ H).symm_apply_apply _)

private lemma dense_primitive {T : ℝ} (v : ℕ → H) (hv : DenseRange v)
    (u D : ℝ → H) (hi : Integrable D (timeMeasure T))
    (hd : ∀ i,
      let f := fun t => ⟪v i, u t⟫_ℝ
      ContinuousOn f (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), deriv f t = ⟪v i, D t⟫_ℝ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    u t = u 0 + ∫ r in (0 : ℝ)..t, D r := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi' : IntervalIntegrable D volume 0 t := by
    rw [intervalIntegrable_iff', uIcc_of_le ht.1]
    exact hi.mono_measure (Measure.restrict_mono hsub le_rfl)
  apply ext_inner_left ℝ
  intro y
  refine hv.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro i
  let f := fun r => ⟪v i, u r⟫_ℝ
  obtain ⟨hc, hf, he⟩ := hd i
  let L := innerSL ℝ (v i)
  have he' : deriv f =ᵐ[volume.restrict (uIoc 0 t)] fun r => L (D r) := by
    rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) he
  have hj : IntervalIntegrable (fun r => L (D r)) volume 0 t :=
    ⟨L.integrable_comp hi'.1, L.integrable_comp hi'.2⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hsub)
    (fun r hr => (hf r (Ioo_subset_Ioo_right ht.2 hr)).hasDerivAt) (hj.congr_ae he'.symm)
  rw [intervalIntegral.integral_congr_ae_restrict he', L.intervalIntegral_comp_comm hi'] at hh
  rw [inner_add_right]
  exact (eq_add_of_sub_eq' hh.symm)

open private ac_primitive from RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual in
/-- Recover a Bochner primitive through both endpoints before
differentiating it in the Hilbert norm. -/
theorem native_tested_primitive : nativeTestedPrimitiveContract H := by
  intro T hT v hv u D G hG hbound hd
  have hμ : volume.restrict (Ioo 0 T) = timeMeasure T :=
    restrict_Ioo_eq_restrict_Icc
  have hm : AEStronglyMeasurable D (timeMeasure T) := by
    apply measurable_tests H T v hv D
    intro i
    rw [← hμ]
    exact (aestronglyMeasurable_deriv _ _).congr (hd i).2.2
  have hp : MemLp D 2 (timeMeasure T) := by
    apply (memLp_two_iff_integrable_sq_norm hm).2
    rw [← hμ]
    refine hG.mono' ?_ ?_
    · rw [hμ]
      exact hm.norm.pow 2
    filter_upwards [hbound] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht
  have hi := hp.integrable (by norm_num)
  have he := dense_primitive H v hv u D hi hd
  refine ⟨hp, ?_, he, ?_⟩
  · apply (ac_primitive hT.le hi (u 0)).congr
    rw [uIcc_of_le hT.le]
    exact fun t ht => (he t ht).symm
  have hi' : IntervalIntegrable D volume 0 T := by
    rw [intervalIntegrable_iff', uIcc_of_le hT.le]
    exact hi
  filter_upwards [ae_restrict_of_ae hi'.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t ht hti
  rw [uIcc_of_le hT.le] at ht
  have h := (hasDerivAt_const t (u 0)).add (ht (Ioo_subset_Icc_self hti) 0 ⟨le_rfl, hT.le⟩)
  rw [zero_add] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hti.1 hti.2] with r hr
  exact he r hr

end DifferentialGeometry.PDE.RicciFlow
end
