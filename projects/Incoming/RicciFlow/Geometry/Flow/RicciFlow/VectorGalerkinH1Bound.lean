/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CanonicalVectorGalerkinFamily
import RicciFlow.Geometry.Metric.Family.CompactSlabConnections

/-! # Reference H1 control of actual finite vector Galerkin paths -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal
universe uV
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

variable (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
  {c T R C B : ℝ} (hT : 0 < T)
  (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
  (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
    -R ≤ metricScalarAt (S.family.metric (c - t)) x)
  (hb : ∀ t ∈ Icc (0 : ℝ) T,
    MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
      (S.family.metric (c - t)) C)
  (hA : ∀ t ∈ Icc (0 : ℝ) T,
    VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)

private lemma memLp_slab {V : Type*} [NormedAddCommGroup V] {a b : ℝ} {f : ℝ → V}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Icc a b)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) R
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hR t ht

include hS hT hreg hscalar hb hA in
theorem exists_vectorGalerkinH1_uniform_bound :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (V : Type uV) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V]
        (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
        (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
        (hJi : Function.Injective J) (u : TensorL2 1 0 (S.family.metric c)),
        let F := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u
        let X := fun t => smoothToTensorH1Compl (S.family.metric c) 1 0
          (vectorCoreToTensorH1 (S.family.metric c) J hJ (F t))
        MemLp X 2 (volume.restrict (Icc (0 : ℝ) T)) ∧
          (∫ t, ‖X t‖ ^ 2 ∂volume.restrict (Icc (0 : ℝ) T)) ≤ A * ‖u‖ ^ 2 := by
  let Q := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  let K := max R 0
  let P := Real.exp (K * T)
  have hC : 0 ≤ C := zero_le_one.trans (hb 0 ⟨le_rfl, hT.le⟩).1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hK : 0 ≤ K := le_max_right _ _
  let A := max 1 (Q * (T * P + (1 + K * T * P) / 2))
  refine ⟨A, le_max_left _ _, ?_⟩
  intro V instN instI instF J hJ hJi u F X
  let ν := volume.restrict (Icc (0 : ℝ) T)
  let m := fun t => vectorGalerkinMass (S.family.metric (c - t)) J hJ (F t) (F t)
  let e := fun t => vectorDirichletForm (S.family.metric (c - t)) J hJ (F t) (F t)
  have hs := vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u
  have he := vectorGalerkinPath_energy_bounds S J hJ hS hJi hT hreg hscalar u
  let JH : V →L[ℝ] TensorH1Compl (S.family.metric c) 1 0 :=
    (smoothToTensorH1Compl (S.family.metric c) 1 0).comp
      (vectorCoreToTensorH1 (S.family.metric c) J hJ).toContinuousLinearMap
  have hXc : ContinuousOn X (Icc (0 : ℝ) T) :=
    JH.continuous.comp_continuousOn hs.1
  have hXlp := memLp_slab hXc
  have hXi : Integrable (fun t => ‖X t‖ ^ 2) ν := hXlp.norm.integrable_sq
  have hmc : ContinuousOn m (Icc (0 : ℝ) T) := by
    have hm := vectorGalerkinMass_continuousOn (G := S.family)
      hS.smoothMetric (K := D.regular) Subset.rfl J hJ
    have hr := hm.comp (f := fun t : ℝ => c - t)
      (continuous_const.sub continuous_id).continuousOn hreg
    exact (hr.clm_apply hs.1).clm_apply hs.1
  have hmi : Integrable m ν := hmc.integrableOn_Icc
  have hei : Integrable e ν :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp he.2.1
  have hm : ∀ t ∈ Icc (0 : ℝ) T, m t ≤ ‖u‖ ^ 2 * P := by
    intro t ht
    apply (he.1 t ht).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_max_left R 0) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 hK)
  have hmInt : (∫ t, m t ∂ν) ≤ T * (‖u‖ ^ 2 * P) := by
    have hh := integral_mono_ae hmi (integrable_const (‖u‖ ^ 2 * P)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hm t ht)
    simpa only [ν, integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc,
      sub_zero, max_eq_left hT.le, smul_eq_mul] using hh
  have heInt : (∫ t, e t ∂ν) ≤ ‖u‖ ^ 2 * (1 + K * T * P) / 2 := by
    have hh := he.2.2 T ⟨hT.le, le_rfl⟩
    have heq : (∫ t, e t ∂ν) = ∫ t in (0 : ℝ)..T, e t := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]
    rw [heq]
    change 2 * (∫ t in (0 : ℝ)..T, e t) ≤ ‖u‖ ^ 2 * (1 + K * T * P) at hh
    linarith
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖X t‖ ^ 2 ≤ Q * (m t + e t) := by
    let g := S.family.metric (c - t)
    let q := S.family.metric c
    have hh := (vectorH1MetricEquiv_norm_sq_le g q
      (metricUniformEquivalentOn_symm (hb t ht)) (hA t ht).symm).1
      (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ (F t)))
    rw [vectorH1MetricEquiv_core] at hh
    have hn : ‖smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ (F t))‖ ^ 2 =
        m t + e t := by
      rw [← real_inner_self_eq_norm_sq, inner_vectorCoreToTensorH1]
      rfl
    rw [hn] at hh
    exact hh
  refine ⟨hXlp, ?_⟩
  have hi := integral_mono_ae hXi ((hmi.add hei).const_mul Q) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpoint t ht)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hmi hei] at hi
  calc
    (∫ t, ‖X t‖ ^ 2 ∂ν) ≤ Q * ((∫ t, m t ∂ν) + (∫ t, e t ∂ν)) := hi
    _ ≤ Q * (T * (‖u‖ ^ 2 * P) + ‖u‖ ^ 2 * (1 + K * T * P) / 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hmInt heInt) hQ
    _ = (Q * (T * P + (1 + K * T * P) / 2)) * ‖u‖ ^ 2 := by ring
    _ ≤ A * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
