/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorWeakPDE
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1IntegrationByParts

/-! # Actual native vector mass dual trace -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private theorem form_dual_memLp
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V] [TopologicalSpace P]
    (F : P → V →L[ℝ] V →L[ℝ] ℝ)
    (hc : Continuous (fun p : P × (V × V) => F p.1 p.2.1 p.2.2))
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ p a b, |F p a b| ≤ L * ‖a‖ * ‖b‖)
    (p : ℝ → P) (hp : Continuous p) {T : ℝ} (W : timeL2 V T) :
    MemLp (fun t => F (p t) (W t)) 2 (timeMeasure T) := by
  have hnorm (t : ℝ) : ‖F (p t)‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound _ hL
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg _))
    intro b
    exact hb _ _ _
  have hmeas (a b : V) :
      AEStronglyMeasurable (fun t => F (p t) a b) (timeMeasure T) :=
    (hc.comp (hp.prodMk (continuous_const.prodMk continuous_const))).aestronglyMeasurable
  have hr := bilinear_left_representative_memLp W (fun t => F (p t)) hmeas
    (ae_of_all _ hnorm)
  have hh :=
    (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hr
  change MemLp (fun t => (InnerProductSpace.toDual ℝ V)
    ((InnerProductSpace.toDual ℝ V).symm (F (p t) (W t)))) 2 (timeMeasure T) at hh
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hh

theorem native_vector_weak_pde_has_mass_trace
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (u : TensorL2 1 0 (S.family.metric c))
    (W : timeL2 (TensorH1Compl (S.family.metric c) 1 0) T)
    (hweak : ∀ (z : TensorH1Compl (S.family.metric c) 1 0) (η : ℝ → ℝ),
      ContDiff ℝ 1 η → η T = 0 →
      Integrable (fun t => deriv η t *
        vectorMetricFamilyMass (S.family.metric c) (fun r => S.family.metric (c - r))
          hb hA (projIcc 0 T hT.le t) (W t) z) (timeMeasure T) ∧
      Integrable (fun t => η t *
        vectorMetricFamilyFlux (S.family.metric c) (fun r => S.family.metric (c - r))
          hb hA hR (projIcc 0 T hT.le t) (W t) z) (timeMeasure T) ∧
      (∫ t, deriv η t *
        vectorMetricFamilyMass (S.family.metric c) (fun r => S.family.metric (c - r))
          hb hA (projIcc 0 T hT.le t) (W t) z + η t *
        vectorMetricFamilyFlux (S.family.metric c) (fun r => S.family.metric (c - r))
          hb hA hR (projIcc 0 T hT.le t) (W t) z ∂timeMeasure T) =
        -η 0 * ⟪u, TensorH1ComplToTensorL2 (S.family.metric c) 1 0 z⟫_ℝ) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.toFun =ᵐ[timeMeasure T] (fun t => m (pt t) (W t)) ∧
      p.deriv =ᵐ[timeMeasure T] (fun t => f (pt t) (W t)) ∧
      p.initial = (innerSL ℝ u).comp (TensorH1ComplToTensorL2 q 1 0) := by
  intro q g pt m f
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  have hc := vectorMetricFamilyFlux_continuous q g hb hA hR hg hreg hKR
  obtain ⟨L, hL, hbnd⟩ := vectorMetricFamilyFlux_bound q g hb hA hR hKR
  have hm := form_dual_memLp m hc.1 (zero_le_one.trans hL)
    (fun t a b => (hbnd t a b).1) pt continuous_projIcc W
  have hf := form_dual_memLp f hc.2.2 (zero_le_one.trans hL)
    (fun t a b => (hbnd t a b).2.2) pt continuous_projIcc W
  obtain ⟨p, hp, hd⟩ := exists_timeH1_dual_of_weak_deriv hT hm hf (by
    intro z η hη _ hηsupp
    have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => lt_irrefl (0 : ℝ) (hηsupp ht).1)
    have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => lt_irrefl T (hηsupp ht).2)
    obtain ⟨hmi, hfi, he⟩ := hweak z η (hη.of_le (by norm_cast)) hηT
    rw [integral_add hmi hfi, hη0, neg_zero, zero_mul] at he
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_set Ioo_ae_eq_Icc]
    change (∫ t, deriv η t * m (pt t) (W t) z ∂timeMeasure T) =
      -(∫ t, η t * f (pt t) (W t) z ∂timeMeasure T)
    linarith)
  refine ⟨p, hp.symm, hd, ?_⟩
  ext z
  let ev : (TensorH1Compl q 1 0 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  obtain ⟨pz, hpz0, hpz, hdz⟩ := exists_timeH1_comp_clm ev p
  let η := fun t : ℝ => T - t
  have hη : ContDiff ℝ 1 η := contDiff_const.sub contDiff_id
  have hηT : η T = 0 := sub_self _
  obtain ⟨hmi, hfi, he⟩ := hweak z η hη hηT
  have hibp := pz.integral_mul_deriv_add_deriv_mul hT.le hη.contDiffOn
  have hmass : (∫ t, pz.toFun t * deriv η t ∂timeMeasure T) =
      ∫ t, deriv η t * m (pt t) (W t) z ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hp, ae_restrict_mem measurableSet_Icc] with t ht hti
    rw [hpz t hti]
    change p.toFun t z * deriv η t = _
    rw [← ht]
    ring
  have hflux : (∫ t, η t * pz.deriv t ∂timeMeasure T) =
      ∫ t, η t * f (pt t) (W t) z ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hdz, hd] with t ht htd
    rw [ht]
    change η t * p.deriv t z = _
    rw [htd]
  rw [hηT, mul_zero, pz.toFun_zero, hpz0, hmass, hflux,
    ← integral_add hmi hfi, he] at hibp
  change 0 - p.initial z * (T - 0) = - (T - 0) *
    ⟪u, TensorH1ComplToTensorL2 q 1 0 z⟫_ℝ at hibp
  change p.initial z = ⟪u, TensorH1ComplToTensorL2 q 1 0 z⟫_ℝ
  nlinarith


theorem exists_native_vector_mass_trace
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T R C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -R ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
      ∃ W : timeL2 (TensorH1Compl q 1 0) T, ‖W‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[timeMeasure T] (fun t => m (pt t) (W t)) ∧
          p.deriv =ᵐ[timeMeasure T] (fun t => f (pt t) (W t)) ∧
          p.initial = (innerSL ℝ u).comp (TensorH1ComplToTensorL2 q 1 0) := by
  intro q g pt m f
  obtain ⟨A, hA1, hw⟩ := exists_native_vector_weak_pde S hS hT hKR
    hreg hscalar hb hA hR
  refine ⟨A, hA1, fun u => ?_⟩
  obtain ⟨W, hW, hpde⟩ := hw u
  refine ⟨W, hW, ?_⟩
  exact native_vector_weak_pde_has_mass_trace S hS hT hKR hreg hb hA hR u W hpde

end DifferentialGeometry.PDE.RicciFlow
