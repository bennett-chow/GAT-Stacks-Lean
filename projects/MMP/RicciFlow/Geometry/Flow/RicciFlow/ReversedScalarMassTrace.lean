/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarNativePDE
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1IntegrationByParts

/-! # Constructed native reversed scalar mass-dual curve and initial trace -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.PDE.RicciFlow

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

private theorem weak_mass_trace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : ℝ} (hT : 0 < T) (m f : ℝ → V →L[ℝ] ℝ)
    (hm : MemLp m 2 (timeMeasure T)) (hf : MemLp f 2 (timeMeasure T))
    (l : V →L[ℝ] ℝ)
    (hweak : ∀ (z : V) (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
      Integrable (fun t => deriv η t * m t z) (timeMeasure T) ∧
      Integrable (fun t => η t * f t z) (timeMeasure T) ∧
      (∫ t, deriv η t * m t z + η t * f t z ∂timeMeasure T) = -η 0 * l z) :
    ∃ p : timeH1 (V →L[ℝ] ℝ) T,
      p.toFun =ᵐ[timeMeasure T] m ∧ p.deriv =ᵐ[timeMeasure T] f ∧ p.initial = l := by
  obtain ⟨p, hp, hd⟩ := exists_timeH1_dual_of_weak_deriv hT hm hf (by
    intro z η hη _ hηsupp
    have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => lt_irrefl (0 : ℝ) (hηsupp ht).1)
    have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => lt_irrefl T (hηsupp ht).2)
    obtain ⟨hmi, hfi, he⟩ := hweak z η (hη.of_le (by norm_cast)) hηT
    rw [integral_add hmi hfi, hη0, neg_zero, zero_mul] at he
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_set Ioo_ae_eq_Icc]
    change (∫ t, deriv η t * m t z ∂timeMeasure T) =
      -(∫ t, η t * f t z ∂timeMeasure T)
    linarith)
  refine ⟨p, hp.symm, hd, ?_⟩
  ext z
  let ev : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  obtain ⟨pz, hpz0, hpz, hdz⟩ := exists_timeH1_comp_clm ev p
  let η := fun t : ℝ => T - t
  have hη : ContDiff ℝ 1 η := contDiff_const.sub contDiff_id
  have hηT : η T = 0 := sub_self _
  obtain ⟨hmi, hfi, he⟩ := hweak z η hη hηT
  have hibp := pz.integral_mul_deriv_add_deriv_mul hT.le hη.contDiffOn
  have hmass : (∫ t, pz.toFun t * deriv η t ∂timeMeasure T) =
      ∫ t, deriv η t * m t z ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hp, ae_restrict_mem measurableSet_Icc] with t ht hti
    rw [hpz t hti]
    change p.toFun t z * deriv η t = _
    rw [← ht]
    ring
  have hflux : (∫ t, η t * pz.deriv t ∂timeMeasure T) =
      ∫ t, η t * f t z ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hdz, hd] with t ht htd
    rw [ht]
    change η t * p.deriv t z = _
    rw [htd]
  rw [hηT, mul_zero, pz.toFun_zero, hpz0, hmass, hflux,
    ← integral_add hmi hfi, he] at hibp
  change 0 - p.initial z * (T - 0) = - (T - 0) *
    l z at hibp
  change p.initial z = l z
  nlinarith


private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private lemma native_forms_continuity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C : ℝ}
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
 :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    Continuous (fun p : K × (TensorH1Compl q 0 0 × TensorH1Compl q 0 0) =>
      scalarMetricFamilyMass q g hb p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 0 0 × TensorH1Compl q 0 0) =>
      scalarMetricFamilyEnergy q g hb p.1 p.2.1 p.2.2) := by
  intro q g K
  let Drev : RealTimeInterval :=
    { carrier := {t : ℝ | c - t ∈ D.carrier}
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
      (continuous_const.sub continuous_id).continuousOn
      (fun _ ht => ht) (fun _ ht => ht)
  exact scalarMetricFamilyForms_continuous q hg hreg hb

/-- Construct the native mass-dual curve, its negative Dirichlet derivative and initial trace. -/
theorem exists_native_reversed_scalar_mass_trace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    ∃ U : Lp (TensorH1Compl q 0 0) 2 (timeMeasure T),
      ‖U‖ ^ 2 ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (T + 1 / 2) *
        (‖u‖ ^ 2 * Real.exp (KS * T)) ∧
      (∀ (b : TensorH1Compl q 0 0) (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
        Integrable (fun r => deriv η r * m (pt r) (U r) b) (timeMeasure T) ∧
        Integrable (fun r => η r * e (pt r) (U r) b) (timeMeasure T) ∧
        (∫ r, deriv η r * m (pt r) (U r) b - η r * e (pt r) (U r) b
          ∂timeMeasure T) = -η 0 * ⟪u, j b⟫_ℝ) ∧
      ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
        p.toFun =ᵐ[timeMeasure T] (fun t => m (pt t) (U t)) ∧
        p.deriv =ᵐ[timeMeasure T] (fun t => -e (pt t) (U t)) ∧
        p.initial = (innerSL ℝ u).comp j := by
  intro q g pt m e j
  obtain ⟨U, hU, hweak⟩ := exists_native_reversed_scalar_weak_pde S hS hT hKS hreg hb hSc u
  refine ⟨U, hU, hweak, ?_⟩
  let : TopologicalSpace.SeparableSpace (TensorH1Compl q 0 0) :=
    (exists_dense_scalarH1CountableCore q).1
  have hc := native_forms_continuity S hS hreg hb
  let L := Real.sqrt (C ^ Module.finrank ℝ E) * C
  have hmB : ∀ t a b, |m t a b| ≤ |L| * ‖a‖ * ‖b‖ := by
    intro t a b
    exact (scalarMetricFamilyForms_bound q g hb t a b).1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg a)) (norm_nonneg b))
  have heB : ∀ t a b, |e t a b| ≤ |L| * ‖a‖ * ‖b‖ := by
    intro t a b
    exact (scalarMetricFamilyForms_bound q g hb t a b).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg a)) (norm_nonneg b))
  have hm := form_dual_memLp m hc.1 (abs_nonneg L) hmB pt continuous_projIcc U
  have he := form_dual_memLp e hc.2 (abs_nonneg L) heB pt continuous_projIcc U
  apply weak_mass_trace hT (fun t => m (pt t) (U t)) (fun t => -e (pt t) (U t))
    hm he.neg ((innerSL ℝ u).comp j)
  intro z η hη hηT
  obtain ⟨hmi, hei, hi⟩ := hweak z η hη hηT
  refine ⟨hmi, ?_, ?_⟩
  · change Integrable (fun t => η t * e (pt t) (U t) z) (timeMeasure T) at hei
    change Integrable (fun t => η t * (-(e (pt t) (U t) z))) (timeMeasure T)
    convert hei.neg using 1
    funext t
    exact mul_neg _ _
  · change (∫ t, deriv η t * m (pt t) (U t) z + η t * (-(e (pt t) (U t) z))
      ∂timeMeasure T) = -η 0 * ⟪u, j z⟫_ℝ
    simpa only [mul_neg, ← sub_eq_add_neg] using hi

end DifferentialGeometry.PDE.RicciFlow
