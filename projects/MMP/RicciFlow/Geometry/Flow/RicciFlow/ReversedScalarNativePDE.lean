/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarWeakEquation
import RicciFlow.Analysis.Sobolev.ScalarH1CountableCore
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import DifferentialGeometry.Analysis.Integration.Lp.Compact

/-! # Native reversed scalar weak solution with arbitrary H1 spatial tests -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
universe uW
namespace DifferentialGeometry.PDE.RicciFlow

section WeightedTest
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace P] [TopologicalSpace.PseudoMetrizableSpace P]
  (F : P → V →L[ℝ] V →L[ℝ] ℝ)
  (hc : Continuous (fun p : P × (V × V) => F p.1 p.2.1 p.2.2))
  {L : ℝ} (hb : ∀ p a b, |F p a b| ≤ L * ‖a‖ * ‖b‖)
  (p : ℝ → P) (hp : Continuous p) (ν : Measure ℝ)
  (θ : ℝ → ℝ) (hθ : MemLp θ 2 ν) (W : Lp V 2 ν)

include hc hb hp hθ in
private lemma pair_integrable (z : V) :
    Integrable (fun t => θ t * F (p t) (W t) z) ν := by
  have hi := hθ.norm.integrable_mul (Lp.memLp W).norm
  have hpair : AEStronglyMeasurable (fun t => F (p t) (W t) z) ν :=
    hc.comp_aestronglyMeasurable (hp.aestronglyMeasurable.prodMk
      ((Lp.memLp W).aestronglyMeasurable.prodMk aestronglyMeasurable_const))
  apply (hi.const_mul (L * ‖z‖)).mono' (hθ.aestronglyMeasurable.mul hpair)
  exact ae_of_all _ fun t => by
    calc
      ‖θ t * F (p t) (W t) z‖ = |θ t| * |F (p t) (W t) z| := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |θ t| * (L * ‖W t‖ * ‖z‖) := mul_le_mul_of_nonneg_left (hb _ _ _) (abs_nonneg _)
      _ = (L * ‖z‖) * (‖θ t‖ * ‖W t‖) := by rw [Real.norm_eq_abs]; ring

private def weightedTestIntegral : V →L[ℝ] ℝ := by
  let ℓ : V →ₗ[ℝ] ℝ := {
    toFun := fun z => ∫ t, θ t * F (p t) (W t) z ∂ν
    map_add' := by
      intro a b
      simp only [map_add, mul_add]
      exact integral_add (pair_integrable F hc hb p hp ν θ hθ W a)
        (pair_integrable F hc hb p hp ν θ hθ W b)
    map_smul' := by
      intro r z
      simp only [RingHom.id_apply, map_smul, smul_eq_mul]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring }
  apply ℓ.mkContinuous (L * ∫ t, ‖θ t‖ * ‖W t‖ ∂ν)
  intro z
  change ‖∫ t, θ t * F (p t) (W t) z ∂ν‖ ≤ _
  have hi := hθ.norm.integrable_mul (Lp.memLp W).norm
  calc
    _ ≤ ∫ t, ‖θ t * F (p t) (W t) z‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (L * ‖z‖) * (‖θ t‖ * ‖W t‖) ∂ν := by
      apply integral_mono (pair_integrable F hc hb p hp ν θ hθ W z).norm
        (hi.const_mul (L * ‖z‖))
      intro t
      calc
        ‖θ t * F (p t) (W t) z‖ = |θ t| * |F (p t) (W t) z| := by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |θ t| * (L * ‖W t‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (hb _ _ _) (abs_nonneg _)
        _ = (L * ‖z‖) * (‖θ t‖ * ‖W t‖) := by rw [Real.norm_eq_abs]; ring
    _ = (L * ∫ t, ‖θ t‖ * ‖W t‖ ∂ν) * ‖z‖ := by rw [integral_const_mul]; ring

end WeightedTest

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

/-- The original scalar L2 datum produces a weak adjoint tested against every native H1 vector. -/
theorem exists_native_reversed_scalar_weak_pde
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
      ∀ (b : TensorH1Compl q 0 0) (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
        Integrable (fun r => deriv η r * m (pt r) (U r) b) (timeMeasure T) ∧
        Integrable (fun r => η r * e (pt r) (U r) b) (timeMeasure T) ∧
        (∫ r, deriv η r * m (pt r) (U r) b - η r * e (pt r) (U r) b
          ∂timeMeasure T) = -η 0 * ⟪u, j b⟫_ℝ := by
  classical
  intro q g pt m e j
  obtain ⟨_hsep, v, hv, hvc, hcore⟩ := exists_dense_scalarH1CountableCore q
  let A := fun i => smoothToTensorH1Compl q 0 0
    (⟨SmoothCcTensor.ofScalar q (v i) (hv i) (hvc i)⟩ : SmoothCcTensorH1 q 0 0)
  let V := scalarH1CountableSpan q v hv hvc
  let J := fun n => (V n).subtypeL
  have hDense : DenseRange A := hcore.1
  have hJi (n : ℕ) : Function.Injective (J n) := Subtype.val_injective
  have had (i : ℕ) : ∀ᶠ n in atTop, ∃ w : V n, J n w = A i := by
    filter_upwards [eventually_gt_atTop i] with n hn
    refine ⟨⟨A i, ?_⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨i, hn⟩, rfl⟩
  obtain ⟨_γ, _hγ, _hX, U, _σ, _hσ, _hw, hlo, hhi, _hpairs, hlim⟩ :=
    exists_reversed_scalarGalerkin_weak_equation S hS hT hKS hreg hb hSc
      (fun n => V n) J hJi u
  refine ⟨U, hlo.trans hhi, ?_⟩
  intro b η hη hηT
  have hc := native_forms_continuity S hS hreg hb
  let L := Real.sqrt (C ^ Module.finrank ℝ E) * C
  have hmB : ∀ t a b, |m t a b| ≤ L * ‖a‖ * ‖b‖ :=
    fun t a b => (scalarMetricFamilyForms_bound q g hb t a b).1
  have heB : ∀ t a b, |e t a b| ≤ L * ‖a‖ * ‖b‖ :=
    fun t a b => (scalarMetricFamilyForms_bound q g hb t a b).2
  have hθ₀ : MemLp η 2 (timeMeasure T) :=
    ContinuousOn.memLp_restrict_compact isCompact_Icc hη.continuous.continuousOn 2
  have hθ₁ : MemLp (deriv η) 2 (timeMeasure T) :=
    ContinuousOn.memLp_restrict_compact isCompact_Icc hη.continuous_deriv_one.continuousOn 2
  let ℓm := weightedTestIntegral m hc.1 hmB pt continuous_projIcc
    (timeMeasure T) (deriv η) hθ₁ U
  let ℓe := weightedTestIntegral e hc.2 heB pt continuous_projIcc
    (timeMeasure T) η hθ₀ U
  let ℓi := (innerSL ℝ u).comp j
  let ℓ := ℓm - ℓe + η 0 • ℓi
  have hmi (z : TensorH1Compl q 0 0) :
      Integrable (fun t => deriv η t * m (pt t) (U t) z) (timeMeasure T) :=
    pair_integrable m hc.1 hmB pt continuous_projIcc (timeMeasure T) (deriv η) hθ₁ U z
  have hei (z : TensorH1Compl q 0 0) :
      Integrable (fun t => η t * e (pt t) (U t) z) (timeMeasure T) :=
    pair_integrable e hc.2 heB pt continuous_projIcc (timeMeasure T) η hθ₀ U z
  have hform (z : TensorH1Compl q 0 0) :
      ℓ z = (∫ t, deriv η t * m (pt t) (U t) z - η t * e (pt t) (U t) z
        ∂timeMeasure T) + η 0 * ⟪u, j z⟫_ℝ := by
    change (∫ t, deriv η t * m (pt t) (U t) z ∂timeMeasure T) -
      (∫ t, η t * e (pt t) (U t) z ∂timeMeasure T) + η 0 * ⟪u, j z⟫_ℝ = _
    rw [integral_sub (hmi z) (hei z)]
  have hzero (i : ℕ) : ℓ (A i) = 0 := by
    rw [hform, (hlim (A i) (had i) η hη hηT).2]
    ring
  have hℓ : (ℓ : TensorH1Compl q 0 0 → ℝ) = fun _ => 0 :=
    hDense.equalizer ℓ.continuous continuous_const (funext hzero)
  have hbzero : ℓ b = 0 := congrFun hℓ b
  rw [hform] at hbzero
  refine ⟨hmi b, hei b, ?_⟩
  linarith

end DifferentialGeometry.PDE.RicciFlow
