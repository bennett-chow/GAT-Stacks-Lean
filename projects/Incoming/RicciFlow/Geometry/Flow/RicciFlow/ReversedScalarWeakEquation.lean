/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarWeakLimit
import DifferentialGeometry.Analysis.InnerProductSpace.WeakCompactness
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import DifferentialGeometry.Analysis.Integration.Lp.Compact

/-! # Native scalar weak equation and original physical initial term -/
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

private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma integral_norm_mul {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f h : Lp V 2 μ) :
    (∫ x, ‖f x‖ * ‖h x‖ ∂μ) ≤ ‖f‖ * ‖h‖ := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => f x) (ENNReal.ofReal 2) μ by simpa using Lp.memLp f)
    (show MemLp (fun x => h x) (ENNReal.ofReal 2) μ by simpa using Lp.memLp h)
  have hroot (r : ℝ) (hr : 0 ≤ r) : (r ^ 2) ^ ((2 : ℝ)⁻¹) = r := by
    rw [show (2 : ℝ)⁻¹ = (1/2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  simpa only [Real.rpow_two, one_div, lp_square,
    hroot _ (norm_nonneg _)] using hh

private lemma pair_aestronglyMeasurable
    {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace K] [TopologicalSpace.PseudoMetrizableSpace K]
    (B : K → V →L[ℝ] V →L[ℝ] ℝ)
    (hc : Continuous (fun z : K × (V × V) => B z.1 z.2.1 z.2.2))
    (p : ℝ → K) (hp : Continuous p) (μ : Measure ℝ)
    (f h : ℝ → V) (hf : AEStronglyMeasurable f μ) (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun r => B (p r) (f r) (h r)) μ := by
  have hpair : AEStronglyMeasurable (fun r => (p r, (f r, h r))) μ :=
    hp.aestronglyMeasurable.prodMk (hf.prodMk hh)
  exact hc.comp_aestronglyMeasurable hpair

section IntegralPair
variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {μ : Measure α}
variable (B : α → V →L[ℝ] V →L[ℝ] ℝ)
  (hm : ∀ f h : α → V, AEStronglyMeasurable f μ → AEStronglyMeasurable h μ →
    AEStronglyMeasurable (fun x => B x (f x) (h x)) μ)
  {C : ℝ} (hb : ∀ x v w, |B x v w| ≤ C * ‖v‖ * ‖w‖)

include hm hb in
private lemma integral_pair_integrable (f h : Lp V 2 μ) :
    Integrable (fun x => B x (f x) (h x)) μ := by
  apply (((Lp.memLp f).norm.integrable_mul (Lp.memLp h).norm).const_mul C).mono'
    (hm f h (Lp.memLp f).aestronglyMeasurable (Lp.memLp h).aestronglyMeasurable)
  exact ae_of_all _ (fun x => by
    simpa only [Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using hb x (f x) (h x))

private def integrated_bilin_test (hC : 0 ≤ C) (h : Lp V 2 μ) : Lp V 2 μ →L[ℝ] ℝ := by
  let ℓ : Lp V 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, B x (f x) (h x) ∂μ
      map_add' := by
        intro f k
        rw [← integral_add (integral_pair_integrable B hm hb f h)
          (integral_pair_integrable B hm hb k h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f k] with x hx
        rw [hx, Pi.add_apply, map_add, add_apply]
      map_smul' := by
        intro r f
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r f] with x hx
        simp only [hx, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul] }
  apply ℓ.mkContinuous (C * ‖h‖)
  intro f
  change ‖∫ x, B x (f x) (h x) ∂μ‖ ≤ _
  calc
    _ ≤ ∫ x, ‖B x (f x) (h x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * (‖f x‖ * ‖h x‖) ∂μ :=
      integral_mono (integral_pair_integrable B hm hb f h).norm
        (((Lp.memLp f).norm.integrable_mul (Lp.memLp h).norm).const_mul C)
        (fun x => by simpa only [Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using hb x (f x) (h x))
    _ = C * (∫ x, ‖f x‖ * ‖h x‖ ∂μ) := integral_const_mul _ _
    _ ≤ C * (‖f‖ * ‖h‖) := mul_le_mul_of_nonneg_left (integral_norm_mul f h) hC
    _ = (C * ‖h‖) * ‖f‖ := by ring

end IntegralPair

private def pairPasses {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ν : Measure ℝ) (F : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (X : ℕ → ℝ → V) (U : Lp V 2 ν) (σ : ℕ → ℕ) : Prop :=
  ∀ Z : Lp V 2 ν,
    Integrable (fun r => F r (U r) (Z r)) ν ∧
    (∀ n, Integrable (fun r => F r (X n r) (Z r)) ν) ∧
    Tendsto (fun n => ∫ r, F r (X (σ n) r) (Z r) ∂ν) atTop
      (𝓝 (∫ r, F r (U r) (Z r) ∂ν))

private lemma weak_pairs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ν : Measure ℝ) (F : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hm : ∀ f h : ℝ → V, AEStronglyMeasurable f ν → AEStronglyMeasurable h ν →
      AEStronglyMeasurable (fun t => F t (f t) (h t)) ν)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t a b, |F t a b| ≤ C * ‖a‖ * ‖b‖)
    (X : ℕ → ℝ → V) (hX : ∀ n, MemLp (X n) 2 ν)
    (U : Lp V 2 ν) (σ : ℕ → ℕ)
    (hw : ∀ ℓ : Lp V 2 ν →L[ℝ] ℝ,
      Tendsto (fun n => ℓ ((hX (σ n)).toLp (X (σ n)))) atTop (𝓝 (ℓ U))) :
    pairPasses ν F X U σ := by
  intro Z
  have hi (n : ℕ) := integral_pair_integrable F hm hb ((hX n).toLp (X n)) Z
  have he (n : ℕ) : (fun r => F r ((hX n).toLp (X n) r) (Z r)) =ᵐ[ν]
      (fun r => F r (X n r) (Z r)) := by
    filter_upwards [(hX n).coeFn_toLp] with r hr
    rw [hr]
  refine ⟨integral_pair_integrable F hm hb U Z, fun n => (hi n).congr (he n), ?_⟩
  exact (hw (integrated_bilin_test F hm hb hC Z)).congr'
    (Eventually.of_forall (fun n => integral_congr_ae (he (σ n))))

private lemma time_test_passes {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : ℝ} (m e : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (X : ℕ → ℝ → V) (U : Lp V 2 (timeMeasure T)) (σ : ℕ → ℕ)
    (hm : pairPasses (timeMeasure T) m X U σ)
    (he : pairPasses (timeMeasure T) e X U σ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (b : V) :
    let test := fun f : ℝ → V => fun r => deriv η r * m r (f r) b - η r * e r (f r) b
    Integrable (test U) (timeMeasure T) ∧
      (∀ n, Integrable (test (X n)) (timeMeasure T)) ∧
      Tendsto (fun n => ∫ r, test (X (σ n)) r ∂timeMeasure T) atTop
        (𝓝 (∫ r, test U r ∂timeMeasure T)) := by
  intro test
  have hZ₀ : MemLp (fun r => η r • b) 2 (timeMeasure T) :=
    ContinuousOn.memLp_restrict_compact isCompact_Icc
      (hη.continuous.smul continuous_const).continuousOn 2
  have hZ₁ : MemLp (fun r => deriv η r • b) 2 (timeMeasure T) :=
    ContinuousOn.memLp_restrict_compact isCompact_Icc
      (hη.continuous_deriv_one.smul continuous_const).continuousOn 2
  let Z₀ := hZ₀.toLp _
  let Z₁ := hZ₁.toLp _
  have hM := hm Z₁
  have hE := he Z₀
  have heq (f : ℝ → V) : (fun r => m r (f r) (Z₁ r) - e r (f r) (Z₀ r)) =ᵐ[timeMeasure T]
      test f := by
    filter_upwards [hZ₀.coeFn_toLp, hZ₁.coeFn_toLp] with r hr₀ hr₁
    simp only [Z₀, Z₁, hr₀, hr₁, map_smul, smul_eq_mul]
    rfl
  have hiU := (hM.1.sub hE.1).congr (heq U)
  have hiX := fun n => ((hM.2.1 n).sub (hE.2.1 n)).congr (heq (X n))
  have hi (f : ℝ → V)
      (hmf : Integrable (fun r => m r (f r) (Z₁ r)) (timeMeasure T))
      (hef : Integrable (fun r => e r (f r) (Z₀ r)) (timeMeasure T)) :
      (∫ r, m r (f r) (Z₁ r) ∂timeMeasure T) -
        (∫ r, e r (f r) (Z₀ r) ∂timeMeasure T) = ∫ r, test f r ∂timeMeasure T :=
    (integral_sub hmf hef).symm.trans (integral_congr_ae (heq f))
  refine ⟨hiU, hiX, ?_⟩
  have hh := hM.2.2.sub hE.2.2
  rw [hi U hM.1 hE.1] at hh
  exact hh.congr' (Eventually.of_forall (fun n => hi (X (σ n)) (hM.2.1 _) (hE.2.1 _)))

private lemma finite_boundary_identity {T : ℝ} (hT : 0 < T) (M E : ℝ → ℝ)
    (hM : ContinuousOn M (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt M (-E t) (Icc 0 T) t)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηT : η T = 0) :
    (∫ t, deriv η t * M t - η t * E t ∂timeMeasure T) = -η 0 * M 0 := by
  have hc : ContinuousOn (fun t => deriv η t * M t - η t * E t) (Icc 0 T) :=
    (hη.continuous_deriv_one.continuousOn.mul hM).sub (hη.continuous.continuousOn.mul hE)
  have hh : (∫ t in (0 : ℝ)..T, deriv η t * M t - η t * E t) =
      η T * M T - η 0 * M 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (hη.continuous.continuousOn.mul hM) _ (hc.intervalIntegrable_of_Icc hT.le)
    intro t ht
    have hm := (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa only [mul_neg, sub_eq_add_neg] using
      ((hη.differentiable (by norm_num) t).hasDerivAt.mul hm)
  rw [timeMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
  simpa only [hηT, zero_mul, zero_sub, neg_mul] using hh

private lemma bilinear_curve_continuity {V P : Type*}
    [TopologicalSpace V] [TopologicalSpace P] {F : P → V → V → ℝ}
    (hF : Continuous (fun p : P × (V × V) => F p.1 p.2.1 p.2.2))
    {p : ℝ → P} (hp : Continuous p) {f : ℝ → V} {K : Set ℝ}
    (hf : ContinuousOn f K) (b : V) :
    ContinuousOn (fun t => F (p t) (f t) b) K :=
  hF.comp_continuousOn (hp.continuousOn.prodMk (hf.prodMk continuousOn_const))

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

private lemma transport_self_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q g : SmoothRiemannianMetric I M) {C : ℝ} (he : g = q)
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (a b : TensorH1Compl q 0 0) :
    ⟪scalarH1ToL2 g (scalarH1MetricEquiv q g hb a),
      scalarH1ToL2 g (scalarH1MetricEquiv q g hb b)⟫_ℝ =
      ⟪scalarH1ToL2 q a, scalarH1ToL2 q b⟫_ℝ := by
  subst g
  rw [scalarH1MetricEquiv_self]
  rfl

private lemma native_initial_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (a b : TensorH1Compl (S.family.metric c) 0 0) :
    scalarMetricFamilyMass (S.family.metric c) (fun t => S.family.metric (c - t)) hb
      (projIcc 0 T hT.le 0) a b =
      ⟪scalarH1ToL2 (S.family.metric c) a, scalarH1ToL2 (S.family.metric c) b⟫_ℝ := by
  rw [projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩]
  exact transport_self_pair (S.family.metric c) (S.family.metric (c - 0))
    (congrArg S.family.metric (sub_zero c)) (hb 0 ⟨le_rfl, hT.le⟩) a b

private lemma native_finite_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (f : ℝ → TensorH1Compl (S.family.metric c) 0 0)
    (hf : ContinuousOn f (Icc (0 : ℝ) T))
    (b : TensorH1Compl (S.family.metric c) 0 0)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (h0 : ⟪scalarH1ToL2 (S.family.metric c) (f 0) - u,
      scalarH1ToL2 (S.family.metric c) b⟫_ℝ = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => scalarMetricFamilyMass (S.family.metric c)
        (fun s => S.family.metric (c - s)) hb (projIcc 0 T hT.le r) (f r) b)
        (-scalarMetricFamilyEnergy (S.family.metric c)
          (fun s => S.family.metric (c - s)) hb (projIcc 0 T hT.le t) (f t) b) (Icc 0 T) t)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηT : η T = 0) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    (∫ r, deriv η r * m (pt r) (f r) b - η r * e (pt r) (f r) b ∂timeMeasure T) =
      -η 0 * ⟪u, scalarH1ToL2 q b⟫_ℝ := by
  intro q g pt m e
  have hc := native_forms_continuity S hS hreg hb
  have hm : ContinuousOn (fun t => m (pt t) (f t) b) (Icc 0 T) :=
    bilinear_curve_continuity (F := fun t a b => m t a b) (p := pt)
      hc.1 continuous_projIcc hf b
  have he : ContinuousOn (fun t => e (pt t) (f t) b) (Icc 0 T) :=
    bilinear_curve_continuity (F := fun t a b => e t a b) (p := pt)
      hc.2 continuous_projIcc hf b
  have hh := finite_boundary_identity hT _ _ hm he hd η hη hηT
  rw [native_initial_pair S hT hb] at hh
  rw [inner_sub_left, sub_eq_zero] at h0
  rw [h0] at hh
  exact hh

/-- The same scalar weak limit satisfies native mass/energy tests and the original initial term. -/
theorem exists_reversed_scalarGalerkin_weak_equation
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
    (W : ℕ → Type uW) [∀ n, NormedAddCommGroup (W n)]
    [∀ n, InnerProductSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
    (J : ∀ n, W n →L[ℝ] TensorH1Compl (S.family.metric c) 0 0)
    (hJ : ∀ n, Function.Injective (J n))
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let B := (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (T + 1 / 2) *
      (‖u‖ ^ 2 * Real.exp (KS * T))
    ∃ γ : ∀ n, ℝ → W n,
      (∀ n,
        ‖j (J n (γ n 0))‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
        (∀ v : W n, ⟪j (J n (γ n 0)) - u, j (J n v)⟫_ℝ = 0) ∧
        ContinuousOn (γ n) K ∧
        Integrable (fun r => e (pt r) (J n (γ n r)) (J n (γ n r))) (timeMeasure T) ∧
        (∀ t : K,
          m t (J n (γ n t)) (J n (γ n t)) +
            2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J n (γ n r)) (J n (γ n r))) ≤
              ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
        ((∫ r, ‖J n (γ n r)‖ ^ 2 ∂timeMeasure T) ≤ B) ∧
        ∀ (t : ℝ) (_ht : t ∈ K), ∃ w : W n,
          HasDerivWithinAt (γ n) w K t ∧
          (∀ v : W n,
            Integrable (fun x => metricScalarAt (g t) x *
              (j (J n (γ n t)) x * j (J n v) x)) (riemannianVolumeMeasure I M (g t)) ∧
            m (pt t) (J n w) (J n v) + e (pt t) (J n (γ n t)) (J n v) +
              (∫ x, metricScalarAt (g t) x * (j (J n (γ n t)) x * j (J n v) x)
                ∂riemannianVolumeMeasure I M (g t)) = 0) ∧
          (∀ v : W n,
            HasDerivWithinAt (fun r => m (pt r) (J n (γ n r)) (J n v))
              (-e (pt t) (J n (γ n t)) (J n v)) K t) ∧
          HasDerivWithinAt (fun r => m (pt r) (J n (γ n r)) (J n (γ n r)))
            (-2 * e (pt t) (J n (γ n t)) (J n (γ n t)) -
              (∫ x, metricScalarAt (g t) x * (j (J n (γ n t)) x * j (J n (γ n t)) x)
                ∂riemannianVolumeMeasure I M (g t))) K t) ∧
      ∃ hX : ∀ n, MemLp (fun t => J n (γ n t)) 2 (timeMeasure T),
        let Y := fun n => (hX n).toLp (fun t => J n (γ n t))
        ∃ (U : Lp (TensorH1Compl q 0 0) 2 (timeMeasure T)) (σ : ℕ → ℕ),
          StrictMono σ ∧
          (∀ ℓ : Lp (TensorH1Compl q 0 0) 2 (timeMeasure T) →L[ℝ] ℝ,
            Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ U))) ∧
          ‖U‖ ^ 2 ≤ Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ∧
          Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ≤ B ∧
          (∀ Z : Lp (TensorH1Compl q 0 0) 2 (timeMeasure T),
            Integrable (fun r => m (pt r) (U r) (Z r)) (timeMeasure T) ∧
            Integrable (fun r => e (pt r) (U r) (Z r)) (timeMeasure T) ∧
            (∀ n,
              Integrable (fun r => m (pt r) (J n (γ n r)) (Z r)) (timeMeasure T) ∧
              Integrable (fun r => e (pt r) (J n (γ n r)) (Z r)) (timeMeasure T)) ∧
            Tendsto (fun n => ∫ r, m (pt r) (J (σ n) (γ (σ n) r)) (Z r) ∂timeMeasure T)
              atTop (𝓝 (∫ r, m (pt r) (U r) (Z r) ∂timeMeasure T)) ∧
            Tendsto (fun n => ∫ r, e (pt r) (J (σ n) (γ (σ n) r)) (Z r) ∂timeMeasure T)
              atTop (𝓝 (∫ r, e (pt r) (U r) (Z r) ∂timeMeasure T))) ∧
          (∀ b : TensorH1Compl q 0 0,
            (∀ᶠ n in atTop, ∃ v : W n, J n v = b) →
            ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η T = 0 →
              Integrable (fun r => deriv η r * m (pt r) (U r) b -
                η r * e (pt r) (U r) b) (timeMeasure T) ∧
              (∫ r, deriv η r * m (pt r) (U r) b -
                η r * e (pt r) (U r) b ∂timeMeasure T) = -η 0 * ⟪u, j b⟫_ℝ) := by
  intro q g K pt m e j B
  obtain ⟨γ, hγ, hX, U, σ, hσ, hw, hlo, hhi⟩ :=
    exists_reversed_scalarGalerkin_weak_limit S hS hT hKS hreg hb hSc W J hJ u
  have hc := native_forms_continuity S hS hreg hb
  let L := Real.sqrt (C ^ Module.finrank ℝ E) * C
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _)
    (zero_le_one.trans (hb 0 ⟨le_rfl, hT.le⟩).1)
  let X := fun n t => J n (γ n t)
  have hmp : pairPasses (timeMeasure T) (fun t => m (pt t)) X U σ :=
    weak_pairs _ _ (pair_aestronglyMeasurable m hc.1 pt continuous_projIcc _)
      hL (fun t a b => (scalarMetricFamilyForms_bound q g hb (pt t) a b).1) X hX U σ hw
  have hep : pairPasses (timeMeasure T) (fun t => e (pt t)) X U σ :=
    weak_pairs _ _ (pair_aestronglyMeasurable e hc.2 pt continuous_projIcc _)
      hL (fun t a b => (scalarMetricFamilyForms_bound q g hb (pt t) a b).2) X hX U σ hw
  refine ⟨γ, hγ, hX, U, σ, hσ, hw, hlo, hhi, ?_, ?_⟩
  · intro Z
    exact ⟨(hmp Z).1, (hep Z).1,
      fun n => ⟨(hmp Z).2.1 n, (hep Z).2.1 n⟩, (hmp Z).2.2, (hep Z).2.2⟩
  · intro b had η hη hηT
    have ht := time_test_passes (fun t => m (pt t)) (fun t => e (pt t)) X U σ
      hmp hep η hη b
    refine ⟨ht.1, ?_⟩
    have heq : ∀ᶠ n in atTop,
        (∫ r, deriv η r * m (pt r) (X (σ n) r) b -
          η r * e (pt r) (X (σ n) r) b ∂timeMeasure T) = -η 0 * ⟪u, j b⟫_ℝ := by
      filter_upwards [hσ.tendsto_atTop.eventually had] with n hn
      obtain ⟨v, hv⟩ := hn
      have h0 : ⟪j (X (σ n) 0) - u, j b⟫_ℝ = 0 := by
        rw [← hv]
        exact (hγ (σ n)).2.1 v
      have hd : ∀ t ∈ K, HasDerivWithinAt (fun r => m (pt r) (X (σ n) r) b)
          (-e (pt t) (X (σ n) t) b) K t := by
        intro t htk
        obtain ⟨w, _hd, _heq, hmass, _hen⟩ := (hγ (σ n)).2.2.2.2.2.2 t htk
        simpa only [hv] using hmass v
      exact native_finite_boundary S hS hT hreg hb (X (σ n))
        ((J (σ n)).continuous.comp_continuousOn (hγ (σ n)).2.2.1) b u h0 hd η hη hηT
    exact tendsto_nhds_unique ht.2.2
      (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm heq))

end DifferentialGeometry.PDE.RicciFlow
