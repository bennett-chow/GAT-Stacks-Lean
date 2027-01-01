/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarStrongInitialTrace
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassContinuousEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.EnergyDissipationGronwall

/-! # Scalar all-clock strong continuity and physical dissipation -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.PDE.RicciFlow

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private lemma scalar_mass_coercivity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    (Real.sqrt (C ^ Module.finrank ℝ E))⁻¹ * ‖f‖ ^ 2 ≤
      scalarL2MetricFamilyMass q g hb t f f := by
  have hC : 0 < C := zero_lt_one.trans_le (hb t t.property).1
  have hV : 0 < Real.sqrt (C ^ Module.finrank ℝ E) := Real.sqrt_pos.2 (pow_pos hC _)
  have hμ : riemannianVolumeMeasure I M q ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) •
        riemannianVolumeMeasure I M (g t) :=
    volumeMeasure_le (g t) q hC
      (fun x v => ((metricUniformEquivalentOn_symm (hb t t.property)).2 x (mem_univ x) v).2)
  have hf := (scalarL2MetricFamilyMass_pair q g hb t f f).1
  have hh := integral_mono_measure hμ (ae_of_all _ fun x => mul_self_nonneg (f x))
    (hf.smul_measure ENNReal.ofReal_ne_top)
  have hn : (∫ x, f x * f x ∂riemannianVolumeMeasure I M q) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    rfl
  rw [hn, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul,
    ← (scalarL2MetricFamilyMass_pair q g hb t f f).2] at hh
  exact (inv_mul_le_iff₀ hV).2 hh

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

private lemma dissipation_rate_bound (d k e r : ℝ) (h : -k * e ≤ r) :
    -2 * d - r + 2 * d ≤ k * e := by
  linarith

private lemma native_continuity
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
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
    ∀ (U : timeL2 (TensorH1Compl q 0 0) T)
      (p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
      (EE : ℝ → ℝ) (v : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (p.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (U t)) →
      ContinuousOn EE (Icc 0 T) →
      (EE =ᵐ[timeMeasure T] fun t => m (pt t) (U t) (U t)) →
      (∀ t z, J t (v t) (j z) = p.toFun t z) →
      (∀ b, Continuous (fun t => J t (v t) b)) →
      Continuous v ∧ ∀ t, J t (v t) (v t) = EE t := by
  intro q g pt m j J U p EE v hp hEC hEA hvp hvc
  obtain ⟨_R, _hRval, hsame, _hRc, _hftc, _hderiv, L, hL, _hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨L, zero_le_one.trans hL⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hsym (t : Icc (0 : ℝ) T) (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      J t a b = J t b a := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t a b).2,
      (scalarL2MetricFamilyMass_pair q g hb t b a).2]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hC : 0 < C := zero_lt_one.trans_le (hb 0 ⟨le_rfl, hT.le⟩).1
  have hco : ∀ t a, (Real.sqrt (C ^ Module.finrank ℝ E))⁻¹ * ‖a‖ ^ 2 ≤ J t a a :=
    scalar_mass_coercivity q g hb
  have hmass : p.toFun =ᵐ[timeMeasure T] (fun t => (J (pt t) (j (U t))).comp j) := by
    filter_upwards [hp] with t ht
    rw [ht]
    apply ContinuousLinearMap.ext
    intro b
    exact (hsame (pt t) (U t) b).symm
  have henergy : EE =ᵐ[timeMeasure T] (fun t => J (pt t) (j (U t)) (j (U t))) := by
    filter_upwards [hEA] with t ht
    exact ht.trans (hsame (pt t) (U t) (U t)).symm
  obtain ⟨heq, hcont⟩ := moving_mass_energy_eq_and_continuous hT j
    (scalarH1ToL2_denseRange q) J hJ hsym
    (inv_pos.2 (Real.sqrt_pos.2 (pow_pos hC _))) hco (zero_le_one.trans hL) hLip
    U p hmass EE hEC henergy v hvp hvc
  exact ⟨hcont, fun t => (heq t).symm⟩

private lemma curvature_integral_lower_bound
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (φ f : Y → ℝ) (k : ℝ)
    (hi : Integrable (fun x => f x * f x) μ)
    (hr : Integrable (fun x => φ x * (f x * f x)) μ)
    (hb : ∀ x, -k ≤ φ x) :
    -k * (∫ x, f x * f x ∂μ) ≤ ∫ x, φ x * (f x * f x) ∂μ := by
  have hh := integral_mono (hi.const_mul (-k)) hr
    (fun x => mul_le_mul_of_nonneg_right (hb x) (mul_self_nonneg (f x)))
  rwa [integral_const_mul] at hh

private lemma native_scalar_rate_bound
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
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let m := scalarMetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    ∀ (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 0 0),
      -KS * m t a a ≤
        ∫ x, metricScalarAt (g t) x * (j a x * j a x)
          ∂riemannianVolumeMeasure I M (g t) := by
  intro q g m j t a
  obtain ⟨_R, hRval, hsame, _hRc, _hftc, _hderiv, _L, _hL, _hbd, _hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have hh := curvature_integral_lower_bound (riemannianVolumeMeasure I M (g t))
    (metricScalarAt (g t)) (j a) KS
    (scalarL2MetricFamilyMass_pair q g hb t (j a) (j a)).1
    (hRval t (j a) (j a)).1
    (fun x => (abs_le.mp (hSc t t.property x)).1)
  rw [← (scalarL2MetricFamilyMass_pair q g hb t (j a) (j a)).2, hsame] at hh
  exact hh

private lemma time_diagonal_integrable
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (e : Icc (0 : ℝ) T → V →L[ℝ] V →L[ℝ] ℝ)
    (hc : Continuous (fun p : Icc (0 : ℝ) T × (V × V) => e p.1 p.2.1 p.2.2))
    (hb : ∀ t a b, ‖e t a b‖ ≤ L * ‖a‖ * ‖b‖) (U : timeL2 V T) :
    Integrable (fun t => e (projIcc 0 T hT.le t) (U t) (U t)) (timeMeasure T) := by
  have hec (a b : V) : Continuous (fun t => e t a b) :=
    hc.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (a, b))))
  have heb (t : Icc (0 : ℝ) T) : ‖e t‖ ≤ L :=
    ContinuousLinearMap.opNorm_le_bound₂ _ hL (hb t)
  exact integrable_bilinear_of_apply_aestronglyMeasurable
    (fun t => e (projIcc 0 T hT.le t))
    (fun a b => ((hec a b).comp (continuous_projIcc (h := hT.le))).aestronglyMeasurable)
    (ae_of_all _ fun t => heb (projIcc 0 T hT.le t)) (Lp.memLp U) (Lp.memLp U)

private lemma native_energy_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt := projIcc 0 T hT.le
    let e := scalarMetricFamilyEnergy q g hb
    ∀ U : timeL2 (TensorH1Compl q 0 0) T,
      Integrable (fun t => e (pt t) (U t) (U t)) (timeMeasure T) ∧
      ∀ t, 0 ≤ e (pt t) (U t) (U t) := by
  intro q g pt e U
  have hC : 0 < C := zero_lt_one.trans_le (hb 0 ⟨le_rfl, hT.le⟩).1
  have hId := time_diagonal_integrable hT (mul_nonneg (Real.sqrt_nonneg _) hC.le) e
    (native_forms_continuity S hS hreg hb).2
    (fun t a b => (scalarMetricFamilyForms_bound q g hb t a b).2) U
  exact ⟨hId, fun t => (scalarMetricFamilyForms_norm q g hb (pt t) (U t)).2.1⟩

private lemma scalar_dissipation_gronwall
    {T k : ℝ} (hT : 0 < T) (hk : 0 ≤ k) (mass d r EE : ℝ → ℝ)
    (hEC : ContinuousOn EE (Icc 0 T))
    (hEA : EE =ᵐ[timeMeasure T] mass)
    (hId : Integrable d (timeMeasure T))
    (hIR : Integrable (fun t => -2 * d t - r t) (timeMeasure T))
    (hd0 : ∀ t, 0 ≤ d t) (hr : ∀ t, -k * mass t ≤ r t)
    (hFTC : ∀ t ∈ Icc (0 : ℝ) T,
      EE t - EE 0 = ∫ x in (0 : ℝ)..t, -2 * d x - r x) :
    ∀ t ∈ Icc (0 : ℝ) T,
      EE t + 2 * (∫ x in (0 : ℝ)..t, d x) ≤ EE 0 * Real.exp (k * t) := by
  have hrate : ∀ᵐ t ∂timeMeasure T, -2 * d t - r t + 2 * d t ≤ k * EE t := by
    filter_upwards [hEA] with t ht
    rw [ht]
    exact dissipation_rate_bound (d t) k (mass t) (r t) (hr t)
  exact energy_and_dissipation_le_exp hT hk EE d (fun t => -2 * d t - r t)
    hEC hId hIR (ae_of_all _ hd0) hrate hFTC

private lemma native_dissipation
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
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    ∀ (U : timeL2 (TensorH1Compl q 0 0) T) (EE : ℝ → ℝ),
      let d := fun t => e (pt t) (U t) (U t)
      let Rate := fun t => -2 * d t -
        ∫ x, metricScalarAt (g (pt t)) x * (j (U t) x * j (U t) x)
          ∂riemannianVolumeMeasure I M (g (pt t))
      ContinuousOn EE (Icc 0 T) →
      (EE =ᵐ[timeMeasure T] fun t => m (pt t) (U t) (U t)) →
      Integrable Rate (timeMeasure T) →
      (∀ t ∈ Icc (0 : ℝ) T, EE t - EE 0 = ∫ r in (0 : ℝ)..t, Rate r) →
      Integrable d (timeMeasure T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
        EE t + 2 * (∫ r in (0 : ℝ)..t, d r) ≤ EE 0 * Real.exp (KS * t) := by
  intro q g pt m e j U EE d Rate hEC hEA hIR hFTC
  obtain ⟨hId, hd0⟩ := native_energy_integrable S hS hT hreg hb U
  refine ⟨hId, ?_⟩
  exact scalar_dissipation_gronwall hT hKS
    (fun t => m (pt t) (U t) (U t)) d
    (fun t => ∫ x, metricScalarAt (g (pt t)) x * (j (U t) x * j (U t) x)
      ∂riemannianVolumeMeasure I M (g (pt t))) EE hEC hEA hId hIR hd0
    (fun t => native_scalar_rate_bound S hS hT hKS hreg hb hSc (pt t) (U t)) hFTC

/-- The actual scalar flow is strongly continuous with exact physical energy and dissipation. -/
theorem exists_native_reversed_scalar_continuous_energy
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
    let J := scalarL2MetricFamilyMass q g hb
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
        p.initial = (innerSL ℝ u).comp j ∧
        let Energy := fun t => m (pt t) (U t) (U t)
        let Rate := fun t => -2 * e (pt t) (U t) (U t) -
          ∫ x, metricScalarAt (g (pt t)) x * (j (U t) x * j (U t) x)
            ∂riemannianVolumeMeasure I M (g (pt t))
        Integrable Energy (timeMeasure T) ∧ Integrable Rate (timeMeasure T) ∧
        ∃ EE : ℝ → ℝ, AbsolutelyContinuousOnInterval EE 0 T ∧
          ContinuousOn EE (Icc 0 T) ∧ EE =ᵐ[timeMeasure T] Energy ∧ EE 0 = ‖u‖ ^ 2 ∧
          (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ EE t) ∧
          (∀ᵐ t ∂timeMeasure T, HasDerivAt EE (Rate t) t) ∧
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
            EE t - EE s = ∫ r in s..t, Rate r) ∧
          (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
            Integrable (fun r => deriv η r * Energy r + η r * Rate r) (timeMeasure T) ∧
            (∫ r, deriv η r * Energy r + η r * Rate r ∂timeMeasure T) =
              η T * EE T - η 0 * ‖u‖ ^ 2) ∧
          (∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) → z =ᵐ[timeMeasure T] Energy →
            EqOn z EE (Icc 0 T)) ∧
          ∃ v : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q),
            (fun t => v (pt t)) =ᵐ[timeMeasure T] (fun t => j (U t)) ∧
            (∀ t z, J t (v t) (j z) = p.toFun t z) ∧
            (∀ b, Continuous (fun t => J t (v t) b)) ∧
            (∀ b, Continuous (fun t => ⟪v t, b⟫_ℝ)) ∧
            (∀ t, J t (v t) (v t) ≤ EE t) ∧
            v ⟨0, le_rfl, hT.le⟩ = u ∧
            Tendsto v (𝓝 ⟨0, le_rfl, hT.le⟩) (𝓝 u) ∧
            Tendsto (fun t => v (pt t)) (𝓝[Icc 0 T] 0) (𝓝 u) ∧
            (∀ w : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q),
              (∀ t z, J t (w t) (j z) = p.toFun t z) → w = v) ∧
            Continuous v ∧ (∀ t, J t (v t) (v t) = EE t) ∧
            Integrable (fun t => e (pt t) (U t) (U t)) (timeMeasure T) ∧
            (∀ t : Icc (0 : ℝ) T,
              J t (v t) (v t) +
                2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (U r) (U r)) ≤
                  ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) := by
  intro q g pt m e j J
  obtain ⟨U, hU, hweak, p, hp, hd, hp0, hIE, hIR, EE, hAC, hEC, hEA, hE0,
    hn, hED, hFTC, hTest, hUnique, v, hva, hvp, hvc, hvw, hve, hv0, hvt, hvtr, hvu⟩ :=
    exists_native_reversed_scalar_strong_initial_trace S hS hT hKS hreg hb hSc u
  refine ⟨U, hU, hweak, p, hp, hd, hp0, hIE, hIR, EE, hAC, hEC, hEA, hE0,
    hn, hED, hFTC, hTest, hUnique, v, hva, hvp, hvc, hvw, hve, hv0, hvt, hvtr, hvu, ?_⟩
  obtain ⟨hcont, heq⟩ := native_continuity S hS hT hKS hreg hb hSc
    U p EE v hp hEC hEA hvp hvc
  refine ⟨hcont, heq, ?_⟩
  obtain ⟨hId, hbound⟩ := native_dissipation S hS hT hKS hreg hb hSc U EE
    hEC hEA hIR (fun t ht => hFTC 0 ⟨le_rfl, hT.le⟩ t ht)
  refine ⟨hId, fun t => ?_⟩
  have hh := hbound t t.property
  rw [hE0, ← heq t] at hh
  exact hh

end DifferentialGeometry.PDE.RicciFlow
