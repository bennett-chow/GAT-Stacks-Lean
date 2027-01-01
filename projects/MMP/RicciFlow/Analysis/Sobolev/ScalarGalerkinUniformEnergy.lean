/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2EnergyBalance

/-!
# Uniform physical energy of finite scalar Galerkin evolutions

The geometry-dependent constant precedes the finite trial space and all data.
Initial values are actual physical mass projections of native scalar L² data.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness

universe uW
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma memLp_slab {V : Type*} [NormedAddCommGroup V] {a b : ℝ} {f : ℝ → V}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Icc a b)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) R
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hR t ht

private lemma slab_integral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ r, f r ∂volume.restrict (Icc a b)) = ∫ r in a..b, f r := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
/-- Physical scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma square_bound (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    (∫ x, (f x)^2 ∂riemannianVolumeMeasure I M h) ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * ‖f‖^2 := by
  have hv := volumeMeasure_le g h (lt_of_lt_of_le zero_lt_one hb.1)
    (fun x v => (hb.2 x (mem_univ x) v).2)
  have hh := integral_mono_measure hv (ae_of_all _ (fun x => sq_nonneg (f x)))
    ((Lp.memLp f).integrable_sq.smul_measure ENNReal.ofReal_ne_top)
  have hf : (∫ x, (f x)^2 ∂riemannianVolumeMeasure I M g) = ‖f‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using lp_square f
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul, hf] using hh

private lemma trial_reference_mass_le (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (t : K) (w : W) :
    ‖scalarH1ToL2 g₀ (scalarCompactTrialMap g₀ φ hφ hφc w)‖^2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) *
        ∫ x, (scalarCompactTrialFunction φ w x)^2
          ∂riemannianVolumeMeasure I M (g t.val) := by
  let raw := scalarCompactTrialFunction φ w
  let f := scalarH1ToL2 g₀ (scalarCompactTrialMap g₀ φ hφ hφc w)
  have he : (∫ x, (raw x)^2 ∂riemannianVolumeMeasure I M g₀) = ‖f‖^2 := by
    have hf : (∫ x, (f x)^2 ∂riemannianVolumeMeasure I M g₀) = ‖f‖^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using lp_square f
    rw [← hf]
    apply integral_congr_ae
    filter_upwards [scalarCompactTrialMap_scalar g₀ φ hφ hφc w] with x hx
    rw [hx]
  have hv := volumeMeasure_le (g t.val) g₀
    (lt_of_lt_of_le zero_lt_one (hb t.val t.property).1)
    (fun x v => ((metricUniformEquivalentOn_symm (hb t.val t.property)).2
      x (mem_univ x) v).2)
  have hi : Integrable (fun x => (raw x)^2) (riemannianVolumeMeasure I M (g t.val)) := by
    simpa only [raw, pow_two] using
      (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc t w w).1
  have hh := integral_mono_measure hv (ae_of_all _ (fun x => sq_nonneg (raw x)))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul, he] using hh


private lemma weighted_energy_bound {a b rate m₀ m₁ : ℝ} (hab : a ≤ b)
    (hrate : 0 ≤ rate) (hm₁ : 0 ≤ m₁) {e q : ℝ → ℝ}
    (he : Integrable e (volume.restrict (Icc a b)))
    (hq : Integrable q (volume.restrict (Icc a b)))
    (hen : ∀ r ∈ Icc a b, 0 ≤ e r) (hqn : ∀ r, 0 ≤ q r)
    (hwe : IntervalIntegrable (fun r => Real.exp (-rate * r) * e r) volume a b)
    (hwq : IntervalIntegrable (fun r => Real.exp (-rate * r) * q r) volume a b)
    (hw : Real.exp (-rate * b) * m₁ +
        2 * (∫ r in a..b, Real.exp (-rate * r) * e r) ≤
      Real.exp (-rate * a) * m₀ + ∫ r in a..b, Real.exp (-rate * r) * q r) :
    (∫ r, e r ∂volume.restrict (Icc a b)) ≤
      Real.exp (rate * (b-a)) * (m₀ + ∫ r, q r ∂volume.restrict (Icc a b)) := by
  have hei : IntervalIntegrable e volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact he
  have hqi : IntervalIntegrable q volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hq
  have hew := intervalIntegral.integral_mono_on hab
    (hei.const_mul (Real.exp (-rate*b))) hwe (fun r hr => by
      apply mul_le_mul_of_nonneg_right ?_ (hen r hr)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr hrate)))
  have hqw := intervalIntegral.integral_mono_on hab hwq
    (hqi.const_mul (Real.exp (-rate*a))) (fun r hr => by
      apply mul_le_mul_of_nonneg_right ?_ (hqn r)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr.1 (neg_nonpos.mpr hrate)))
  rw [intervalIntegral.integral_const_mul] at hew hqw
  have henint : 0 ≤ ∫ r in a..b, e r := intervalIntegral.integral_nonneg hab hen
  have heq : Real.exp (-rate*b) * Real.exp (rate*(b-a)) = Real.exp (-rate*a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [slab_integral hab, slab_integral hab]
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (-rate*b))).mp
  rw [← mul_assoc, heq]
  have hm := mul_nonneg (Real.exp_pos (-rate*b)).le hm₁
  have hn := mul_nonneg (Real.exp_pos (-rate*b)).le henint
  nlinarith

/-- A single geometry-dependent constant bounds physical finite Galerkin evolutions
for every injective compact smooth trial space and every native L² datum. -/
theorem scalarGalerkinUniformEnergy
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let s : Icc lo hi := ⟨lo, le_rfl, hlt.le⟩
  ∃ A : ℝ, 1 ≤ A ∧
    ∀ (W : Type uW) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [FiniteDimensional ℝ W]
      (φ : Fin (Module.finrank ℝ W) → M → ℝ)
      (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
      (hφc : ∀ i, HasCompactSupport (φ i))
      (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
      (f₀ : Lp ℝ 2 μ₀) (F : Lp (Lp ℝ 2 μ₀) 2 ν),
      let J := scalarCompactTrialMap g₀ φ hφ hφc
      let raw := scalarCompactTrialFunction φ
      let u₀ := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ s f₀
      let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀
      let X := fun r => J (U r)
      let m := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
      let e := fun r => ∫ x, (g r).inner x
        (gradFun (g r) (raw (U r)) x) (gradFun (g r) (raw (U r)) x)
        ∂riemannianVolumeMeasure I M (g r)
      let data := ‖f₀‖^2 + ‖F‖^2
      U lo = u₀ ∧
      (∀ w : W,
        Integrable (fun x => (f₀ x - raw u₀ x) * raw w x)
          (riemannianVolumeMeasure I M (g lo)) ∧
        (∫ x, (f₀ x - raw u₀ x) * raw w x
          ∂riemannianVolumeMeasure I M (g lo)) = 0) ∧
      (∀ t ∈ Icc lo hi, 0 ≤ m t ∧ m t ≤ A * data ∧
        ‖scalarH1ToL2 g₀ (X t)‖^2 ≤ A * data) ∧
      MemLp X 2 ν ∧
      Integrable (fun r => ‖X r‖^2) ν ∧
      (∫ r, ‖X r‖^2 ∂ν) ≤ A * data ∧
      Integrable e ν ∧ 0 ≤ (∫ r, e r ∂ν) ∧
      (∫ r, e r ∂ν) ≤ A * data := by
  intro μ₀ ν s
  let d := Real.sqrt (C ^ Module.finrank ℝ E)
  let L := d*C
  let R := d * Real.exp ((κ+1)*(hi-lo))
  let A := max 1 (max R (max (d*R) (L*(hi-lo+1)*R)))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hC : 0 ≤ C := le_trans zero_le_one (hb lo s.property).1
  have hL : 0 ≤ L := mul_nonneg hd hC
  have hRn : 0 ≤ R := mul_nonneg hd (Real.exp_pos _).le
  have hRA : R ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hdRA : d*R ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLRA : L*(hi-lo+1)*R ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨A, le_max_left _ _, ?_⟩
  intro W _ _ _ φ hφ hφc hJ f₀ F J raw u₀ U X m e data
  have hdata : 0 ≤ data := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hinit : U lo = u₀ := scalarFiniteL2ForcedEvolution_initial
    g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀
  have hproj := scalarFiniteL2SourceProjection g₀ g hb φ hφ hφc hJ s f₀
  have hm₀ : m lo ≤ d*‖f₀‖^2 := by
    change (∫ x, (raw (U lo) x)^2 ∂riemannianVolumeMeasure I M (g lo)) ≤ _
    rw [hinit]
    exact hproj.2.2.2.1.trans (square_bound g₀ (g lo) (hb lo s.property) f₀)
  have hs := scalarFiniteL2EnergyBalance g₀ hg hlt hKD hb φ hφ hφc hJ hpde F
  have ht := hs.2.2.2.2 s u₀
  have he : Integrable e ν := ht.2.1.integrableOn_Icc
  have hen : ∀ r ∈ Icc lo hi, 0 ≤ e r := fun r hr => (ht.2.2.2.2.1 r hr).2.1
  have henint : 0 ≤ ∫ r, e r ∂ν := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hen r hr)
  have hm : ∀ t ∈ Icc lo hi, m t ≤ R*data := by
    intro t htmem
    have hh := (ht.2.2.2.2.2.2.2 κ hκ hR s ⟨t, htmem⟩ htmem.1).2.2.2.2
    have hbase : m lo + d*‖F‖^2 ≤ d*data := by dsimp only [data]; nlinarith
    calc
      m t ≤ Real.exp ((κ+1)*(t-lo)) * (m lo + d*‖F‖^2) := hh
      _ ≤ Real.exp ((κ+1)*(t-lo)) * (d*data) :=
        mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
      _ ≤ Real.exp ((κ+1)*(hi-lo)) * (d*data) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_right htmem.2 lo) (by linarith)))
          (mul_nonneg hd hdata)
      _ = R*data := by dsimp only [R]; ring
  have hq : (∫ r, scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r)
        (J (scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
          (projIcc lo hi hlt.le r) (F r)))
        (J (scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
          (projIcc lo hi hlt.le r) (F r))) ∂ν) ≤ d*‖F‖^2 :=
    (integral_mono hs.1 hs.2.2.1 (fun r => (hs.2.1 r).2)).trans hs.2.2.2.1
  have hweighted := ht.2.2.2.2.2.2.2 κ hκ hR s ⟨hi, hlt.le, le_rfl⟩ hlt.le
  have heb := weighted_energy_bound hlt.le (show 0 ≤ κ+1 by linarith)
    (ht.2.2.2.2.1 hi ⟨hlt.le, le_rfl⟩).1 he hs.1 hen
    (fun r => (hs.2.1 r).1) hweighted.1 hweighted.2.1 hweighted.2.2.1
  have henergy : (∫ r, e r ∂ν) ≤ R*data := by
    apply heb.trans
    calc
      _ ≤ Real.exp ((κ+1)*(hi-lo)) * (d*‖f₀‖^2+d*‖F‖^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hm₀ hq) (Real.exp_pos _).le
      _ = R*data := by dsimp only [R, data]; ring
  have hUc : ContinuousOn U (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using
      (scalarFiniteL2ForcedEvolution_absolutelyContinuous
        g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀).continuousOn
  have hXc : ContinuousOn X (Icc lo hi) := J.continuous.comp_continuousOn hUc
  have hXlp : MemLp X 2 ν := memLp_slab hXc
  have hXi : Integrable (fun r => ‖X r‖^2) ν := hXlp.norm.integrable_sq
  have hmc : ContinuousOn m (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using ht.1.continuousOn
  have hmi : Integrable m ν := hmc.integrableOn_Icc
  have hmInt : (∫ r, m r ∂ν) ≤ (hi-lo)*(R*data) := by
    have hh := integral_mono_ae hmi (integrable_const (R*data)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hm r hr)
    simpa only [ν, integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr hlt.le), smul_eq_mul] using hh
  have hnorm : (∫ r, ‖X r‖^2 ∂ν) ≤ L*(hi-lo+1)*R*data := by
    have hh := integral_mono_ae hXi ((hmi.add he).const_mul L) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hn := (scalarMetricFamilyForms_norm g₀ g hb ⟨r, hr⟩ (X r)).2.2.2.2
      have hp := scalarCompactTrialMap_physical g₀ g hb φ hφ hφc ⟨r, hr⟩ (U r) (U r)
      rw [hp.2.2.1, hp.2.2.2] at hn
      simpa only [L, d, m, e, raw, Pi.add_apply, pow_two] using hn)
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul, integral_add hmi he] at hh
    calc
      _ ≤ L*((∫ r, m r ∂ν)+(∫ r, e r ∂ν)) := hh
      _ ≤ L*((hi-lo)*(R*data)+R*data) :=
        mul_le_mul_of_nonneg_left (add_le_add hmInt henergy) hL
      _ = _ := by ring
  refine ⟨hinit, hproj.1, ?_, hXlp, hXi,
    hnorm.trans (mul_le_mul_of_nonneg_right hLRA hdata), he, henint,
    henergy.trans (mul_le_mul_of_nonneg_right hRA hdata)⟩
  intro t htmem
  refine ⟨(ht.2.2.2.2.1 t htmem).1,
    (hm t htmem).trans (mul_le_mul_of_nonneg_right hRA hdata), ?_⟩
  calc
    _ ≤ d*m t := trial_reference_mass_le g₀ hb φ hφ hφc ⟨t, htmem⟩ (U t)
    _ ≤ d*(R*data) := mul_le_mul_of_nonneg_left (hm t htmem) hd
    _ = (d*R)*data := (mul_assoc _ _ _).symm
    _ ≤ A*data := mul_le_mul_of_nonneg_right hdRA hdata

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
