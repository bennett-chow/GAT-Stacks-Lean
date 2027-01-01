/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMetricMassInverse

/-!
# The actual Galerkin energy barrier and strong initial trace

The finite physical energy inequality passes through the same weak mass limit.
Its continuous upper barrier gives strong approach to the original scalar L² datum.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
universe uW

private lemma continuous_le_of_ae {lo hi : ℝ} (hlt : lo < hi) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc lo hi)) (hh : ContinuousOn h (Icc lo hi))
    (ha : f ≤ᵐ[volume.restrict (Icc lo hi)] h) : ∀ t ∈ Icc lo hi, f t ≤ h t := by
  have he : f =ᵐ[volume.restrict (Icc lo hi)] fun t => min (f t) (h t) := by
    filter_upwards [ha] with t ht
    exact (min_eq_left ht).symm
  have ht := Measure.eqOn_Icc_of_ae_eq volume hlt.ne he hf (by fun_prop)
  intro t htk
  rw [ht htk]
  exact min_le_right _ _

private lemma integrable_slab_mul {lo hi : ℝ} {f w : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi)))
    (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * f r) (volume.restrict (Icc lo hi)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  apply hf.bdd_mul (c := R) (hw.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hR t ht

private lemma slab_interval {V : Type*} [NormedAddCommGroup V]
    {lo hi : ℝ} {f : ℝ → V} (hf : Integrable f (volume.restrict (Icc lo hi)))
    (a b : Icc lo hi) : IntervalIntegrable f volume a.val b.val :=
  (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hf (uIcc_subset_Icc a.property b.property))

private lemma barrier_continuous {lo hi rate m : ℝ} (hlt : lo < hi) {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi))) :
    ContinuousOn (fun t => Real.exp (rate*(t-lo))*m +
      ∫ r in lo..t, Real.exp (rate*(t-r))*f r) (Icc lo hi) := by
  have hw := integrable_slab_mul hf
    (show ContinuousOn (fun r => Real.exp (-rate*r)) (Icc lo hi) by fun_prop)
  have hc : ContinuousOn (fun t => ∫ r in lo..t, Real.exp (-rate*r)*f r) (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using
      intervalIntegral.continuousOn_primitive_interval (show
        IntegrableOn (fun r => Real.exp (-rate*r)*f r)
        (uIcc lo hi) volume by
          change Integrable (fun r => Real.exp (-rate*r)*f r) (volume.restrict (uIcc lo hi))
          simpa only [uIcc_of_le hlt.le] using hw)
  have he (t : ℝ) : (∫ r in lo..t, Real.exp (rate*(t-r))*f r) =
      Real.exp (rate*t) * ∫ r in lo..t, Real.exp (-rate*r)*f r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  exact (by fun_prop : ContinuousOn (fun t => Real.exp (rate*(t-lo))*m) (Icc lo hi)).add
    ((by fun_prop : ContinuousOn (fun t => Real.exp (rate*t)) (Icc lo hi)).mul hc)

private lemma weak_pair_upper {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    {lo hi : ℝ} (Q : ℝ → H₁ →L[ℝ] H₁ →L[ℝ] ℝ)
    (X : ℕ → ℝ → H₁) (V : ℝ → H₁) (σ : ℕ → ℕ)
    (hp : ∀ B : Lp H₁ 2 (volume.restrict (Icc lo hi)),
      Tendsto (fun n => ∫ r, Q r (X (σ n) r) (B r) ∂volume.restrict (Icc lo hi)) atTop
        (𝓝 (∫ r, Q r (V r) (B r) ∂volume.restrict (Icc lo hi))))
    (b : H₁) (R : ℝ → ℝ)
    (hR : Integrable R (volume.restrict (Icc lo hi)))
    (hV : Integrable (fun r => Q r (V r) b) (volume.restrict (Icc lo hi)))
    (hX : ∀ n, Integrable (fun r => Q r (X n r) b) (volume.restrict (Icc lo hi)))
    (hb : ∀ n r, r ∈ Icc lo hi → Q r (X n r) b ≤ R r) :
    (fun r => Q r (V r) b) ≤ᵐ[volume.restrict (Icc lo hi)] R := by
  classical
  let ν := volume.restrict (Icc lo hi)
  apply ae_le_of_forall_setIntegral_le hV hR
  intro s hs _hfin
  let B : Lp H₁ 2 ν := indicatorConstLp 2 hs (measure_ne_top ν s) b
  have he (Y : ℝ → H₁) : (fun r => Q r (Y r) (B r)) =ᵐ[ν]
      s.indicator (fun r => Q r (Y r) b) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
      (hμs := measure_ne_top ν s) (c := b)] with r hr
    change B r = s.indicator (fun _ => b) r at hr
    rw [hr]
    by_cases h : r ∈ s
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h,map_zero]
  have hi (Y : ℝ → H₁) : (∫ r, Q r (Y r) (B r) ∂ν) = ∫ r in s, Q r (Y r) b ∂ν :=
    (integral_congr_ae (he Y)).trans (integral_indicator hs)
  have ht := hp B
  change Tendsto (fun n => ∫ r, Q r (X (σ n) r) (B r) ∂ν) atTop
    (𝓝 (∫ r, Q r (V r) (B r) ∂ν)) at ht
  simp only [hi] at ht
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro n
  apply integral_mono_ae (hX (σ n)).integrableOn hR.integrableOn
  filter_upwards [ae_mono (Measure.restrict_le_self)
    (ae_restrict_mem measurableSet_Icc)] with r hr
  exact hb (σ n) r hr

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Native Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility with the native topology. -/
private local instance : BorelSpace M := ⟨rfl⟩

section Geometry
variable (g₀ : SmoothRiemannianMetric I M)
variable {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
variable (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
variable (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
variable (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
local notation "K" => Icc lo hi
local notation "ν" => volume.restrict K
local notation "L" => Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
local notation "H₁" => TensorH1Compl g₀ 0 0

private lemma finite_barrier {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
    (hpde : ∀ t ∈ K, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ) (hR : ∀ t ∈ K, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (f₀ : L) (F : Lp L 2 ν) :
    let pt := projIcc lo hi hlt.le
    let s : K := ⟨lo,le_rfl,hlt.le⟩
    let u₀ := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ s f₀
    let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀
    let Hsrc := fun r => ∫ x, (F r x)^2 ∂riemannianVolumeMeasure I M (g (pt r))
    let M₀ := ∫ x, (f₀ x)^2 ∂riemannianVolumeMeasure I M (g lo)
    let B := fun t => Real.exp ((κ+1)*(t-lo))*M₀ +
      ∫ r in lo..t, Real.exp ((κ+1)*(t-r))*Hsrc r
    Integrable Hsrc ν ∧ ContinuousOn B K ∧ B lo = M₀ ∧
    ∀ t : K, Integrable (fun x => (scalarCompactTrialFunction φ (U t) x)^2)
      (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, (scalarCompactTrialFunction φ (U t) x)^2
        ∂riemannianVolumeMeasure I M (g t)) ≤ B t := by
  intro pt s u₀ U Hsrc M₀ B
  have he := scalarFiniteL2EnergyBalance g₀ hg hlt hKD hb φ hφ hφc hJ hpde F
  have hsource : Integrable Hsrc ν := he.2.2.1
  refine ⟨hsource,barrier_continuous hlt hsource,by simp [B],?_⟩
  intro t
  have ht := (he.2.2.2.2 s u₀).2.2.2.2.2.2.2 κ hκ hR s t t.property.1
  have hi : Integrable (fun x => (scalarCompactTrialFunction φ (U t) x)^2)
      (riemannianVolumeMeasure I M (g t)) := by
    simpa only [pow_two] using
      (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc t (U t) (U t)).1
  refine ⟨hi,?_⟩
  let Q := fun r => scalarMetricFamilyMass g₀ g hb (pt r)
    (scalarCompactTrialMap g₀ φ hφ hφc
      (scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ (pt r) (F r)))
    (scalarCompactTrialMap g₀ φ hφ hφc
      (scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ (pt r) (F r)))
  have hQi : Integrable Q ν := he.1
  have hQle : ∀ r, Q r ≤ Hsrc r := fun r => (he.2.1 r).2
  have hinit : (∫ x, (scalarCompactTrialFunction φ (U lo) x)^2
      ∂riemannianVolumeMeasure I M (g lo)) ≤ M₀ := by
    have hu : U lo = u₀ := scalarFiniteL2ForcedEvolution_initial g₀ hg hlt hKD hb
      φ hφ hφc hJ F s u₀
    rw [hu]
    exact (scalarFiniteL2SourceProjection g₀ g hb φ hφ hφc hJ s f₀).2.2.2.1
  have hweight : ContinuousOn (fun r => Real.exp ((κ+1)*(t.val-r))) K := by fun_prop
  have hle := intervalIntegral.integral_mono_on t.property.1
    (slab_interval (integrable_slab_mul hQi hweight) s t)
    (slab_interval (integrable_slab_mul hsource hweight) s t)
    (fun r _ => mul_le_mul_of_nonneg_left (hQle r) (Real.exp_pos _).le)
  exact ht.2.2.2.1.trans (add_le_add
    (mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le) hle)

private lemma mass_l2_eq (t : K) (a b : H₁) :
    scalarMetricFamilyMass g₀ g hb t a b =
      scalarL2MetricFamilyMass g₀ g hb t (scalarH1ToL2 g₀ a) (scalarH1ToL2 g₀ b) := by
  rw [(scalarL2MetricFamilyMass_pair g₀ g hb t _ _).2]
  change ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv g₀ (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv g₀ (g t) (hb t t.property) b)⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae g₀ (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae g₀ (g t) (hb t t.property) b).2] with x ha hb'
  simp only [Real.inner_apply,ha,hb']

include hg hKD in
private lemma time_pair_integrable (V : Lp H₁ 2 ν) (b : H₁) :
    Integrable (fun r => scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r) (V r) b) ν := by
  have hc := (scalarMetricFamilyForms_continuous g₀ hg hKD hb).1
  have hm : AEStronglyMeasurable
      (fun r => scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r) (V r) b) ν :=
    pair_aestronglyMeasurable (scalarMetricFamilyMass g₀ g hb) hc
      (projIcc lo hi hlt.le) (continuous_projIcc : Continuous (projIcc lo hi hlt.le))
      ν V (fun _ => b)
      (Lp.aestronglyMeasurable V) aestronglyMeasurable_const
  have hV : Integrable (fun r => ‖V r‖) ν :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp V)).norm
  apply (hV.mul_const (Real.sqrt (C ^ Module.finrank ℝ E)*C*‖b‖)).mono' hm
  exact ae_of_all _ fun r => by
    rw [Real.norm_eq_abs]
    convert (scalarMetricFamilyForms_bound g₀ g hb (projIcc lo hi hlt.le r) (V r) b).1 using 1
    ring

include hg hKD in
private lemma limit_barrier (X : ℕ → ℝ → H₁)
    (hX : ∀ n, ContinuousOn (X n) K) (B : ℝ → ℝ) (hB : ContinuousOn B K)
    (hXB : ∀ n (t : K), scalarMetricFamilyMass g₀ g hb t (X n t) (X n t) ≤ B t)
    (V : Lp H₁ 2 ν) (σ : ℕ → ℕ)
    (hweak : ∀ T : Lp H₁ 2 ν,
      Tendsto (fun n => ∫ r, scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r)
        (X (σ n) r) (T r) ∂ν) atTop
        (𝓝 (∫ r, scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r) (V r) (T r) ∂ν)))
    (ell : K → L →L[ℝ] ℝ)
    (hellc : ∀ b : L, Continuous (fun t => ell t b))
    (hellae : ∀ b : L, (fun r => ell (projIcc lo hi hlt.le r) b) =ᵐ[ν]
      (fun r => ∫ x, scalarH1ToL2 g₀ (V r) x*b x
        ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r)))) :
    ∀ t : K,
      scalarL2MetricFamilyMass g₀ g hb t
        ((scalarMetricMassEquiv g₀ g hb t).symm (ell t))
        ((scalarMetricMassEquiv g₀ g hb t).symm (ell t)) ≤ B t := by
  let pt := projIcc lo hi hlt.le
  let m := scalarMetricFamilyMass g₀ g hb
  let lm := scalarL2MetricFamilyMass g₀ g hb
  have hc := (scalarMetricFamilyForms_continuous g₀ hg hKD hb).1
  have hfixed (b : H₁) : ∀ t : K,
      2 * ell t (scalarH1ToL2 g₀ b) - m t b b ≤ B t := by
    have hmc : Continuous (fun r => m (pt r) b b) :=
      Continuous.comp (g := fun q : K × (H₁ × H₁) => m q.1 q.2.1 q.2.2)
        (f := fun r : ℝ => (pt r,(b,b))) hc
        ((continuous_projIcc : Continuous pt).prodMk (continuous_const.prodMk continuous_const))
    let R := fun r => (B r + m (pt r) b b)/2
    have hRc : ContinuousOn R K := (hB.add hmc.continuousOn).div_const 2
    have hx : ∀ n, Integrable (fun r => m (pt r) (X n r) b) ν := by
      intro n
      exact (Continuous.comp_continuousOn
        (g := fun q : K × (H₁ × H₁) => m q.1 q.2.1 q.2.2)
        (f := fun r : ℝ => (pt r,(X n r,b))) hc
        ((continuous_projIcc : Continuous pt).continuousOn.prodMk
          ((hX n).prodMk continuousOn_const))).integrableOn_Icc
    have hbound : ∀ n r, r ∈ K → m (pt r) (X n r) b ≤ R r := by
      intro n r hr
      have hn := (scalarMetricFamilyForms_norm g₀ g hb (⟨r,hr⟩ : K) (X n r-b)).1
      have hm := hXB n ⟨r,hr⟩
      have hsym := (scalarMetricFamilyForms_symm g₀ g hb (⟨r,hr⟩ : K) b (X n r)).1
      change 0 ≤ m ⟨r,hr⟩ (X n r-b) (X n r-b) at hn
      change m ⟨r,hr⟩ b (X n r) = m ⟨r,hr⟩ (X n r) b at hsym
      simp only [map_sub,sub_apply] at hn
      rw [hsym] at hn
      dsimp only [R,pt]
      rw [projIcc_of_mem hlt.le hr]
      linarith
    have hh := weak_pair_upper (fun r => m (pt r)) X V σ hweak b R
      hRc.integrableOn_Icc (time_pair_integrable g₀ hg hlt hKD hb V b) hx hbound
    have he : (fun r => ell (pt r) (scalarH1ToL2 g₀ b)) =ᵐ[ν]
        (fun r => m (pt r) (V r) b) := by
      filter_upwards [hellae (scalarH1ToL2 g₀ b)] with r hr
      rw [hr,mass_l2_eq g₀ hb]
      exact (scalarL2MetricFamilyMass_pair g₀ g hb (pt r) _ _).2.symm
    have hcont : ContinuousOn (fun r => 2*ell (pt r) (scalarH1ToL2 g₀ b)-m (pt r) b b) K :=
      (((hellc _).comp
        (continuous_projIcc : Continuous (projIcc lo hi hlt.le))).const_mul 2).sub hmc
        |>.continuousOn
    have hae :
        (fun r => 2*ell (pt r) (scalarH1ToL2 g₀ b)-m (pt r) b b) ≤ᵐ[ν] B := by
      filter_upwards [he,hh] with r hr hb'
      rw [hr]
      change m (pt r) (V r) b ≤ (B r+m (pt r) b b)/2 at hb'
      linarith
    intro t
    simpa only [pt,projIcc_of_mem hlt.le t.property] using
      continuous_le_of_ae hlt hcont hB hae t t.property
  intro t
  have hcset : IsClosed {b : L | 2*ell t b-lm t b b ≤ B t} :=
    isClosed_le (by fun_prop) continuous_const
  have hsub : range (scalarH1ToL2 g₀) ⊆ {b : L | 2*ell t b-lm t b b ≤ B t} := by
    rintro _ ⟨b,rfl⟩
    change 2*ell t (scalarH1ToL2 g₀ b)-
      scalarL2MetricFamilyMass g₀ g hb t (scalarH1ToL2 g₀ b) (scalarH1ToL2 g₀ b) ≤ B t
    rw [← mass_l2_eq g₀ hb]
    exact hfixed b t
  let u := (scalarMetricMassEquiv g₀ g hb t).symm (ell t)
  have hh := closure_minimal hsub hcset ((scalarH1ToL2_denseRange g₀) u)
  have he : ell t u = lm t u u := by
    have hu := (scalarMetricMassEquiv g₀ g hb t).apply_symm_apply (ell t)
    exact (congrArg (fun f : L →L[ℝ] ℝ => f u) hu).symm.trans
      (scalarMetricMassEquiv_pair g₀ g hb t u u).2.2
  change 2*ell t u-lm t u u ≤ B t at hh
  rw [he] at hh
  linarith

omit [I.Boundaryless] in
private lemma mass_coercive (t : K) (f : L) :
    ‖f‖^2 ≤ Real.sqrt (C ^ Module.finrank ℝ E) * scalarL2MetricFamilyMass g₀ g hb t f f := by
  let μ := riemannianVolumeMeasure I M (g t)
  have hv := volumeMeasure_le (g t) g₀
    (lt_of_lt_of_le zero_lt_one (hb t t.property).1)
    (fun x v => ((metricUniformEquivalentOn_symm (hb t t.property)).2
      x (mem_univ x) v).2)
  have hi : Integrable (fun x => (f x)^2) μ := by
    simpa only [pow_two] using (scalarL2MetricFamilyMass_pair g₀ g hb t f f).1
  have hh := integral_mono_measure hv (ae_of_all _ (fun x => sq_nonneg (f x)))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  have he : (∫ x, (f x)^2 ∂riemannianVolumeMeasure I M g₀) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,pow_two]
  rw [he] at hh
  simpa only [integral_smul_measure,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul,pow_two,← (scalarL2MetricFamilyMass_pair g₀ g hb t f f).2] using hh

include hg hKD in
omit [I.Boundaryless] in
private lemma strong_initial (ell : K → L →L[ℝ] ℝ)
    (hc : ∀ b : L, Continuous (fun t => ell t b)) (f₀ : L)
    (he : ∀ b, ell (⟨lo,le_rfl,hlt.le⟩ : K) b =
      scalarL2MetricFamilyMass g₀ g hb ⟨lo,le_rfl,hlt.le⟩ f₀ b)
    (B : ℝ → ℝ) (hB : ContinuousOn B K)
    (hB0 : B lo = scalarL2MetricFamilyMass g₀ g hb ⟨lo,le_rfl,hlt.le⟩ f₀ f₀)
    (hbound : ∀ t : K,
      scalarL2MetricFamilyMass g₀ g hb t
        ((scalarMetricMassEquiv g₀ g hb t).symm (ell t))
        ((scalarMetricMassEquiv g₀ g hb t).symm (ell t)) ≤ B t) :
    Tendsto (fun t : K => (scalarMetricMassEquiv g₀ g hb t).symm (ell t))
      (𝓝 (⟨lo,le_rfl,hlt.le⟩ : K)) (𝓝 f₀) := by
  let s : K := ⟨lo,le_rfl,hlt.le⟩
  let u := fun t : K => (scalarMetricMassEquiv g₀ g hb t).symm (ell t)
  let m := scalarL2MetricFamilyMass g₀ g hb
  let A := Real.sqrt (C ^ Module.finrank ℝ E)
  have hp (t : K) (b : L) : m t (u t) b = ell t b := by
    rw [← (scalarMetricMassEquiv_pair g₀ g hb t (u t) b).2.2]
    exact congrArg (fun f : L →L[ℝ] ℝ => f b)
      ((scalarMetricMassEquiv g₀ g hb t).apply_symm_apply (ell t))
  have hs (t : K) (a b : L) : m t a b = m t b a := by
    rw [(scalarL2MetricFamilyMass_pair g₀ g hb t a b).2,
      (scalarL2MetricFamilyMass_pair g₀ g hb t b a).2]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have hnorm (t : K) : ‖u t-f₀‖^2 ≤ A * (B t-2*ell t f₀+m t f₀ f₀) := by
    have hz := mass_coercive g₀ hb t (u t-f₀)
    change ‖u t-f₀‖^2 ≤ A*m t (u t-f₀) (u t-f₀) at hz
    simp only [map_sub,sub_apply] at hz
    rw [hs t f₀ (u t),hp t f₀] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (by linarith [hbound t]) (Real.sqrt_nonneg _))
  have hm : Continuous (fun t : K => m t f₀ f₀) :=
    Continuous.comp (g := fun q : K × (L × L) => m q.1 q.2.1 q.2.2)
      (f := fun t : K => (t,(f₀,f₀)))
      (scalarL2MetricFamilyMass_continuous g₀ g hb hg hKD)
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have ht : Tendsto (fun t : K => A*(B t-2*ell t f₀+m t f₀ f₀)) (𝓝 s) (𝓝 0) := by
    have hBc : Continuous (fun t : K => B t) := continuousOn_iff_continuous_domRestrict.mp hB
    have ht' := (((hBc.sub ((hc f₀).const_mul 2)).add hm).const_mul A).tendsto s
    have hz : A*(B s-2*ell s f₀+m s f₀ f₀)=0 := by
      change A*(B lo-2*ell ⟨lo,le_rfl,hlt.le⟩ f₀+m ⟨lo,le_rfl,hlt.le⟩ f₀ f₀)=0
      rw [hB0,he]
      ring
    simpa only [Pi.sub_apply,Pi.add_apply,hz] using ht'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with t ht'
  rw [dist_eq_norm]
  have hh := (hnorm t).trans_lt ht'
  nlinarith [norm_nonneg (u t-f₀)]

end Geometry

/-- The actual finite physical energy barrier passes to the same mass limit and
gives strong scalar L² approach to the original initial datum. -/
theorem scalarGalerkinInitialStrongTrace
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (W : ℕ → Type uW) [∀ n, NormedAddCommGroup (W n)]
    [∀ n, InnerProductSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
    (φ : ∀ n, Fin (Module.finrank ℝ (W n)) → M → ℝ)
    (hφ : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (φ n i))
    (hφc : ∀ n i, HasCompactSupport (φ n i))
    (hJ : ∀ n, Injective (scalarCompactTrialMap (W := W n) g₀ (φ n) (hφ n) (hφc n)))
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2
      (volume.restrict (Icc lo hi))) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let s : K := ⟨lo,le_rfl,hlt.le⟩
  let m := scalarMetricFamilyMass g₀ g hb
  let J := fun n => scalarCompactTrialMap (W := W n) g₀ (φ n) (hφ n) (hφc n)
  let a₀ := fun n => scalarFiniteL2SourceCoefficient (W := W n)
    g₀ g hb (φ n) (hφ n) (hφc n) (hJ n) s f₀
  let U := fun n => scalarFiniteL2ForcedEvolution (W := W n)
    g₀ hg hlt hKD hb (φ n) (hφ n) (hφc n) (hJ n) F s (a₀ n)
  let X := fun n r => J n (U n r)
  let Hsrc := fun r => ∫ x, (F r x)^2 ∂riemannianVolumeMeasure I M (g (pt r))
  let M₀ := ∫ x, (f₀ x)^2 ∂riemannianVolumeMeasure I M (g lo)
  let barrier := fun t => Real.exp ((κ+1)*(t-lo))*M₀ +
    ∫ r in lo..t, Real.exp ((κ+1)*(t-r))*Hsrc r
  Integrable Hsrc ν ∧ (∀ r, 0 ≤ Hsrc r) ∧
  ContinuousOn barrier K ∧ barrier lo = M₀ ∧
  (∀ n (t : K),
    Integrable (fun x => (scalarCompactTrialFunction (φ n) (U n t) x)^2)
      (riemannianVolumeMeasure I M (g t)) ∧
    (∫ x, (scalarCompactTrialFunction (φ n) (U n t) x)^2
      ∂riemannianVolumeMeasure I M (g t)) ≤ barrier t) ∧
  ∀ (V : Lp (TensorH1Compl g₀ 0 0) 2 ν) (σ : ℕ → ℕ), StrictMono σ →
    (∀ B : Lp (TensorH1Compl g₀ 0 0) 2 ν,
      Tendsto (fun n => ∫ r, m (pt r) (X (σ n) r) (B r) ∂ν) atTop
        (𝓝 (∫ r, m (pt r) (V r) (B r) ∂ν))) →
    ∀ (ell : K → (L →L[ℝ] ℝ)) (Q : ℝ), 0 ≤ Q →
      (∀ t, ‖ell t‖ ≤ Q) →
      (∀ b : L, Continuous (fun t => ell t b)) →
      (∀ b : L,
        (fun r => ell (pt r) b) =ᵐ[ν]
          (fun r => ∫ x, scalarH1ToL2 g₀ (V r) x*b x
            ∂riemannianVolumeMeasure I M (g (pt r)))) →
      (∀ b : L, ell s b = ∫ x, f₀ x*b x ∂riemannianVolumeMeasure I M (g lo)) →
      let u := fun t : K => (scalarMetricMassEquiv g₀ g hb t).symm (ell t)
      (fun r => u (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V r)) ∧
      (∀ b : L, Continuous (fun t => ⟪u t,b⟫_ℝ)) ∧
      u s = f₀ ∧
      (∀ t : K,
        Integrable (fun x => (u t x)^2) (riemannianVolumeMeasure I M (g t)) ∧
        0 ≤ (∫ x, (u t x)^2 ∂riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, (u t x)^2 ∂riemannianVolumeMeasure I M (g t)) ≤ barrier t) ∧
      Tendsto u (𝓝 s) (𝓝 f₀) ∧
      Tendsto (fun r => u (pt r)) (𝓝[K] lo) (𝓝 f₀)
 := by
  intro μ₀ L K ν pt s m J a₀ U X Hsrc M₀ barrier
  have hf (n : ℕ) := finite_barrier g₀ hg hlt hKD hb (φ n) (hφ n) (hφc n) (hJ n)
    hpde κ hκ hR f₀ F
  have hBc : ContinuousOn barrier K := (hf 0).2.1
  have hB0 : barrier lo = M₀ := (hf 0).2.2.1
  have hfinite (n : ℕ) (t : K) :
      Integrable (fun x => (scalarCompactTrialFunction (φ n) (U n t) x)^2)
        (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, (scalarCompactTrialFunction (φ n) (U n t) x)^2
        ∂riemannianVolumeMeasure I M (g t)) ≤ barrier t := (hf n).2.2.2 t
  refine ⟨(hf 0).1,fun r => integral_nonneg (fun x => sq_nonneg (F r x)),hBc,hB0,hfinite,?_⟩
  intro V σ _hσ hweak ell Q hQ hell hellc hellae hell0 u
  have hX (n : ℕ) : ContinuousOn (X n) K := by
    have hh := (scalarFiniteL2ForcedEvolution_absolutelyContinuous g₀ hg hlt hKD hb
      (φ n) (hφ n) (hφc n) (hJ n) F s (a₀ n)).continuousOn
    apply (J n).continuous.comp_continuousOn
    simpa only [uIcc_of_le hlt.le] using hh
  have hXB (n : ℕ) (t : K) : m t (X n t) (X n t) ≤ barrier t := by
    change scalarMetricFamilyMass g₀ g hb t (J n (U n t)) (J n (U n t)) ≤ barrier t
    rw [(scalarCompactTrialMap_physical g₀ g hb (φ n) (hφ n) (hφc n) t (U n t) (U n t)).2.2.1]
    simpa only [pow_two] using (hfinite n t).2
  have hlim : ∀ t : K, scalarL2MetricFamilyMass g₀ g hb t (u t) (u t) ≤ barrier t :=
    limit_barrier g₀ hg hlt hKD hb X hX barrier hBc hXB V σ hweak ell hellc hellae
  obtain ⟨N,hN,A,hAn,hAp,hAc,hAic,hAu,hrec⟩ :=
    scalarMetricMassInverse g₀ g hb hg hlt hKD
  have hA : scalarMetricMassEquiv g₀ g hb = A := by
    apply hAu
    intro t f b
    exact (scalarMetricMassEquiv_pair g₀ g hb t f b).2.1
  rw [← hA] at hrec
  have hr := hrec ell Q hQ hell hellc
  have hstrong : Tendsto u (𝓝 s) (𝓝 f₀) := by
    apply strong_initial g₀ hg hlt hKD hb ell hellc f₀ _ barrier hBc _ hlim
    · intro b
      exact (hell0 b).trans (scalarL2MetricFamilyMass_pair g₀ g hb s f₀ b).2.symm
    · exact hB0.trans (by
        simpa only [M₀,pow_two] using (scalarL2MetricFamilyMass_pair g₀ g hb s f₀ f₀).2.symm)
  refine ⟨hr.2.2.2.2.2 (fun r => scalarH1ToL2 g₀ (V r)) hellae,
    hr.2.1,hr.2.2.2.2.1 f₀ hell0,?_,hstrong,?_⟩
  · intro t
    have hp := scalarL2MetricFamilyMass_pair g₀ g hb t (u t) (u t)
    refine ⟨by simpa only [pow_two] using hp.1,integral_nonneg (fun x => sq_nonneg _),?_⟩
    calc
      _ = scalarL2MetricFamilyMass g₀ g hb t (u t) (u t) := by
        simpa only [pow_two] using hp.2.symm
      _ ≤ barrier t := hlim t
  · have hp : Tendsto pt (𝓝[K] lo) (𝓝 s) := by
      have hh : Tendsto pt (𝓝[K] lo) (𝓝 (pt lo)) :=
        ((continuous_projIcc : Continuous pt).tendsto lo).mono_left nhdsWithin_le_nhds
      simpa only [pt,projIcc_of_mem hlt.le (show lo ∈ K from ⟨le_rfl,hlt.le⟩)] using hh
    exact hstrong.comp hp

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
