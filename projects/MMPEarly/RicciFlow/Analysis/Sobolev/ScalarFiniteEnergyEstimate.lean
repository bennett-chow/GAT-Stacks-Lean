/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteEnergyBalance
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated physical energy for finite scalar evolution

Time integrability is produced from actual compact scalar trials and the smooth
metric family. The mass inverse of the load supplies the physical forcing energy.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma integral_within_slab {lo hi : ℝ} {F F' : ℝ → ℝ}
    (hc : ContinuousOn F (Icc lo hi))
    (hd : ∀ t ∈ Icc lo hi, HasDerivWithinAt F (F' t) (Icc lo hi) t)
    (hF' : ContinuousOn F' (Icc lo hi)) (a b : Icc lo hi) :
    ∫ r in a.val..b.val, F' r = F b.val - F a.val := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hc.mono (uIcc_subset_Icc a.property b.property))
  · intro r hr
    have hrlo : lo < r := (le_min a.property.1 b.property.1).trans_lt hr.1
    have hrhi : r < hi := hr.2.trans_le (max_le a.property.2 b.property.2)
    exact ((hd r ⟨hrlo.le, hrhi.le⟩).hasDerivAt
      (Icc_mem_nhds hrlo hrhi)).hasDerivWithinAt
  · exact (hF'.mono (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)


private lemma integrated_balance {lo hi : ℝ} {F e R l : ℝ → ℝ}
    (hF : ContinuousOn F (Icc lo hi)) (he : ContinuousOn e (Icc lo hi))
    (hR : ContinuousOn R (Icc lo hi)) (hl : ContinuousOn l (Icc lo hi))
    (hd : ∀ t ∈ Icc lo hi,
      HasDerivWithinAt F (2 * l t - 2 * e t - R t) (Icc lo hi) t)
    (a b : Icc lo hi) :
    IntervalIntegrable e volume a.val b.val ∧
    IntervalIntegrable R volume a.val b.val ∧
    IntervalIntegrable l volume a.val b.val ∧
    F b.val + 2 * (∫ r in a.val..b.val, e r) =
      F a.val + 2 * (∫ r in a.val..b.val, l r) - ∫ r in a.val..b.val, R r := by
  have hei := (he.mono (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)
  have hRi := (hR.mono (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)
  have hli := (hl.mono (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)
  refine ⟨hei, hRi, hli, ?_⟩
  have hh := integral_within_slab hF hd (((hl.const_mul 2).sub (he.const_mul 2)).sub hR) a b
  rw [intervalIntegral.integral_sub ((hli.const_mul 2).sub (hei.const_mul 2)) hRi,
    intervalIntegral.integral_sub (hli.const_mul 2) (hei.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
  linarith

private lemma weighted_balance {lo hi : ℝ} {F e q d : ℝ → ℝ} (rate : ℝ)
    (hF : ContinuousOn F (Icc lo hi)) (he : ContinuousOn e (Icc lo hi))
    (hq : ContinuousOn q (Icc lo hi)) (hdc : ContinuousOn d (Icc lo hi))
    (hd : ∀ t ∈ Icc lo hi, HasDerivWithinAt F (d t) (Icc lo hi) t)
    (hen : ∀ t ∈ Icc lo hi, 0 ≤ e t)
    (hbound : ∀ t ∈ Icc lo hi, d t ≤ q t - 2 * e t + rate * F t)
    (a b : Icc lo hi) (hab : a.val ≤ b.val) :
    IntervalIntegrable (fun r => Real.exp (-rate * r) * e r) volume a.val b.val ∧
    IntervalIntegrable (fun r => Real.exp (-rate * r) * q r) volume a.val b.val ∧
    Real.exp (-rate * b.val) * F b.val +
        2 * (∫ r in a.val..b.val, Real.exp (-rate * r) * e r) ≤
      Real.exp (-rate * a.val) * F a.val +
        ∫ r in a.val..b.val, Real.exp (-rate * r) * q r ∧
    F b.val ≤ Real.exp (rate * (b.val - a.val)) * F a.val +
      ∫ r in a.val..b.val, Real.exp (rate * (b.val - r)) * q r := by
  let w := fun r : ℝ => Real.exp (-rate * r)
  have hw : ContinuousOn w (Icc lo hi) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id :
      Continuous (fun r : ℝ => -rate * r))).continuousOn
  have hei := ((hw.mul he).mono
    (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)
  have hqi := ((hw.mul hq).mono
    (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)
  change IntervalIntegrable (fun r => w r * e r) volume a.val b.val at hei
  change IntervalIntegrable (fun r => w r * q r) volume a.val b.val at hqi
  have hdc' := hw.mul (hdc.sub (hF.const_mul rate))
  have hdi := (hdc'.mono (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)
  have hd' (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivWithinAt (fun r => w r * F r) (w t * (d t - rate * F t)) (Icc lo hi) t := by
    have hh := (((hasDerivAt_id t).const_mul (-rate)).exp.hasDerivWithinAt).mul (hd t ht)
    convert hh using 1
    · rfl
    · dsimp only [w, id_eq]
      ring
  have hftc := integral_within_slab (hw.mul hF) hd' hdc' a b
  have hmono := intervalIntegral.integral_mono_on hab hdi (hqi.sub (hei.const_mul 2)) (by
    intro t ht
    have htK : t ∈ Icc lo hi := ⟨a.property.1.trans ht.1, ht.2.trans b.property.2⟩
    have hh := mul_le_mul_of_nonneg_left (hbound t htK) (Real.exp_pos (-rate * t)).le
    dsimp only [w, Pi.mul_apply, Pi.sub_apply]
    nlinarith)
  simp only [Pi.mul_apply, Pi.sub_apply] at hmono hftc
  rw [hftc, intervalIntegral.integral_sub hqi (hei.const_mul 2),
    intervalIntegral.integral_const_mul] at hmono
  have hwbound : w b.val * F b.val + 2 * (∫ r in a.val..b.val, w r * e r) ≤
      w a.val * F a.val + ∫ r in a.val..b.val, w r * q r := by linarith
  refine ⟨hei, hqi, hwbound, ?_⟩
  have hn : 0 ≤ ∫ r in a.val..b.val, w r * e r :=
    intervalIntegral.integral_nonneg hab (fun r hr =>
      mul_nonneg (Real.exp_pos _).le (hen r ⟨a.property.1.trans hr.1,
        hr.2.trans b.property.2⟩))
  have hm : w b.val * F b.val ≤ w a.val * F a.val +
      ∫ r in a.val..b.val, w r * q r := by linarith
  have hwprod (x : ℝ) : Real.exp (rate * b.val) * w x =
      Real.exp (rate * (b.val - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    F b.val = Real.exp (rate * b.val) * (w b.val * F b.val) := by
      rw [← mul_assoc, hwprod]
      simp
    _ ≤ Real.exp (rate * b.val) * (w a.val * F a.val +
        ∫ r in a.val..b.val, w r * q r) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = Real.exp (rate * (b.val - a.val)) * F a.val +
        ∫ r in a.val..b.val, Real.exp (rate * (b.val - r)) * q r := by
      rw [mul_add, ← mul_assoc, hwprod, ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      rw [← mul_assoc, hwprod]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

section Forcing
variable (g₀ : SmoothRiemannianMetric I M)
  {g : ℝ → SmoothRiemannianMetric I M} {lo hi : ℝ} (hlt : lo < hi) {C : ℝ}
  (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
  (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J)
  (f : Icc lo hi → W →L[ℝ] ℝ)

/-- The physical forcing energy is the mass of the actual mass-inverse load vector. -/
def scalarFiniteForcingEnergy (r : ℝ) : ℝ :=
  let t := projIcc lo hi hlt.le r
  let B := scalarFiniteForcing g₀ hb J hJ f t
  scalarMetricFamilyMass g₀ g hb t (J B) (J B)

/-- The physical forcing energy is nonnegative, including its clamped extension. -/
theorem scalarFiniteForcingEnergy_nonneg (r : ℝ) :
    0 ≤ scalarFiniteForcingEnergy g₀ hlt hb J hJ f r :=
  (scalarMetricFamilyForms_norm g₀ g hb _ _).1

/-- Actual metric and inverse-mass continuity produce forcing-energy continuity. -/
theorem scalarFiniteForcingEnergy_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : Icc lo hi ⊆ D.regular)
    (hf : Continuous f) : Continuous (scalarFiniteForcingEnergy g₀ hlt hb J hJ f) := by
  have hB := scalarFiniteForcing_continuous g₀ hg hKD hb J hJ f hf
  have hT : Continuous (projIcc lo hi hlt.le) := continuous_projIcc
  have hl : Continuous (fun r : ℝ => f (projIcc lo hi hlt.le r)
      (scalarFiniteForcing g₀ hb J hJ f (projIcc lo hi hlt.le r))) :=
    (hf.comp hT).clm_apply (hB.comp hT)
  apply hl.congr
  intro r
  exact (scalarFiniteForcing_pair g₀ hb J hJ f (projIcc lo hi hlt.le r)
    (scalarFiniteForcing g₀ hb J hJ f (projIcc lo hi hlt.le r))).symm

/-- Positivity of physical mass gives coefficient-one Young control of the actual load. -/
theorem scalarFiniteForcingEnergy_young (t : Icc lo hi) (w : W) :
    2 * f t w ≤ scalarFiniteForcingEnergy g₀ hlt hb J hJ f t.val +
      scalarMetricFamilyMass g₀ g hb t (J w) (J w) := by
  let B := scalarFiniteForcing g₀ hb J hJ f t
  let m := scalarMetricFamilyMass g₀ g hb t
  have hn := (scalarMetricFamilyForms_norm g₀ g hb t (J (B - w))).1
  have hs := (scalarMetricFamilyForms_symm g₀ g hb t (J w) (J B)).1
  have hp := scalarFiniteForcing_pair g₀ hb J hJ f t w
  dsimp only [scalarFiniteForcingEnergy]
  rw [projIcc_of_mem _ t.property]
  simp only [map_sub, sub_apply] at hn
  rw [hs, hp] at hn
  linarith
end Forcing

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma trace_joint {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun p : ℝ × M => traceTimeDerivMetric (I := I) g p.1 p.2)
      (D.regular ×ˢ (univ : Set M)) := by
  apply continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    (I := I) (g := g) D.regular_isOpen
  intro α i j
  apply chartGramMatrix_joint_contMDiffOn g D.regular
  intro p hp
  exact (hg.metricCLMSmoothAt (t := p.1) (x := p.2)
    (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private lemma raw_joint (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    {K : Set ℝ} {U : ℝ → W} (hU : ContinuousOn U K) :
    ContinuousOn (fun p : ℝ × M => scalarCompactTrialFunction φ (U p.1) p.2)
      (K ×ˢ (univ : Set M)) := by
  apply continuousOn_finsetSum
  intro i _
  exact (continuousOn_const.inner
    (hU.comp continuous_fst.continuousOn (fun _ hp => hp.1))).mul
      ((hφ i).continuous.comp continuous_snd).continuousOn

omit [I.Boundaryless] in
private lemma curvature_mass_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {K : Set ℝ} (hKD : K ⊆ D.regular)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) {U : ℝ → W} (hU : ContinuousOn U K)
    (htrace : ∀ t ∈ K, ∀ x : M,
      traceTimeDerivMetric (I := I) g t x = -2 * metricScalarAt (g t) x) :
    ContinuousOn (fun t => ∫ x, metricScalarAt (g t) x *
      (scalarCompactTrialFunction φ (U t) x)^2 ∂riemannianVolumeMeasure I M (g t)) K := by
  obtain ⟨Kx, hKx, hsub⟩ := scalarCompactTrialFunction_support φ hφc
  have ht := (trace_joint hg).mono (prod_mono hKD Subset.rfl)
  have hr := raw_joint φ hφ hU
  have hgram := fun α i j => (hg.chartGramMatrix_continuousOn_carrier α i j).mono
    (prod_mono (hKD.trans D.regular_subset) Subset.rfl)
  have hc := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hgram
    (fun t x => traceTimeDerivMetric (I := I) g t x *
      (scalarCompactTrialFunction φ (U t) x)^2) (ht.mul (hr.pow 2)) hKx (by
        intro t _ x hx
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hsub (U t) hh)),
          zero_pow (by omega : (2 : ℕ) ≠ 0), mul_zero])
  apply (hc.const_mul (-1 / 2 : ℝ)).congr
  intro t ht
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by dsimp only; rw [htrace t ht x]; ring

variable (g₀ : SmoothRiemannianMetric I M)
  {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
  (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
  (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
  (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
  (φ : Fin (Module.finrank ℝ W) → M → ℝ)
  (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
  (hφc : ∀ i, HasCompactSupport (φ i))
  (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
  (f : Icc lo hi → W →L[ℝ] ℝ) (hf : Continuous f)
  (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)

include hf hpde in
/-- All physical time terms are continuous; curvature-weighted mass uses compact support
and the actual Ricci equation, rather than a supplied time-integrability hypothesis. -/
theorem scalarFinitePhysicalTerms_continuous (s : Icc lo hi) (u₀ : W) :
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    let raw := scalarCompactTrialFunction φ
    let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u₀
    ContinuousOn (fun r => ∫ x, (raw (U r) x)^2
      ∂riemannianVolumeMeasure I M (g r)) (Icc lo hi) ∧
    ContinuousOn (fun r => ∫ x, (g r).inner x (gradFun (g r) (raw (U r)) x)
      (gradFun (g r) (raw (U r)) x) ∂riemannianVolumeMeasure I M (g r)) (Icc lo hi) ∧
    ContinuousOn (fun r => ∫ x, metricScalarAt (g r) x * (raw (U r) x)^2
      ∂riemannianVolumeMeasure I M (g r)) (Icc lo hi) ∧
    ContinuousOn (fun r => f (projIcc lo hi hlt.le r) (U r)) (Icc lo hi) := by
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u₀
  have hU := (scalarFiniteForcedEvolution_solution g₀ hg hlt hKD hb J hJ f hf s u₀).1
  have hJU := J.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hU)
  have hn := scalarMetricFamilyForms_continuous g₀ hg hKD hb
  have hm := hn.1.comp (continuous_id.prodMk (hJU.prodMk hJU))
  have he := hn.2.comp (continuous_id.prodMk (hJU.prodMk hJU))
  refine ⟨?_, ?_, curvature_mass_continuous hg hKD φ hφ hφc hU
    (fun t ht => PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
      g (hpde t ht)), ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    apply hm.congr
    intro t
    exact (scalarFiniteEnergyBalance g₀ hg hlt hKD hb φ hφ hφc hJ f hf s u₀ t.val
      t.property).1.symm
  · apply continuousOn_iff_continuous_domRestrict.mpr
    apply he.congr
    intro t
    exact (scalarFiniteEnergyBalance g₀ hg hlt hKD hb φ hφ hφc hJ f hf s u₀ t.val
      t.property).2.1.symm
  · exact (hf.comp continuous_projIcc).continuousOn.clm_apply hU

/-- The actual forced finite scalar Ricci-flow evolution satisfies the oriented physical
energy identity, sharp mass-inverse forcing estimate, and ordered decay consequences. -/
theorem scalarFiniteEnergyEstimate
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
    (f : Icc lo hi → W →L[ℝ] ℝ) (hf : Continuous f)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let raw := scalarCompactTrialFunction φ
  let m := scalarMetricFamilyMass g₀ g hb
  let B := scalarFiniteForcing g₀ hb J hJ f
  let Q := fun r : ℝ =>
    let τ := projIcc lo hi hlt.le r
    m τ (J (B τ)) (J (B τ))
  ContinuousOn Q (Icc lo hi) ∧ (∀ r ∈ Icc lo hi, 0 ≤ Q r) ∧
  ∀ (s : Icc lo hi) (u₀ : W),
    let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u₀
    let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
    let Ens := fun r => ∫ x, (g r).inner x
      (gradFun (g r) (raw (U r)) x) (gradFun (g r) (raw (U r)) x)
      ∂riemannianVolumeMeasure I M (g r)
    let Rss := fun r => ∫ x, metricScalarAt (g r) x * (raw (U r) x)^2
      ∂riemannianVolumeMeasure I M (g r)
    let Ld := fun r => f (projIcc lo hi hlt.le r) (U r)
    ContinuousOn Mss (Icc lo hi) ∧ ContinuousOn Ens (Icc lo hi) ∧
    ContinuousOn Rss (Icc lo hi) ∧ ContinuousOn Ld (Icc lo hi) ∧
    (∀ (a b : Icc lo hi),
      IntervalIntegrable Ens volume a.val b.val ∧
      IntervalIntegrable Rss volume a.val b.val ∧
      IntervalIntegrable Ld volume a.val b.val ∧
      Mss b.val + 2 * (∫ r in a.val..b.val, Ens r) =
        Mss a.val + 2 * (∫ r in a.val..b.val, Ld r) -
          ∫ r in a.val..b.val, Rss r) ∧
    (∀ (κ : ℝ), 0 ≤ κ →
      (∀ r ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g r) x) →
      ∀ (a b : Icc lo hi), a.val ≤ b.val →
        let rate := κ + 1
        IntervalIntegrable (fun r => Real.exp (-rate * r) * Ens r) volume a.val b.val ∧
        IntervalIntegrable (fun r => Real.exp (-rate * r) * Q r) volume a.val b.val ∧
        Real.exp (-rate * b.val) * Mss b.val +
            2 * (∫ r in a.val..b.val, Real.exp (-rate * r) * Ens r) ≤
          Real.exp (-rate * a.val) * Mss a.val +
            ∫ r in a.val..b.val, Real.exp (-rate * r) * Q r ∧
        Mss b.val ≤ Real.exp (rate * (b.val - a.val)) * Mss a.val +
          ∫ r in a.val..b.val, Real.exp (rate * (b.val - r)) * Q r) ∧
    (f = (fun _ => 0) →
      (∀ r ∈ Icc lo hi, ∀ x : M, 0 ≤ metricScalarAt (g r) x) →
      ∀ (a b : Icc lo hi), a.val ≤ b.val →
        Mss b.val + 2 * (∫ r in a.val..b.val, Ens r) ≤ Mss a.val) := by
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let Q := scalarFiniteForcingEnergy g₀ hlt hb J hJ f
  have hQ : Continuous Q := scalarFiniteForcingEnergy_continuous g₀ hlt hb J hJ f hg hKD hf
  refine ⟨hQ.continuousOn, fun r _ => scalarFiniteForcingEnergy_nonneg g₀ hlt hb J hJ f r, ?_⟩
  intro s u₀
  let raw := scalarCompactTrialFunction φ
  let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u₀
  let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
  let Ens := fun r => ∫ x, (g r).inner x (gradFun (g r) (raw (U r)) x)
    (gradFun (g r) (raw (U r)) x) ∂riemannianVolumeMeasure I M (g r)
  let Rss := fun r => ∫ x, metricScalarAt (g r) x * (raw (U r) x)^2
    ∂riemannianVolumeMeasure I M (g r)
  let Ld := fun r => f (projIcc lo hi hlt.le r) (U r)
  have hc := scalarFinitePhysicalTerms_continuous g₀ hg hlt hKD hb φ hφ hφc hJ f hf hpde s u₀
  have hd (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivWithinAt Mss (2 * Ld t - 2 * Ens t - Rss t) (Icc lo hi) t := by
    have hh := (scalarFiniteEnergyBalance_ricciFlow g₀ hg hlt hKD hb φ hφ hφc hJ f hf
      s u₀ hpde t ht).2
    simpa only [Ld, projIcc_of_mem _ ht] using hh
  have hbal := integrated_balance hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hd
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hbal, ?_, ?_⟩
  · intro κ hκ hR a b hab
    apply weighted_balance (κ + 1) hc.1 hc.2.1 hQ.continuousOn
      (((hc.2.2.2.const_mul 2).sub (hc.2.1.const_mul 2)).sub hc.2.2.1) hd
    · intro t ht
      exact (scalarFiniteEnergyBalance g₀ hg hlt hKD hb φ hφ hφc hJ f hf s u₀ t ht).2.2.2.1
    · intro t ht
      have hh := scalarFiniteEnergyBalance_derivWithin_le g₀ hg hlt hKD hb φ hφ hφc hJ f hf
        s u₀ hpde κ hκ hR t ht
      change derivWithin Mss (Icc lo hi) t ≤ 2 * f ⟨t, ht⟩ (U t) - 2 * Ens t + κ * Mss t at hh
      rw [(hd t ht).derivWithin (uniqueDiffOn_Icc hlt t ht)] at hh
      have hy := scalarFiniteForcingEnergy_young g₀ hlt hb J hJ f ⟨t, ht⟩ (U t)
      have hm := (scalarFiniteEnergyBalance g₀ hg hlt hKD hb φ hφ hφc hJ f hf s u₀ t ht).1
      rw [← hm] at hy
      change 2 * f ⟨t, ht⟩ (U t) ≤ Q t + Mss t at hy
      change 2 * Ld t - 2 * Ens t - Rss t ≤ Q t - 2 * Ens t + (κ + 1) * Mss t
      nlinarith
    · exact hab
  · intro hfzero hR a b hab
    have hh := (hbal a b).2.2.2
    have hl : (∫ r in a.val..b.val, Ld r) = 0 := by simp [Ld, hfzero]
    have hr : 0 ≤ ∫ r in a.val..b.val, Rss r :=
      intervalIntegral.integral_nonneg hab (fun r hr =>
        integral_nonneg (fun x => mul_nonneg
          (hR r ⟨a.property.1.trans hr.1, hr.2.trans b.property.2⟩ x) (sq_nonneg _)))
    rw [hl] at hh
    linarith

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
