/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2ForcedEvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Physical Ricci-flow energy for rough finite scalar forcing

The original Bochner source and native absolutely continuous finite trajectory
have an actual moving-volume energy identity and integrated estimates.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma ac_const {V : Type*} [NormedAddCommGroup V] (v : V) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => v) a b :=
  (LipschitzWith.const v).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma ac_sum {V ι : Type*} [NormedAddCommGroup V] (S : Finset ι)
    {f : ι → ℝ → V} {a b : ℝ}
    (hf : ∀ i ∈ S, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ S, f i t) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ac_const (0 : V) a b
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using! (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma ac_of_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hc : ContinuousOn f' (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : LipschitzOnWith (Real.toNNReal (max 0 R)) f (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd
    intro t ht
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.coe_toNNReal' (max 0 R), max_eq_left (le_max_left 0 R)] using
      (hR t ht).trans (le_max_right 0 R)
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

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

private lemma ac_integral_identity {lo hi : ℝ} (hlt : lo < hi) {f d : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f lo hi)
    (hd : ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt f (d r) r)
    (a b : Icc lo hi) : ∫ r in a.val..b.val, d r = f b.val - f a.val := by
  have hab : uIcc a.val b.val ⊆ uIcc lo hi := by
    rw [uIcc_of_le hlt.le]
    exact uIcc_subset_Icc a.property b.property
  calc
    _ = ∫ r in a.val..b.val, deriv f r := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hs : uIoc a.val b.val ⊆ Icc lo hi :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc a.property b.property)
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hd] with r hr
      exact hr.deriv.symm
    _ = _ := (hf.mono hab).integral_deriv_eq_sub

private lemma weighted_ac_balance {lo hi : ℝ} (hlt : lo < hi) {F e q d : ℝ → ℝ}
    (rate : ℝ) (hF : AbsolutelyContinuousOnInterval F lo hi)
    (he : ContinuousOn e (Icc lo hi)) (hq : Integrable q (volume.restrict (Icc lo hi)))
    (hdint : Integrable d (volume.restrict (Icc lo hi)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt F (d t) t)
    (hen : ∀ t ∈ Icc lo hi, 0 ≤ e t)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc lo hi), d t ≤ q t - 2 * e t + rate * F t)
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
  have hFc : ContinuousOn F (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using hF.continuousOn
  have hwac : AbsolutelyContinuousOnInterval w lo hi := by
    apply ac_of_deriv hlt.le (f' := fun r => w r * (-rate))
    · intro t _ht
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).const_mul (-rate)).exp).hasDerivWithinAt
    · exact hw.mul continuousOn_const
  have hei := slab_interval (integrable_slab_mul he.integrableOn_Icc hw) a b
  have hqi := slab_interval (integrable_slab_mul hq hw) a b
  have hdi := slab_interval (integrable_slab_mul
    (hdint.sub (hFc.integrableOn_Icc.const_mul rate)) hw) a b
  have hd' : ∀ᵐ t ∂volume.restrict (Icc lo hi),
      HasDerivAt (fun r => w r * F r) (w t * (d t - rate * F t)) t := by
    filter_upwards [hd] with t ht
    have hh := (((hasDerivAt_id t).const_mul (-rate)).exp).mul ht
    convert hh using 1
    · rfl
    · dsimp only [w, id_eq]
      ring
  have hftc := ac_integral_identity hlt (hwac.fun_mul hF) hd' a b
  have hmono := intervalIntegral.integral_mono_ae_restrict hab hdi (hqi.sub (hei.const_mul 2)) (by
    filter_upwards [ae_mono (Measure.restrict_mono
      (Icc_subset_Icc a.property.1 b.property.2) le_rfl) hbound] with t ht
    have hh := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-rate * t)).le
    dsimp only [w, Pi.mul_apply, Pi.sub_apply]
    nlinarith)
  simp only [Pi.sub_apply] at hmono hftc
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

omit [I.Boundaryless] in
private lemma trace_pair_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {K : Set ℝ} (hKD : K ⊆ D.regular) (f h : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hfc : HasCompactSupport f) :
    ContinuousOn (fun t => ∫ x, traceTimeDerivMetric (I := I) g t x * f x * h x
      ∂riemannianVolumeMeasure I M (g t)) K := by
  have ht := (trace_joint hg).mono (prod_mono hKD Subset.rfl)
  have hgram := fun α i j => (hg.chartGramMatrix_continuousOn_carrier α i j).mono
    (prod_mono (hKD.trans D.regular_subset) Subset.rfl)
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hgram
    (fun t x => traceTimeDerivMetric (I := I) g t x * f x * h x)
    ((ht.mul (hf.continuous.comp continuous_snd).continuousOn).mul
      (hh.continuous.comp continuous_snd).continuousOn) hfc
  intro t _ht x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]

omit [I.Boundaryless] in
private lemma mass_expansion (q : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) (u : W) :
    (∫ x, (scalarCompactTrialFunction φ u x)^2 ∂riemannianVolumeMeasure I M q) =
      ∑ i, ∑ j, (⟪stdOrthonormalBasis ℝ W i, u⟫_ℝ * ⟪stdOrthonormalBasis ℝ W j, u⟫_ℝ) *
        ∫ x, φ i x * φ j x ∂riemannianVolumeMeasure I M q := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let c := fun i => ⟪stdOrthonormalBasis ℝ W i, u⟫_ℝ
  have hi (i j) : Integrable (fun x => φ i x * φ j x) (riemannianVolumeMeasure I M q) :=
    ((hφ i).continuous.mul (hφ j).continuous).integrable_of_hasCompactSupport
      (hφc i).mul_right
  have he : (fun x => (scalarCompactTrialFunction φ u x)^2) =
      fun x => ∑ i, ∑ j, (c i * c j) * (φ i x * φ j x) := by
    funext x
    simp only [scalarCompactTrialFunction, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [c]
    ring
  rw [he, integral_finsetSum]
  · have hj (i) := integral_finsetSum Finset.univ (fun j _ => (hi i j).const_mul (c i * c j))
    simp_rw [hj, integral_const_mul]
    rfl
  · intro i _
    exact integrable_finsetSum Finset.univ (fun j _ => (hi i j).const_mul (c i * c j))

omit [I.Boundaryless] in
private lemma physical_mass_ac {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {lo hi : ℝ} (hlt : lo < hi) (hKD : Icc lo hi ⊆ D.regular)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) {U : ℝ → W}
    (hU : AbsolutelyContinuousOnInterval U lo hi) :
    AbsolutelyContinuousOnInterval
      (fun r => ∫ x, (scalarCompactTrialFunction φ (U r) x)^2
        ∂riemannianVolumeMeasure I M (g r)) lo hi := by
  have hm (i j) : AbsolutelyContinuousOnInterval
      (fun r => ∫ x, φ i x * φ j x ∂riemannianVolumeMeasure I M (g r)) lo hi := by
    apply ac_of_deriv hlt.le (f' := fun r => (1 / 2) *
      ∫ x, traceTimeDerivMetric (I := I) g r x * φ i x * φ j x
        ∂riemannianVolumeMeasure I M (g r))
    · intro t ht
      exact (scalarCompactMass_hasDerivAt hg (φ i) (φ j) (hφ i) (hφ j) (hφc i)
        (hKD ht)).2.hasDerivWithinAt
    · exact (trace_pair_continuous hg hKD (φ i) (φ j) (hφ i) (hφ j) (hφc i)).const_mul _
  have hc (i) : AbsolutelyContinuousOnInterval (fun r => ⟪stdOrthonormalBasis ℝ W i, U r⟫_ℝ)
      lo hi := by
    have hL := (innerSL ℝ (stdOrthonormalBasis ℝ W i)).lipschitzWith
    exact hL.comp_absolutelyContinuousOnInterval hU
  have hs := ac_sum Finset.univ (fun i _ => ac_sum Finset.univ
    (fun j _ => ((hc i).fun_mul (hc j)).fun_mul (hm i j)))
  apply hs.congr
  intro t _ht
  exact (mass_expansion (g t) φ hφ hφc (U t)).symm

variable (g₀ : SmoothRiemannianMetric I M)
  {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
  (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
  (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
  (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
  (φ : Fin (Module.finrank ℝ W) → M → ℝ)
  (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i))
  (hφc : ∀ i, HasCompactSupport (φ i))
  (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))

include hg hKD in
private lemma source_energy_integrable
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi))) :
    let pTime := projIcc lo hi hlt.le
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    let B := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
    let Hsrc := fun r => ∫ x, (F r x)^2
      ∂riemannianVolumeMeasure I M (g (pTime r).val)
    let Q := fun r => scalarMetricFamilyMass g₀ g hb (pTime r)
      (J (B (pTime r) (F r))) (J (B (pTime r) (F r)))
    Integrable Q (volume.restrict (Icc lo hi)) ∧
      (∀ r, 0 ≤ Q r ∧ Q r ≤ Hsrc r) ∧
      Integrable Hsrc (volume.restrict (Icc lo hi)) ∧
      (∫ r, Hsrc r ∂volume.restrict (Icc lo hi)) ≤
        Real.sqrt (C ^ Module.finrank ℝ E) * ‖F‖^2 := by
  intro pTime J B Hsrc Q
  obtain ⟨_, _, hFs, _⟩ := scalarFiniteL2ForcedEvolution_spec
    g₀ hg hlt hKD hb φ hφ hφc hJ
  have hH := (hFs F).2.2.1
  have hHb := (hFs F).2.2.2.1
  have hQ (r : ℝ) : 0 ≤ Q r ∧ Q r ≤ Hsrc r := by
    refine ⟨(scalarMetricFamilyForms_norm g₀ g hb _ _).1, ?_⟩
    have he := (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc
      (pTime r) (B (pTime r) (F r)) (B (pTime r) (F r))).2.2.1
    dsimp only [Q, J]
    rw [he]
    simpa only [pow_two, Hsrc, B] using
      (scalarFiniteL2SourceProjection g₀ g hb φ hφ hφc hJ (pTime r) (F r)).2.2.2.1
  have hBc := scalarFiniteL2SourceCoefficient_continuous g₀ g hb hg hKD φ hφ hφc hJ
  have hmB := hBc.comp_aestronglyMeasurable
      ((continuous_projIcc (h := hlt.le)).aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable F))
  have hmJ := J.continuous.comp_aestronglyMeasurable hmB
  have hmQ := (scalarMetricFamilyForms_continuous g₀ hg hKD hb).1.comp_aestronglyMeasurable
      ((continuous_projIcc (h := hlt.le)).aestronglyMeasurable.prodMk (hmJ.prodMk hmJ))
  refine ⟨hH.mono' hmQ ?_, hQ, hH, hHb⟩
  exact ae_of_all _ fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hQ r).1]
    exact (hQ r).2

private lemma physical_mass_young (t : Icc lo hi) (u v : W) :
    |scalarMetricFamilyMass g₀ g hb t
      (scalarCompactTrialMap g₀ φ hφ hφc u) (scalarCompactTrialMap g₀ φ hφ hφc v)| ≤
      (scalarMetricFamilyMass g₀ g hb t
          (scalarCompactTrialMap g₀ φ hφ hφc u) (scalarCompactTrialMap g₀ φ hφ hφc u) +
        scalarMetricFamilyMass g₀ g hb t
          (scalarCompactTrialMap g₀ φ hφ hφc v) (scalarCompactTrialMap g₀ φ hφ hφc v)) / 2 := by
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  have hp := (scalarMetricFamilyForms_norm g₀ g hb t (J (u + v))).1
  have hm := (scalarMetricFamilyForms_norm g₀ g hb t (J (u - v))).1
  have hs := (scalarMetricFamilyForms_symm g₀ g hb t (J v) (J u)).1
  simp only [map_add, map_sub, add_apply, sub_apply] at hp hm
  rw [hs] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma coefficient_pair (t : Icc lo hi)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) (w : W) :
    scalarMetricFamilyMass g₀ g hb t
      (scalarCompactTrialMap g₀ φ hφ hφc
        (scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ t f))
      (scalarCompactTrialMap g₀ φ hφ hφc w) =
        ∫ x, f x * scalarCompactTrialFunction φ w x
          ∂riemannianVolumeMeasure I M (g t.val) := by
  rw [scalarFiniteL2SourceCoefficient_forcing, scalarFiniteForcing_pair]
  exact (scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc t f w).2

include hg hlt hKD hb hφ hφc hJ in
private lemma physical_terms
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    {U : ℝ → W} (hU : AbsolutelyContinuousOnInterval U lo hi)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
    let raw := scalarCompactTrialFunction φ
    let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
    let Ens := fun r => ∫ x, (g r).inner x
      (gradFun (g r) (raw (U r)) x) (gradFun (g r) (raw (U r)) x)
      ∂riemannianVolumeMeasure I M (g r)
    let Rss := fun r => ∫ x, metricScalarAt (g r) x * (raw (U r) x)^2
      ∂riemannianVolumeMeasure I M (g r)
    let Ld := fun r => ∫ x, F r x * raw (U r) x ∂riemannianVolumeMeasure I M (g r)
    AbsolutelyContinuousOnInterval Mss lo hi ∧ ContinuousOn Ens (Icc lo hi) ∧
      ContinuousOn Rss (Icc lo hi) ∧ Integrable Ld (volume.restrict (Icc lo hi)) ∧
      (∀ r ∈ Icc lo hi, 0 ≤ Mss r ∧ 0 ≤ Ens r ∧
        Integrable (fun x => F r x * raw (U r) x) (riemannianVolumeMeasure I M (g r)) ∧
        Integrable (fun x => metricScalarAt (g r) x * (raw (U r) x)^2)
          (riemannianVolumeMeasure I M (g r))) := by
  intro raw Mss Ens Rss Ld
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let B := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
  let pTime := projIcc lo hi hlt.le
  let Q := fun r => scalarMetricFamilyMass g₀ g hb (pTime r)
    (J (B (pTime r) (F r))) (J (B (pTime r) (F r)))
  have hQ := (source_energy_integrable g₀ hg hlt hKD hb φ hφ hφc hJ F).1
  have hUc : ContinuousOn U (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using hU.continuousOn
  have hM := physical_mass_ac hg hlt hKD φ hφ hφc hU
  have hMc : ContinuousOn Mss (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using hM.continuousOn
  have hJU := J.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hUc)
  have hE := (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2.comp
    (continuous_id.prodMk (hJU.prodMk hJU))
  have hEc : ContinuousOn Ens (Icc lo hi) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply hE.congr
    intro t
    exact (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc t (U t.val) (U t.val)).2.2.2
  have ht (t : ℝ) (ht : t ∈ Icc lo hi) (x : M) :
      traceTimeDerivMetric (I := I) g t x = -2 * metricScalarAt (g t) x :=
    PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde t ht) x
  have hRc := curvature_mass_continuous hg hKD φ hφ hφc hUc ht
  have hlc := scalarFiniteL2SourceLoad_continuous g₀ g hb hg hKD φ hφ hφc
  have hl0 := hlc.comp_aestronglyMeasurable
      ((continuous_projIcc (h := hlt.le)).aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable F))
  have hap : Continuous (fun p : (W →L[ℝ] ℝ) × W => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hl1 := hap.comp_aestronglyMeasurable
    (hl0.prodMk (hUc.aestronglyMeasurable measurableSet_Icc))
  have hlm : AEStronglyMeasurable Ld (volume.restrict (Icc lo hi)) := by
    apply hl1.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa only [projIcc_of_mem _ hr] using
      (scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc ⟨r, hr⟩ (F r) (U r)).2
  have hli : Integrable Ld (volume.restrict (Icc lo hi)) := by
    apply ((hQ.add hMc.integrableOn_Icc).div_const 2).mono' hlm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hy := physical_mass_young g₀ hb φ hφ hφc ⟨r, hr⟩
      (B ⟨r, hr⟩ (F r)) (U r)
    rw [coefficient_pair] at hy
    have he := (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc
      ⟨r, hr⟩ (U r) (U r)).2.2.1
    have hmeq : scalarMetricFamilyMass g₀ g hb ⟨r, hr⟩ (J (U r)) (J (U r)) =
        Mss r := by simpa only [Mss, raw, pow_two] using he
    have hqeq : scalarMetricFamilyMass g₀ g hb ⟨r, hr⟩
        (J (B ⟨r, hr⟩ (F r))) (J (B ⟨r, hr⟩ (F r))) = Q r := by
      dsimp only [Q, pTime]
      rw [projIcc_of_mem _ hr]
    rw [hmeq, hqeq] at hy
    exact hy
  refine ⟨hM, hEc, hRc, hli, ?_⟩
  intro r hr
  have hmn := (scalarMetricFamilyForms_norm g₀ g hb ⟨r, hr⟩ (J (U r)))
  have he := scalarCompactTrialMap_physical g₀ g hb φ hφ hφc ⟨r, hr⟩ (U r) (U r)
  have hf : ContMDiff I 𝓘(ℝ) ∞ (raw (U r)) :=
    ContMDiff.sum fun i _ => contMDiff_const.mul (hφ i)
  obtain ⟨Kx, hKx, hsub⟩ := scalarCompactTrialFunction_support φ hφc
  have hc : HasCompactSupport (raw (U r)) :=
    hKx.of_isClosed_subset isClosed_closure (hsub (U r))
  have htr := (scalarCompactMass_hasDerivAt hg (raw (U r)) (raw (U r)) hf hf hc (hKD hr)).1
  have hri := htr.const_mul (-1 / 2 : ℝ)
  have hri' : Integrable (fun x => metricScalarAt (g r) x * (raw (U r) x)^2)
      (riemannianVolumeMeasure I M (g r)) := by
    convert hri using 1
    funext x
    rw [ht r hr x]
    ring
  refine ⟨?_, ?_, (scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc
    ⟨r, hr⟩ (F r) (U r)).1, hri'⟩
  · simpa only [he.2.2.1, pow_two, Mss, raw, J] using hmn.1
  · simpa only [he.2.2.2, Ens, raw, J] using hmn.2.1

/-- The actual absolutely continuous finite trajectory has the Ricci-flow physical mass
identity almost everywhere, for the original Bochner L² source. -/
theorem scalarFiniteL2EnergyBalance_ae_hasDerivAt
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s : Icc lo hi) (u₀ : W)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
    let raw := scalarCompactTrialFunction φ
    let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀
    let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
    let Ens := fun r => ∫ x, (g r).inner x
      (gradFun (g r) (raw (U r)) x) (gradFun (g r) (raw (U r)) x)
      ∂riemannianVolumeMeasure I M (g r)
    let Rss := fun r => ∫ x, metricScalarAt (g r) x * (raw (U r) x)^2
      ∂riemannianVolumeMeasure I M (g r)
    let Ld := fun r => ∫ x, F r x * raw (U r) x ∂riemannianVolumeMeasure I M (g r)
    ∀ᵐ r ∂volume.restrict (Icc lo hi),
      HasDerivAt Mss (2 * Ld r - 2 * Ens r - Rss r) r := by
  intro raw U Mss Ens Rss Ld
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let A := scalarFiniteEvolution g₀ g hb J hJ
  let pTime := projIcc lo hi hlt.le
  let B := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
  filter_upwards [scalarFiniteL2ForcedEvolution_ae_hasDerivAt
    g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀, ae_restrict_mem measurableSet_Icc] with r hd hr
  let v := -(A (pTime r)) (U r) + B (pTime r) (F r)
  have hmass := (scalarCompactTrialMass_hasDerivWithinAt hg φ hφ hφc
    (S := univ) (hKD hr) (U := U) (u' := v) hd.hasDerivWithinAt).hasDerivAt (univ_mem)
  have hphys := (scalarFiniteL2ForcedEvolution_physical
    g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀ r hr (U r)).2
  have hm := (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc ⟨r, hr⟩ v (U r)).2.2.1
  have he := (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc ⟨r, hr⟩
    (U r) (U r)).2.2.2
  change scalarMetricFamilyMass g₀ g hb (pTime r) (J v) (J (U r)) +
    scalarMetricFamilyEnergy g₀ g hb (pTime r) (J (U r)) (J (U r)) = Ld r at hphys
  simp only [pTime, projIcc_of_mem _ hr] at hphys
  rw [hm, he] at hphys
  have ht := PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde r hr)
  have heq : (fun x => traceTimeDerivMetric (I := I) g r x * (raw (U r) x)^2) =
      fun x => (-2 : ℝ) * (metricScalarAt (g r) x * (raw (U r) x)^2) := by
    funext x
    rw [ht]
    ring
  change HasDerivAt Mss (2 * (∫ x, raw v x * raw (U r) x
    ∂riemannianVolumeMeasure I M (g r)) + (1 / 2) *
      ∫ x, traceTimeDerivMetric (I := I) g r x * (raw (U r) x)^2
        ∂riemannianVolumeMeasure I M (g r)) r at hmass
  rw [heq, integral_const_mul] at hmass
  convert hmass using 1
  dsimp only [Ens, Rss] at *
  linarith

/-- Rough finite physical Ricci-flow energy: actual a.e. balance, oriented integrals,
source projection energy and exponential estimates on the whole slab. -/
theorem scalarFiniteL2EnergyBalance
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let Tsrc := Lp (Lp ℝ 2 μ₀) 2 ν
  let pTime := projIcc lo hi hlt.le
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let raw := scalarCompactTrialFunction φ
  let m := scalarMetricFamilyMass g₀ g hb
  let B := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
  ∀ (F : Tsrc),
    let Hsrc := fun r => ∫ x, (F r x)^2
      ∂riemannianVolumeMeasure I M (g (pTime r).val)
    let Q := fun r => m (pTime r) (J (B (pTime r) (F r))) (J (B (pTime r) (F r)))
    Integrable Q ν ∧ (∀ r, 0 ≤ Q r ∧ Q r ≤ Hsrc r) ∧
    Integrable Hsrc ν ∧
    (∫ r, Hsrc r ∂ν) ≤ Real.sqrt (C ^ Module.finrank ℝ E) * ‖F‖^2 ∧
    ∀ (s : Icc lo hi) (u₀ : W),
      let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀
      let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
      let Ens := fun r => ∫ x, (g r).inner x
        (gradFun (g r) (raw (U r)) x) (gradFun (g r) (raw (U r)) x)
        ∂riemannianVolumeMeasure I M (g r)
      let Rss := fun r => ∫ x, metricScalarAt (g r) x * (raw (U r) x)^2
        ∂riemannianVolumeMeasure I M (g r)
      let Ld := fun r => ∫ x, F r x * raw (U r) x ∂riemannianVolumeMeasure I M (g r)
      AbsolutelyContinuousOnInterval Mss lo hi ∧
      ContinuousOn Ens (Icc lo hi) ∧ ContinuousOn Rss (Icc lo hi) ∧
      Integrable Ld ν ∧
      (∀ r ∈ Icc lo hi, 0 ≤ Mss r ∧ 0 ≤ Ens r ∧
        Integrable (fun x => F r x * raw (U r) x) (riemannianVolumeMeasure I M (g r)) ∧
        Integrable (fun x => metricScalarAt (g r) x * (raw (U r) x)^2)
          (riemannianVolumeMeasure I M (g r))) ∧
      (∀ᵐ r ∂ν, HasDerivAt Mss (2 * Ld r - 2 * Ens r - Rss r) r) ∧
      (∀ a b : Icc lo hi,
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
            ∫ r in a.val..b.val, Real.exp (rate * (b.val - r)) * Q r ∧
          Mss b.val ≤ Real.exp (rate * (b.val - a.val)) *
            (Mss a.val + Real.sqrt (C ^ Module.finrank ℝ E) * ‖F‖^2)) := by
  intro μ₀ ν Tsrc pTime J raw m B F Hsrc Q
  have hs := source_energy_integrable g₀ hg hlt hKD hb φ hφ hφc hJ F
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_⟩
  intro s u₀ U Mss Ens Rss Ld
  have hU := scalarFiniteL2ForcedEvolution_absolutelyContinuous
    g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀
  have ht := physical_terms g₀ hg hlt hKD hb φ hφ hφc hJ F hU hpde
  have hd := scalarFiniteL2EnergyBalance_ae_hasDerivAt
    g₀ hg hlt hKD hb φ hφ hφc hJ F s u₀ hpde
  have hEi : Integrable Ens ν := ht.2.1.integrableOn_Icc
  have hRi : Integrable Rss ν := ht.2.2.1.integrableOn_Icc
  have hLi : Integrable Ld ν := ht.2.2.2.1
  have hdi : Integrable (fun r => 2 * Ld r - 2 * Ens r - Rss r) ν :=
    ((hLi.const_mul 2).sub (hEi.const_mul 2)).sub hRi
  refine ⟨ht.1, ht.2.1, ht.2.2.1, hLi, ht.2.2.2.2, hd, ?_, ?_⟩
  · intro a b
    have hei := slab_interval hEi a b
    have hri := slab_interval hRi a b
    have hli := slab_interval hLi a b
    have hh := ac_integral_identity hlt ht.1 hd a b
    rw [intervalIntegral.integral_sub ((hli.const_mul 2).sub (hei.const_mul 2)) hri,
      intervalIntegral.integral_sub (hli.const_mul 2) (hei.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
    refine ⟨hei, hri, hli, ?_⟩
    linarith
  · intro κ hκ hR a b hab rate
    have hdle : ∀ᵐ r ∂ν, 2 * Ld r - 2 * Ens r - Rss r ≤
        Q r - 2 * Ens r + rate * Mss r := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hy := physical_mass_young g₀ hb φ hφ hφc ⟨r, hr⟩
        (B ⟨r, hr⟩ (F r)) (U r)
      rw [coefficient_pair] at hy
      have hm := (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc
        ⟨r, hr⟩ (U r) (U r)).2.2.1
      have hy' : 2 * Ld r ≤ Q r + Mss r := by
        have hys : |Ld r| ≤ (Q r + Mss r) / 2 := by
          simpa only [Q, pTime, projIcc_of_mem _ hr, hm, Mss,
            pow_two, J, B, Ld, raw] using hy
        linarith [le_abs_self (Ld r)]
      have hmi : Integrable (fun x => (raw (U r) x)^2)
          (riemannianVolumeMeasure I M (g r)) := by
        simpa only [pow_two] using
          (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc ⟨r, hr⟩ (U r) (U r)).1
      have hlower := integral_mono (hmi.const_mul (-κ)) (ht.2.2.2.2 r hr).2.2.2
        (fun x => mul_le_mul_of_nonneg_right (hR r hr x) (sq_nonneg _))
      rw [integral_const_mul] at hlower
      change -κ * Mss r ≤ Rss r at hlower
      dsimp only [rate]
      nlinarith
    have hw := weighted_ac_balance hlt rate ht.1 ht.2.1 hs.1 hdi hd
      (fun r hr => (ht.2.2.2.2 r hr).2.1) hdle a b hab
    refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ?_⟩
    have hraten : 0 ≤ rate := by dsimp only [rate]; linarith
    have hqint := slab_interval hs.1 a b
    have hker : IntervalIntegrable (fun r => Real.exp (rate * (b.val - r)) * Q r)
        volume a.val b.val := by
      apply slab_interval (integrable_slab_mul hs.1 ?_) a b
      exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn
    have hkernel := intervalIntegral.integral_mono_on hab hker
      (hqint.const_mul (Real.exp (rate * (b.val - a.val)))) (fun r hr => by
        apply mul_le_mul_of_nonneg_right ?_ (hs.2.1 r).1
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_left hr.1 _) hraten))
    rw [intervalIntegral.integral_const_mul] at hkernel
    have hqfull : (∫ r in a.val..b.val, Q r) ≤ ∫ r, Q r ∂ν := by
      rw [intervalIntegral.integral_of_le hab]
      apply integral_mono_measure (Measure.restrict_mono ?_ le_rfl)
        (ae_of_all _ (fun r => (hs.2.1 r).1)) hs.1
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc a.property.1 b.property.2)
    have hqsource : (∫ r, Q r ∂ν) ≤ Real.sqrt (C ^ Module.finrank ℝ E) * ‖F‖^2 :=
      (integral_mono hs.1 hs.2.2.1 (fun r => (hs.2.1 r).2)).trans hs.2.2.2
    have hqbound := mul_le_mul_of_nonneg_left (hqfull.trans hqsource)
      (Real.exp_pos (rate * (b.val - a.val))).le
    calc
      Mss b.val ≤ Real.exp (rate * (b.val - a.val)) * Mss a.val +
          ∫ r in a.val..b.val, Real.exp (rate * (b.val - r)) * Q r := hw.2.2.2
      _ ≤ Real.exp (rate * (b.val - a.val)) * Mss a.val +
          Real.exp (rate * (b.val - a.val)) *
            (Real.sqrt (C ^ Module.finrank ℝ E) * ‖F‖^2) :=
        add_le_add le_rfl (hkernel.trans hqbound)
      _ = _ := by ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
