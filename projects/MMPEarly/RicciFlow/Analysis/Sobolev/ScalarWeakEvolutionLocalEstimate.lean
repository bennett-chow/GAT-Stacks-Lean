/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalEnergy
import DifferentialGeometry.Geometry.Operator.MetricComparison

/-!
# Localized energy estimates for the native scalar weak evolution

The full cutoff-gradient dissipation is retained. The cutoff error and the
source are physical integrals for the original weak trajectory and metric.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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

private lemma slab_interval {Y : Type*} [NormedAddCommGroup Y]
    {lo hi : ℝ} {f : ℝ → Y} (hf : Integrable f (volume.restrict (Icc lo hi)))
    (a b : Icc lo hi) : IntervalIntegrable f volume a.val b.val :=
  (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hf (uIcc_subset_Icc a.property b.property))

private lemma ac_of_deriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f f' : ℝ → Y} {a b : ℝ} (hab : a ≤ b)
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

private lemma weighted_estimate {lo hi : ℝ} (hlt : lo < hi) {Z d e q : ℝ → ℝ}
    (rate : ℝ) (hZ : AbsolutelyContinuousOnInterval Z lo hi)
    (hdint : Integrable d (volume.restrict (Icc lo hi)))
    (he : Integrable e (volume.restrict (Icc lo hi)))
    (hq : Integrable q (volume.restrict (Icc lo hi)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt Z (d t) t)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc lo hi), d t + 2 * e t ≤ rate * Z t + q t)
    (a b : Icc lo hi) (hab : a.val ≤ b.val) :
    Real.exp (-rate * (b.val - a.val)) * Z b.val +
      2 * ∫ r in a.val..b.val, Real.exp (-rate * (r - a.val)) * e r ≤
    Z a.val + ∫ r in a.val..b.val, Real.exp (-rate * (r - a.val)) * q r := by
  let w := fun r : ℝ => Real.exp (-rate * (r - a.val))
  have hw : ContinuousOn w (Icc lo hi) := by dsimp [w]; fun_prop
  have hzc : ContinuousOn Z (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using hZ.continuousOn
  have hwd (t : ℝ) : HasDerivAt w (w t * (-rate)) t := by
    simpa only [w, id_eq, mul_one, sub_zero] using
      ((((hasDerivAt_id t).sub_const a.val).const_mul (-rate)).exp)
  have hwac : AbsolutelyContinuousOnInterval w lo hi :=
    ac_of_deriv hlt.le (fun t _ => (hwd t).hasDerivWithinAt) (hw.mul continuousOn_const)
  have hei := slab_interval (integrable_slab_mul he hw) a b
  have hqi := slab_interval (integrable_slab_mul hq hw) a b
  have hdi := slab_interval
    (integrable_slab_mul (hdint.sub (hzc.integrableOn_Icc.const_mul rate)) hw) a b
  have hd' : ∀ᵐ t ∂volume.restrict (Icc lo hi),
      HasDerivAt (fun r => w r * Z r) (w t * (d t - rate * Z t)) t := by
    filter_upwards [hd] with t ht
    convert (hwd t).mul ht using 1
    ring
  have hftc := ac_integral_identity hlt (hwac.fun_mul hZ) hd' a b
  have hmono := intervalIntegral.integral_mono_ae_restrict hab hdi
    (hqi.sub (hei.const_mul 2)) (by
      filter_upwards [ae_mono (Measure.restrict_mono
        (Icc_subset_Icc a.property.1 b.property.2) le_rfl) hbound] with t ht
      have hh := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-rate * (t - a.val))).le
      dsimp only [w, Pi.mul_apply, Pi.sub_apply]
      nlinarith)
  simp only [Pi.sub_apply] at hmono hftc
  rw [hftc, intervalIntegral.integral_sub hqi (hei.const_mul 2),
    intervalIntegral.integral_const_mul] at hmono
  have hwa : w a.val = 1 := by simp [w]
  rw [hwa, one_mul] at hmono
  change w b.val * Z b.val + 2 * (∫ r in a.val..b.val, w r * e r) ≤
    Z a.val + ∫ r in a.val..b.val, w r * q r
  linarith


private lemma time_bilinear_integrable {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a b : ℝ} (hab : a ≤ b) (B : Icc a b → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hc : ∀ y z, Continuous (fun t => B t y z)) {N : ℝ} (hb : ∀ t, ‖B t‖ ≤ N)
    {f : ℝ → Y} (hf : MemLp f 2 (volume.restrict (Icc a b)))
    {v : ℝ → Z} (hv : MemLp v 2 (volume.restrict (Icc a b))) :
    Integrable (fun r => B (projIcc a b hab r) (f r) (v r))
      (volume.restrict (Icc a b)) := by
  apply integrable_bilinear_of_apply_aestronglyMeasurable _ _ (ae_of_all _ fun r => hb _) hf hv
  intro y z
  exact ((hc y z).comp continuous_projIcc).aestronglyMeasurable


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- The physical manifold carries its native Borel measure structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility of the native topology and measurable structure. -/
private local instance : BorelSpace M := ⟨rfl⟩


private lemma mul_scalar_ae (g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hg : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1Mul g ρ hρ A B hA hB ha hg a) x) =ᵐ[
      riemannianVolumeMeasure I M g] fun x => ρ x * scalarH1ToL2 g a x := by
  obtain ⟨hp, he⟩ := scalarH1Mul_scalar g ρ hρ A B hA hB ha hg a
  rw [he]
  exact hp.coeFn_toLp

private lemma energy_physical (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    scalarMinimalEnergy g a b = ∫ x,
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g := by
  have hh := (scalarGlobalGradient_pairing g a b).2
  change ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = _
  linarith

private lemma mul_transport (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (A B A' B' : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hg : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (ha' : ∀ x, |ρ x| ≤ A')
    (hh : ∀ x, Real.sqrt (h.inner x (gradFun h ρ x) (gradFun h ρ x)) ≤ B')
    (a : TensorH1Compl g 0 0) :
    scalarH1MetricEquiv g h he (scalarH1Mul g ρ hρ A B hA hB ha hg a) =
      scalarH1Mul h ρ hρ A' B' hA' hB' ha' hh (scalarH1MetricEquiv g h he a) := by
  apply scalarH1ToL2_injective h
  apply Lp.ext
  have hac : riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M g := by
    rw [riemannianVolumeMeasure_eq_withDensity g h]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [(scalarH1MetricEquiv_ae g h he
      (scalarH1Mul g ρ hρ A B hA hB ha hg a)).2,
    hac.ae_eq (mul_scalar_ae g ρ hρ A B hA hB ha hg a),
    (scalarH1MetricEquiv_ae g h he a).2,
    mul_scalar_ae h ρ hρ A' B' hA' hB' ha' hh (scalarH1MetricEquiv g h he a)]
    with x h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (by rw [h₄, h₃]))

private lemma cutoff_energy_identity (g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (A B A₂ B₂ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hg : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (ha₂ : ∀ x, |ρ x ^ 2| ≤ A₂)
    (hg₂ : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => ρ y ^ 2) x)
      (gradFun g (fun y => ρ y ^ 2) x)) ≤ B₂) (a : TensorH1Compl g 0 0) :
    let Lρ := scalarH1Mul g ρ hρ A B hA hB ha hg
    let L₂ := scalarH1Mul g (fun y => ρ y ^ 2) (hρ.pow 2) A₂ B₂ hA₂ hB₂ ha₂ hg₂
    scalarMinimalEnergy g a (L₂ a) = scalarMinimalEnergy g (Lρ a) (Lρ a) -
      ∫ x, (scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ρ x) (gradFun g ρ x)
      ∂riemannianVolumeMeasure I M g := by
  dsimp only
  rw [energy_physical, energy_physical]
  rw [← integral_sub (scalarGlobalGradient_pairing g _ _).1
    (scalarH1Mul_energy_terms g ρ hρ A B hA hB ha hg a).2]
  apply integral_congr_ae
  filter_upwards [scalarH1Mul_gradient g ρ hρ A B hA hB ha hg a,
    scalarH1Mul_gradient g (fun y => ρ y ^ 2) (hρ.pow 2)
      A₂ B₂ hA₂ hB₂ ha₂ hg₂ a] with x hr hs
  have hsq : gradFun g (fun y => ρ y ^ 2) x =
      ρ x • gradFun g ρ x + ρ x • gradFun g ρ x := by
    simpa only [pow_two] using
      DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.gradFun_mul_pointwise g
      (hρ.mdifferentiable (by simp)).mdifferentiableAt
      (hρ.mdifferentiable (by simp)).mdifferentiableAt
  change (scalarGlobalGradient g (scalarH1Mul g ρ hρ A B hA hB ha hg a) x :
    TangentSpace I x) = _ at hr
  change (scalarGlobalGradient g (scalarH1Mul g (fun y => ρ y ^ 2) (hρ.pow 2)
    A₂ B₂ hA₂ hB₂ ha₂ hg₂ a) x : TangentSpace I x) = _ at hs
  rw [hr, hs, hsq]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [g.symm x (gradFun g ρ x) (scalarGlobalGradient g a x)]
  ring

omit [SigmaCompactSpace M] in
private lemma scalar_joint {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun z : ℝ × M => metricScalarAt (g z.1) z.2)
      (D.regular ×ˢ (univ : Set M)) := by
  apply DifferentialGeometry.PDE.RicciFlow.scalarCont_of_joint g D.regular
    D.regular_isOpen.uniqueDiffOn
  intro p
  apply chartGramMatrix_joint_contMDiffOn g D.regular
  intro z hz
  exact (hg.metricCLMSmoothAt (t := z.1) (x := z.2)
    (D.regular_isOpen.mem_nhds hz.1)).contMDiffWithinAt

omit [SigmaCompactSpace M] in
private lemma scalar_support_lower {g : ℝ → SmoothRiemannianMetric I M}
    {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    {lo hi : ℝ} (hKD : Icc lo hi ⊆ D.regular)
    (ρ : M → ℝ) (hc : HasCompactSupport ρ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ t ∈ Icc lo hi, ∀ x ∈ tsupport ρ,
      -κ ≤ metricScalarAt (g t) x := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn
    ((scalar_joint hg).mono (prod_mono hKD (subset_univ _)))
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro t ht x hx
  have hh := (hB (t,x) ⟨ht,hx⟩).trans (le_max_right 0 B)
  rw [Real.norm_eq_abs] at hh
  exact (abs_le.mp hh).1

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma moving_grad_bound (g h : SmoothRiemannianMetric I M) {C B : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B) (x : M) :
    h.inner x (gradFun h ρ x) (gradFun h ρ x) ≤ C * B ^ 2 := by
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hB).mpr (hb x)
  rw [Real.sq_sqrt (metric_inner_self_nonneg g x _)] at hsq
  exact (inner_gradFun_le_of_metricUniformEquivalentOn g h he ρ (mem_univ x)).trans
    (mul_le_mul_of_nonneg_left hsq (zero_le_one.trans he.1))

private lemma transported_cutoff_identity (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ)
    (A B A₂ B₂ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hg : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (ha₂ : ∀ x, |ρ x ^ 2| ≤ A₂)
    (hg₂ : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => ρ y ^ 2) x)
      (gradFun g (fun y => ρ y ^ 2) x)) ≤ B₂) (a : TensorH1Compl g 0 0) :
    let T := scalarH1MetricEquiv g h he
    let Lρ := scalarH1Mul g ρ hρ A B hA hB ha hg
    let L₂ := scalarH1Mul g (fun y => ρ y ^ 2) (hρ.pow 2) A₂ B₂ hA₂ hB₂ ha₂ hg₂
    scalarMinimalEnergy h (T a) (T (L₂ a)) =
      scalarMinimalEnergy h (T (Lρ a)) (T (Lρ a)) -
      ∫ x, (scalarH1ToL2 g a x) ^ 2 * h.inner x (gradFun h ρ x) (gradFun h ρ x)
      ∂riemannianVolumeMeasure I M h := by
  dsimp only
  have hc₂ : HasCompactSupport (fun y => ρ y ^ 2) := by
    apply hc.mono
    intro x hx hz
    exact hx (by simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  obtain ⟨A', B', hA', hB', ha', hg'⟩ := exists_scalarH1Mul_bounds_of_compactSupport h ρ hρ hc
  obtain ⟨A₂', B₂', hA₂', hB₂', ha₂', hg₂'⟩ :=
    exists_scalarH1Mul_bounds_of_compactSupport h (fun y => ρ y ^ 2) (hρ.pow 2) hc₂
  have hm₂ := mul_transport g h he (fun y => ρ y ^ 2) (hρ.pow 2)
    A₂ B₂ A₂' B₂' hA₂ hB₂ ha₂ hg₂ hA₂' hB₂' ha₂' hg₂' a
  have hm := mul_transport g h he ρ hρ A B A' B' hA hB ha hg hA' hB' ha' hg' a
  have hp := cutoff_energy_identity h ρ hρ A' B' A₂' B₂'
    hA' hB' ha' hg' hA₂' hB₂' ha₂' hg₂' (scalarH1MetricEquiv g h he a)
  dsimp only at hp
  have hl := congrArg (fun z => scalarMinimalEnergy h (scalarH1MetricEquiv g h he a) z) hm₂
  have hr := congrArg (fun z => scalarMinimalEnergy h z z) hm
  have hi : (∫ x, (scalarH1ToL2 h (scalarH1MetricEquiv g h he a) x) ^ 2 *
      h.inner x (gradFun h ρ x) (gradFun h ρ x) ∂riemannianVolumeMeasure I M h) =
      ∫ x, (scalarH1ToL2 g a x) ^ 2 * h.inner x (gradFun h ρ x) (gradFun h ρ x)
        ∂riemannianVolumeMeasure I M h := by
    apply integral_congr_ae
    filter_upwards [(scalarH1MetricEquiv_ae g h he a).2] with x hx
    rw [hx]
  exact hl.trans (hp.trans (congrArg₂ (· - ·) hr.symm hi))

private lemma energy_bound (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {a b C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : Icc a b) :
    ‖scalarMetricFamilyEnergy g₀ g hb t‖ ≤ |Real.sqrt (C ^ Module.finrank ℝ E) * C| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  intro v
  exact ((scalarMetricFamilyForms_bound g₀ g hb t u v).2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      (norm_nonneg _))

private lemma energy_time_integrable (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (L₁ L₂ : TensorH1Compl g₀ 0 0 →L[ℝ] TensorH1Compl g₀ 0 0) :
    Integrable (fun r => scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le r)
      (L₁ (V r)) (L₂ (V r))) (volume.restrict (Icc lo hi)) := by
  have hec (a b : TensorH1Compl g₀ 0 0) :
      Continuous (fun t : Icc lo hi => scalarMetricFamilyEnergy g₀ g hb t a b) :=
    Continuous.comp (f := fun t : Icc lo hi => (t, (a, b)))
      (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2
      (continuous_id.prodMk continuous_const)
  exact time_bilinear_integrable hlt.le (scalarMetricFamilyEnergy g₀ g hb) hec
    (energy_bound g₀ g hb) (L₁.comp_memLp V) (L₂.comp_memLp V)

omit [I.Boundaryless] in
private lemma moving_memLp (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    MemLp (f : M → ℝ) 2 (riemannianVolumeMeasure I M h) :=
  (Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top
    (volumeMeasure_le g h (lt_of_lt_of_le zero_lt_one he.1)
      (fun x v => (he.2 x (mem_univ x) v).2))

omit [I.Boundaryless] in
private lemma weighted_square (g h : SmoothRiemannianMetric I M) {C A : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hc : Continuous ρ) (hA : 0 ≤ A) (ha : ∀ x, |ρ x| ≤ A)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => ρ x ^ 2 * (f x) ^ 2) (riemannianVolumeMeasure I M h) ∧
    (∫ x, ρ x ^ 2 * (f x) ^ 2 ∂riemannianVolumeMeasure I M h) ≤
      A ^ 2 * ∫ x, (f x) ^ 2 ∂riemannianVolumeMeasure I M h := by
  have hf := (moving_memLp g h he f).integrable_sq
  have hi : Integrable (fun x => ρ x ^ 2 * (f x) ^ 2)
      (riemannianVolumeMeasure I M h) := by
    apply hf.bdd_mul (c := A ^ 2) (hc.pow 2).aestronglyMeasurable
    filter_upwards with x
    change ‖ρ x ^ 2‖ ≤ A ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hA).mpr (ha x)
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  apply integral_mono hi (hf.const_mul (A ^ 2))
  intro x
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hA).mpr (ha x)

private lemma cutoff_error (g h : SmoothRiemannianMetric I M) {C B : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => (f x) ^ 2 * h.inner x (gradFun h ρ x) (gradFun h ρ x))
      (riemannianVolumeMeasure I M h) ∧
    (∫ x, (f x) ^ 2 * h.inner x (gradFun h ρ x) (gradFun h ρ x)
      ∂riemannianVolumeMeasure I M h) ≤
      C * B ^ 2 * ∫ x, (f x) ^ 2 ∂riemannianVolumeMeasure I M h := by
  have hf := (moving_memLp g h he f).integrable_sq
  have hi : Integrable (fun x => (f x) ^ 2 * h.inner x (gradFun h ρ x) (gradFun h ρ x))
      (riemannianVolumeMeasure I M h) := by
    apply hf.mul_bdd (c := C * B ^ 2)
      (TangentBundle.continuous_g_inner_of_smooth_sections h (gradG h ⟨ρ, hρ⟩)
        (gradG h ⟨ρ, hρ⟩)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg h x _)]
    exact moving_grad_bound g h he ρ hB hb x
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  apply integral_mono hi (hf.const_mul (C * B ^ 2))
  intro x
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (moving_grad_bound g h he ρ hB hb x) (sq_nonneg (f x))

omit [I.Boundaryless] in
private lemma local_rate_bound (g : SmoothRiemannianMetric I M) (ρ f u : M → ℝ) (κ : ℝ)
    (hlower : ∀ x ∈ tsupport ρ, -κ ≤ metricScalarAt g x)
    (hE : Integrable (fun x => ρ x ^ 2 * u x ^ 2) (riemannianVolumeMeasure I M g))
    (hS : Integrable (fun x => ρ x ^ 2 * f x ^ 2) (riemannianVolumeMeasure I M g))
    (hL : Integrable (fun x => f x * ρ x ^ 2 * u x) (riemannianVolumeMeasure I M g))
    (hR : Integrable (fun x => metricScalarAt g x * ρ x ^ 2 * u x ^ 2)
      (riemannianVolumeMeasure I M g)) :
    2 * (∫ x, f x * ρ x ^ 2 * u x ∂riemannianVolumeMeasure I M g) -
      (∫ x, metricScalarAt g x * ρ x ^ 2 * u x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      (κ + 1) * (∫ x, ρ x ^ 2 * u x ^ 2 ∂riemannianVolumeMeasure I M g) +
        ∫ x, ρ x ^ 2 * f x ^ 2 ∂riemannianVolumeMeasure I M g := by
  have hl := integral_mono (hL.const_mul 2) (hS.add hE) (fun x => by
    change 2 * (f x * ρ x ^ 2 * u x) ≤ ρ x ^ 2 * f x ^ 2 + ρ x ^ 2 * u x ^ 2
    nlinarith [mul_nonneg (sq_nonneg (ρ x)) (sq_nonneg (f x - u x))])
  simp only [Pi.add_apply, integral_const_mul, integral_add hS hE] at hl
  have hr := integral_mono (hE.const_mul (-κ)) hR (fun x => by
    dsimp only
    by_cases hx : x ∈ tsupport ρ
    · have hb := mul_le_mul_of_nonneg_right (hlower x hx)
        (mul_nonneg (sq_nonneg (ρ x)) (sq_nonneg (u x)))
      nlinarith
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp)
  simp only [integral_const_mul] at hr
  nlinarith

/-- The original native weak evolution satisfies a localized physical energy estimate,
including full cutoff-gradient dissipation and the actual source and cutoff error. -/
theorem scalarWeakEvolutionLocalEstimate
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let s₀ : K := ⟨lo, le_rfl, hlt.le⟩
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A B κ : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    0 ≤ κ ∧
    ∃ ha : ∀ x, |ρ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x)) ≤ B,
    (∀ t ∈ K, ∀ x ∈ tsupport ρ, -κ ≤ metricScalarAt (g t) x) ∧
    (∀ t ∈ K, ∀ x : M,
      (g t).inner x (gradFun (g t) ρ x) (gradFun (g t) ρ x) ≤ C * B ^ 2) ∧
    let Lρ := scalarH1Mul g₀ ρ hρ A B hA hB ha hgrad
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν) (u : K → L),
      (∀ b : L, Continuous (fun t => ⟪u t, b⟫_ℝ)) →
      u s₀ = f₀ → Tendsto u (𝓝 s₀) (𝓝 f₀) →
      (fun r => u (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V r)) →
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) = 0) →
      let Energy := fun r => ∫ x, (ρ x) ^ 2 * (u (pt r) x) ^ 2 ∂μ r
      let Gρ := fun r x => scalarGlobalGradient (g (pt r)) (T (pt r) (Lρ (V r))) x
      let Diss := fun r => ∫ x, (g (pt r)).inner x (Gρ r x) (Gρ r x) ∂μ r
      let Source := fun r => ∫ x, (ρ x) ^ 2 * (F r x) ^ 2 ∂μ r
      let Error := fun r => ∫ x, (u (pt r) x) ^ 2 *
        (g (pt r)).inner x (gradFun (g (pt r)) ρ x) (gradFun (g (pt r)) ρ x) ∂μ r
      let Hsrc := fun r => Source r + 2 * Error r
      let E₀ := ∫ x, (ρ x) ^ 2 * (f₀ x) ^ 2 ∂riemannianVolumeMeasure I M (g lo)
      (∀ r : ℝ,
        Integrable (fun x => (ρ x) ^ 2 * (u (pt r) x) ^ 2) (μ r) ∧
        Integrable (fun x => (g (pt r)).inner x (Gρ r x) (Gρ r x)) (μ r) ∧
        Integrable (fun x => (ρ x) ^ 2 * (F r x) ^ 2) (μ r) ∧
        Integrable (fun x => (u (pt r) x) ^ 2 *
          (g (pt r)).inner x (gradFun (g (pt r)) ρ x) (gradFun (g (pt r)) ρ x)) (μ r) ∧
        Diss r = e (pt r) (Lρ (V r)) (Lρ (V r)) ∧
        0 ≤ Energy r ∧ 0 ≤ Diss r ∧ 0 ≤ Source r ∧ 0 ≤ Error r ∧
        Source r ≤ A ^ 2 * ∫ x, (F r x) ^ 2 ∂μ r ∧
        Error r ≤ C * B ^ 2 * ∫ x, (u (pt r) x) ^ 2 ∂μ r) ∧
      Integrable Energy ν ∧ Integrable Diss ν ∧ Integrable Source ν ∧
      Integrable Error ν ∧ Integrable Hsrc ν ∧
      ∃ Z : ℝ → ℝ, AbsolutelyContinuousOnInterval Z lo hi ∧ ContinuousOn Z K ∧
        Z =ᵐ[ν] Energy ∧ Z lo = E₀ ∧ (∀ t ∈ K, 0 ≤ Z t) ∧
        (∀ᵐ r ∂ν, HasDerivAt Z (deriv Z r) r ∧
          deriv Z r + 2 * Diss r ≤ (κ + 1) * Z r + Hsrc r) ∧
        (∀ a ∈ K, ∀ b ∈ K, a ≤ b →
          Z b + 2 * ∫ r in a..b, Diss r ≤
            Z a + ∫ r in a..b, (κ + 1) * Z r + Hsrc r) ∧
        (∀ a ∈ K, ∀ b ∈ K, a ≤ b →
          Real.exp (-(κ + 1) * (b - a)) * Z b +
            2 * ∫ r in a..b, Real.exp (-(κ + 1) * (r - a)) * Diss r ≤
          Z a + ∫ r in a..b, Real.exp (-(κ + 1) * (r - a)) * Hsrc r) ∧
        (∀ t ∈ K,
          Z t + 2 * ∫ r in lo..t, Real.exp ((κ + 1) * (t - r)) * Diss r ≤
            Real.exp ((κ + 1) * (t - lo)) * E₀ +
              ∫ r in lo..t, Real.exp ((κ + 1) * (t - r)) * Hsrc r) := by
  dsimp only
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let j := scalarH1ToL2 g₀
  let e := scalarMetricFamilyEnergy g₀ g hb
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  have hc₂ : HasCompactSupport (fun y => ρ y ^ 2) := by
    apply hρc.mono
    intro x hx hz
    exact hx (by simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  obtain ⟨A, B, hA, hB, ha, hgρ⟩ := exists_scalarH1Mul_bounds_of_compactSupport g₀ ρ hρ hρc
  obtain ⟨κ, hκ, hlower⟩ := scalar_support_lower hg hKD ρ hρc
  obtain ⟨A₂, B₂, hA₂, hB₂, ha₂, hg₂, hweak⟩ :=
    scalarWeakEvolutionLocalEnergy g₀ hg hlt hKD hb hpde (fun x => ρ x ^ 2) (hρ.pow 2) hc₂
  let Lρ := scalarH1Mul g₀ ρ hρ A B hA hB ha hgρ
  let L₂ := scalarH1Mul g₀ (fun x => ρ x ^ 2) (hρ.pow 2) A₂ B₂ hA₂ hB₂ ha₂ hg₂
  refine ⟨A, B, κ, hA, hB, hκ, ha, hgρ, hlower,
    fun t ht x => moving_grad_bound g₀ (g t) (hb t ht) ρ hB hgρ x, ?_⟩
  intro f₀ F V u huc hu₀ hulim hae hw
  obtain ⟨hs, hEi, hLi, hGi, hCi, hRi, Z, hAC, hZc, hZE, hZ₀, hZd, hFTC, _hIBP, _hUnique⟩ :=
    hweak f₀ F V u huc hu₀ hulim hae hw
  clear hweak hw huc hu₀ hulim
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let Energy := fun r => ∫ x, ρ x ^ 2 * (u (pt r) x) ^ 2 ∂μ r
  let Gρ := fun r x => scalarGlobalGradient (g (pt r)) (T (pt r) (Lρ (V r))) x
  let Diss := fun r => ∫ x, (g (pt r)).inner x (Gρ r x) (Gρ r x) ∂μ r
  let Source := fun r => ∫ x, ρ x ^ 2 * (F r x) ^ 2 ∂μ r
  let Error := fun r => ∫ x, (u (pt r) x) ^ 2 *
    (g (pt r)).inner x (gradFun (g (pt r)) ρ x) (gradFun (g (pt r)) ρ x) ∂μ r
  let Hsrc := fun r => Source r + 2 * Error r
  let Grad := fun r => e (pt r) (V r) (L₂ (V r))
  let Load := fun r => ∫ x, F r x * ρ x ^ 2 * j (V r) x ∂μ r
  let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * ρ x ^ 2 * (j (V r) x) ^ 2 ∂μ r
  let Rate := fun r => 2 * Load r - 2 * Grad r - Curv r
  have hdiss (r : ℝ) : Diss r = e (pt r) (Lρ (V r)) (Lρ (V r)) := by
    exact (energy_physical (g (pt r)) (T (pt r) (Lρ (V r)))
      (T (pt r) (Lρ (V r)))).symm
  have hDint (r : ℝ) : Integrable (fun x => (g (pt r)).inner x (Gρ r x) (Gρ r x)) (μ r) :=
    (scalarGlobalGradient_energy (g (pt r)) (T (pt r) (Lρ (V r)))).1
  have hSint (r : ℝ) := weighted_square g₀ (g (pt r)) (hb (pt r) (pt r).property)
    ρ hρ.continuous hA ha (F r)
  have hXint (r : ℝ) := cutoff_error g₀ (g (pt r)) (hb (pt r) (pt r).property)
    ρ hρ hB hgρ (u (pt r))
  have hDi : Integrable Diss ν :=
    (energy_time_integrable g₀ hg hlt hKD hb V Lρ Lρ).congr
      (ae_of_all _ fun r => (hdiss r).symm)
  have hError : Error =ᵐ[ν] fun r => Diss r - Grad r := by
    filter_upwards [hae] with r hr
    have he := transported_cutoff_identity g₀ (g (pt r)) (hb (pt r) (pt r).property)
      ρ hρ hρc A B A₂ B₂ hA hB ha hgρ hA₂ hB₂ ha₂ hg₂ (V r)
    change Grad r = e (pt r) (Lρ (V r)) (Lρ (V r)) - _ at he
    rw [← hdiss r] at he
    change (∫ x, (u (pt r) x)^2 * _ ∂μ r) = _
    change u (pt r) = j (V r) at hr
    rw [hr]
    linarith
  have hXi : Integrable Error ν := (hDi.sub hGi).congr hError.symm
  obtain ⟨N, J, R, _hN, hJR, hJB, hJ, _hR, _hd, _hRJ, _hI, _hJFTC, _hRC⟩ :=
    scalarMetricCompactMassDerivative g₀ hg hlt hKD hb hpde
      (fun x => ρ x ^ 2) (hρ.pow 2) hc₂
  have hJc (f b : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
      Continuous (fun t => J t f b) :=
    (hJ.clm_apply continuous_const).clm_apply continuous_const
  have hSi : Integrable Source ν := by
    apply (time_bilinear_integrable hlt.le J hJc (fun t => (hJB t).1)
      (Lp.memLp F) (Lp.memLp F)).congr
    apply ae_of_all
    intro r
    change J (pt r) (F r) (F r) = Source r
    rw [(hJR (pt r) (F r) (F r)).2.2.1]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [Source, μ]; ring
  have hHi : Integrable Hsrc ν := hSi.add (hXi.const_mul 2)
  have hrate : ∀ᵐ r ∂ν, Rate r + 2 * Diss r ≤ (κ + 1) * Z r + Hsrc r := by
    filter_upwards [hae, hError, hZE] with r hr hx hz
    change u (pt r) = j (V r) at hr
    have hEj : Integrable (fun x => ρ x ^ 2 * (j (V r) x) ^ 2) (μ r) := by
      rw [← hr]
      exact (hs r).1
    have hbnd := local_rate_bound (g (pt r)) ρ (F r) (j (V r)) κ
      (hlower (pt r) (pt r).property)
      hEj (hSint r).1 (hs r).2.1 (hs r).2.2.1
    change u (pt r) = j (V r) at hr
    have hev : (∫ x, ρ x ^ 2 * (j (V r) x) ^ 2 ∂μ r) = Energy r := by
      rw [← hr]
    change Z r = Energy r at hz
    change 2 * Load r - Curv r ≤ (κ + 1) *
      (∫ x, ρ x ^ 2 * (j (V r) x) ^ 2 ∂μ r) + Source r at hbnd
    rw [hev, ← hz] at hbnd
    dsimp only [Rate, Hsrc]
    linarith
  have hZn : ∀ t ∈ K, 0 ≤ Z t := by
    apply continuous_le_of_ae hlt continuousOn_const hZc
    filter_upwards [hZE] with r hr
    rw [hr]
    exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hweight (a b : K) (hab : a.val ≤ b.val) :=
    weighted_estimate hlt (κ + 1) hAC hRi hDi hHi hZd hrate a b hab
  refine ⟨?_, hEi, hDi, hSi, hXi, hHi, Z, hAC, hZc, hZE, hZ₀, hZn, ?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨(hs r).1, hDint r, (hSint r).1, (hXint r).1, hdiss r, ?_, ?_, ?_, ?_,
      (hSint r).2, (hXint r).2⟩
    · exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact integral_nonneg (fun x => metric_inner_self_nonneg _ x _)
    · exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg _ x _))
  · filter_upwards [hZd, hrate] with r hd hr
    exact ⟨hd.deriv ▸ hd, hd.deriv ▸ hr⟩
  · intro a haK b hbK hab
    have hi := hRi.add (hDi.const_mul 2)
    have hc : Integrable (fun r => (κ + 1) * Z r + Hsrc r) ν :=
      (hZc.integrableOn_Icc.const_mul (κ + 1)).add hHi
    have hm := intervalIntegral.integral_mono_ae_restrict hab
      (slab_interval hi ⟨a,haK⟩ ⟨b,hbK⟩) (slab_interval hc ⟨a,haK⟩ ⟨b,hbK⟩)
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc haK.1 hbK.2) le_rfl) hrate)
    change (∫ r in a..b, Rate r + 2 * Diss r) ≤
      ∫ r in a..b, (κ + 1) * Z r + Hsrc r at hm
    have hri : Integrable Rate ν := hRi
    rw [intervalIntegral.integral_add (slab_interval hri ⟨a,haK⟩ ⟨b,hbK⟩)
      (slab_interval (hDi.const_mul 2) ⟨a,haK⟩ ⟨b,hbK⟩), intervalIntegral.integral_const_mul,
      ac_integral_identity hlt hAC hZd ⟨a,haK⟩ ⟨b,hbK⟩] at hm
    linarith
  · intro a haK b hbK hab
    exact hweight ⟨a,haK⟩ ⟨b,hbK⟩ hab
  · intro t ht
    have hh := hweight ⟨lo, le_rfl, hlt.le⟩ ⟨t,ht⟩ ht.1
    have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos ((κ+1)*(t-lo))).le
    have hwprod (r : ℝ) : Real.exp ((κ+1)*(t-lo)) *
        Real.exp (-(κ+1)*(r-lo)) = Real.exp ((κ+1)*(t-r)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hconv (f : ℝ → ℝ) : Real.exp ((κ+1)*(t-lo)) *
        (∫ r in lo..t, Real.exp (-(κ+1)*(r-lo)) * f r) =
        ∫ r in lo..t, Real.exp ((κ+1)*(t-r)) * f r := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      rw [← mul_assoc, hwprod]
    dsimp only at hm
    rw [mul_add, mul_add, ← mul_assoc, hwprod, sub_self, mul_zero, Real.exp_zero,
      one_mul, show Real.exp ((κ+1)*(t-lo)) * (2 * (∫ r in lo..t,
        Real.exp (-(κ+1)*(r-lo)) * Diss r)) =
        2 * (Real.exp ((κ+1)*(t-lo)) * (∫ r in lo..t,
          Real.exp (-(κ+1)*(r-lo)) * Diss r)) by ring, hconv Diss, hconv Hsrc, hZ₀] at hm
    exact hm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
