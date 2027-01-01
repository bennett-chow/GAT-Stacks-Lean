/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryNegativePartEnergy
import RicciFlow.Analysis.Sobolev.ScalarLyapunovCutoff
import DifferentialGeometry.Geometry.Operator.MetricComparison

/-!
# Comparison for scalar weak evolution on a moving metric

The finite-energy proper exhaustion removes the compact cutoff error. The
initial energy anchor is derived from the original weak boundary law.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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



private lemma ac_constant_bound {lo hi κ D : ℝ} (hlt : lo < hi) (hκ : 0 ≤ κ)
    (hD : 0 ≤ D) {Z d : ℝ → ℝ} (hZ : AbsolutelyContinuousOnInterval Z lo hi)
    (hdint : Integrable d (volume.restrict (Icc lo hi))) (hz : Z lo = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt Z (d t) t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc lo hi), d t ≤ κ * Z t + D)
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    Z t ≤ D * (hi - lo) * Real.exp (κ * (hi - lo)) := by
  have hw := weighted_estimate hlt (e := fun _ => 0) (q := fun _ => D) κ hZ hdint
    (integrable_const 0) (integrable_const D) hd (by simpa only [mul_zero, add_zero] using hb)
    ⟨lo, left_mem_Icc.mpr hlt.le⟩ ⟨t, ht⟩ ht.1
  simp only [hz, mul_zero, intervalIntegral.integral_zero, add_zero, zero_add] at hw
  have he : (∫ r in lo..t, Real.exp (-κ * (r - lo)) * D) ≤ D * (t - lo) := by
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := lo) (b := t)
      (C := D) (f := fun r => Real.exp (-κ * (r - lo)) * D) (by
        intro r hr
        rw [uIoc_of_le ht.1] at hr
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hD)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ)
            (sub_nonneg.mpr hr.1.le))) hD).trans_eq
          (one_mul D))
    simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using hn
  have hh := mul_le_mul_of_nonneg_left (hw.trans he) (Real.exp_pos (κ * (t - lo))).le
  have hc : Real.exp (κ * (t - lo)) * Real.exp (-κ * (t - lo)) = 1 := by
    rw [← Real.exp_add, show κ * (t - lo) + -κ * (t - lo) = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hc, one_mul] at hh
  calc
    Z t ≤ Real.exp (κ * (t - lo)) * (D * (t - lo)) := by simpa only [mul_assoc] using hh
    _ ≤ Real.exp (κ * (hi - lo)) * (D * (hi - lo)) := by
      apply mul_le_mul
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 lo) hκ)
      · exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 lo) hD
      · exact mul_nonneg hD (sub_nonneg.mpr ht.1)
      · exact (Real.exp_pos _).le
    _ = _ := by ring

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


private abbrev weakBoundary
    (g₀ : SmoothRiemannianMetric I M) {g : ℝ → SmoothRiemannianMetric I M}
    {lo hi C : ℝ} (hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi))) : Prop :=
  ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    let μ := fun r => riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))
    let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
    let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) -
      scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le r) (V r) b -
      ∫ x, metricScalarAt (g (projIcc lo hi hlt.le r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
      Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) (volume.restrict (Icc lo hi)) ∧
      (∫ r, deriv η r * Pψ r + η r * Qψ r ∂volume.restrict (Icc lo hi)) =
        -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)

omit [I.Boundaryless] in
private lemma volume_ac (g h : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M g := by
  rw [riemannianVolumeMeasure_eq_withDensity g h]
  exact withDensity_absolutelyContinuous _ _

omit [I.Boundaryless] in
private lemma zero_integral (g h : SmoothRiemannianMetric I M) (ψ : M → ℝ) :
    (∫ x, (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x * ψ x
      ∂riemannianVolumeMeasure I M h) = 0 := by
  calc
    _ = ∫ x, (0 : ℝ) ∂riemannianVolumeMeasure I M h := by
      apply integral_congr_ae
      filter_upwards [(volume_ac g h).ae_eq
        (Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g))] with x hx
      simp only [hx, Pi.zero_apply, zero_mul]
    _ = 0 := integral_zero _ _

private lemma cutoff_error_bound (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ)
    (hi : Integrable (fun x => g.inner x (gradFun g ρ x) (gradFun g ρ x))
      (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 0 0) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ B) :
    (∫ x, (scalarH1ToL2 g a x)^2 * h.inner x (gradFun h ρ x) (gradFun h ρ x)
      ∂riemannianVolumeMeasure I M h) ≤
    B^2 * C * Real.sqrt (C ^ Module.finrank ℝ E) *
      ∫ x, g.inner x (gradFun g ρ x) (gradFun g ρ x) ∂riemannianVolumeMeasure I M g := by
  let q := fun x => g.inner x (gradFun g ρ x) (gradFun g ρ x)
  let J := Real.sqrt (C ^ Module.finrank ℝ E)
  have hC : 0 ≤ C := zero_le_one.trans he.1
  have hv : riemannianVolumeMeasure I M h ≤
      ENNReal.ofReal J • riemannianVolumeMeasure I M g :=
    volumeMeasure_le g h (zero_lt_one.trans_le he.1)
      (fun x v => (he.2 x (mem_univ x) v).2)
  have hsm : Integrable (fun x => B^2 * C * q x)
      (ENNReal.ofReal J • riemannianVolumeMeasure I M g) :=
    (hi.const_mul (B^2 * C)).smul_measure ENNReal.ofReal_ne_top
  obtain ⟨A, D, hA, hD, hρA, hρD⟩ := exists_scalarH1Mul_bounds_of_compactSupport h ρ hρ hc
  have hie : Integrable (fun x => (scalarH1ToL2 g a x)^2 *
      h.inner x (gradFun h ρ x) (gradFun h ρ x)) (riemannianVolumeMeasure I M h) := by
    apply (scalarH1Mul_energy_terms h ρ hρ A D hA hD hρA hρD
      (scalarH1MetricEquiv g h he a)).2.congr
    filter_upwards [(scalarH1MetricEquiv_ae g h he a).2] with x hx
    rw [hx]
  calc
    _ ≤ ∫ x, B^2 * C * q x ∂riemannianVolumeMeasure I M h := by
      apply integral_mono_ae hie (hsm.mono_measure hv)
      filter_upwards [(volume_ac g h).ae_le ha] with x hx
      have hs : (scalarH1ToL2 g a x)^2 ≤ B^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr hx
      have hg := inner_gradFun_le_of_metricUniformEquivalentOn g h he ρ (mem_univ x)
      calc
        _ ≤ B^2 * (C * q x) := mul_le_mul hs hg
          (metric_inner_self_nonneg h x _) (sq_nonneg B)
        _ = _ := by ring
    _ ≤ ∫ x, B^2 * C * q x ∂ENNReal.ofReal J • riemannianVolumeMeasure I M g :=
      integral_mono_measure hv (ae_of_all _ fun x =>
        mul_nonneg (mul_nonneg (sq_nonneg B) hC) (metric_inner_self_nonneg g x _)) hsm
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), integral_const_mul]
      simp only [smul_eq_mul]
      dsimp only [J, q]
      ring


private lemma negPart_transport (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C) (a : TensorH1Compl g 0 0) :
    scalarH1MetricEquiv g h he (scalarH1NegPart g a) =
      scalarH1NegPart h (scalarH1MetricEquiv g h he a) := by
  apply scalarH1ToL2_injective h
  apply Lp.ext
  filter_upwards [(scalarH1MetricEquiv_ae g h he (scalarH1NegPart g a)).2,
    (volume_ac g h).ae_eq (scalarH1NegPart_scalar g a),
    scalarH1NegPart_scalar h (scalarH1MetricEquiv g h he a),
    (scalarH1MetricEquiv_ae g h he a).2] with x ht hn hn' ha
  rw [ht, hn, hn', ha]

private lemma negPart_energy_identity (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    scalarMinimalEnergy g a (scalarH1Mul g φ hφ A B hA hB ha hb (scalarH1NegPart g a)) =
      -scalarMinimalEnergy g (scalarH1NegPart g a)
        (scalarH1Mul g φ hφ A B hA hB ha hb (scalarH1NegPart g a)) := by
  rw [energy_physical, energy_physical, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [scalarH1NegPart_scalar g a, scalarH1NegPart_gradient g a,
    scalarH1Mul_gradient g φ hφ A B hA hB ha hb (scalarH1NegPart g a)] with x hs hn hm
  change (scalarGlobalGradient g (scalarH1NegPart g a) x : TangentSpace I x) =
    (if scalarH1ToL2 g a x < 0 then -scalarGlobalGradient g a x else 0) at hn
  change (scalarGlobalGradient g (scalarH1Mul g φ hφ A B hA hB ha hb
    (scalarH1NegPart g a)) x : TangentSpace I x) = _ at hm
  by_cases hx : scalarH1ToL2 g a x < 0
  · rw [ite_eq_left hx] at hn
    rw [hn]
    simp only [map_neg, neg_apply, neg_neg]
  · rw [ite_eq_right hx] at hn
    have hz : scalarH1ToL2 g (scalarH1NegPart g a) x = 0 :=
      hs.trans (max_eq_right (neg_nonpos.mpr (le_of_not_gt hx)))
    rw [hm, hn, hz]
    simp

private lemma transported_negPart_identity (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    let T := scalarH1MetricEquiv g h he
    let Lφ := scalarH1Mul g φ hφ A B hA hB ha hb
    scalarMinimalEnergy h (T a) (T (Lφ (scalarH1NegPart g a))) =
      -scalarMinimalEnergy h (T (scalarH1NegPart g a)) (T (Lφ (scalarH1NegPart g a))) := by
  dsimp only
  obtain ⟨A', B', hA', hB', ha', hb'⟩ := exists_scalarH1Mul_bounds_of_compactSupport h φ hφ hc
  rw [mul_transport g h he φ hφ A B A' B' hA hB ha hb hA' hB' ha' hb',
    negPart_transport g h he a]
  exact negPart_energy_identity h φ hφ A' B' hA' hB' ha' hb' (scalarH1MetricEquiv g h he a)

private lemma cutoff_negative_bound
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hScalar : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ)
    (hρi : Integrable (fun x => g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x))
      (riemannianVolumeMeasure I M g₀))
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (hw : weakBoundary g₀ hlt hb f₀ F V)
    (hf₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ f₀ x)
    (hF : ∀ᵐ r ∂volume.restrict (Icc lo hi),
      ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ F r x)
    {B : ℝ} (hB : 0 ≤ B)
    (hVB : ∀ᵐ r ∂volume.restrict (Icc lo hi), ∀ᵐ x ∂riemannianVolumeMeasure I M g₀,
      max (-scalarH1ToL2 g₀ (V r) x) 0 ≤ B) :
    ∀ᵐ r ∂volume.restrict (Icc lo hi),
      (∫ x, ρ x ^ 2 * (max (-scalarH1ToL2 g₀ (V r) x) 0)^2
        ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))) ≤
      (2 * B^2 * C * Real.sqrt (C ^ Module.finrank ℝ E) * (hi - lo) *
        Real.exp (κ * (hi - lo))) *
      ∫ x, g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x) ∂riemannianVolumeMeasure I M g₀ := by
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let j := scalarH1ToL2 g₀
  let e := scalarMetricFamilyEnergy g₀ g hb
  let χ := fun x => ρ x ^ 2
  let N := fun r => scalarH1NegPart g₀ (V r)
  let cap := ∫ x, g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x) ∂μ₀
  let err := B^2 * C * Real.sqrt (C ^ Module.finrank ℝ E) * cap
  have herr : 0 ≤ err := mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg B) (zero_le_one.trans (hb lo (left_mem_Icc.mpr hlt.le)).1))
      (Real.sqrt_nonneg _))
    (integral_nonneg fun x => metric_inner_self_nonneg g₀ x _)
  obtain ⟨A₂, B₂, hA₂, hB₂, ha₂, hg₂, hout⟩ :=
    scalarWeakBoundaryNegativePartEnergy g₀ hg hlt hKD hb hpde ρ hρ hc
  let Lχ := scalarH1Mul g₀ χ (hρ.pow 2) A₂ B₂ hA₂ hB₂ ha₂ hg₂
  have he := hout f₀ F V hw
  dsimp only at he
  rcases he with ⟨_, hNscalar, _, hs, _, _, _, _, hrate, Z, hZ, _, hZE, hZlo, _, hd, _⟩
  have hz : Z lo = 0 := by
    rw [hZlo]
    calc
      _ = ∫ x, (0 : ℝ) ∂riemannianVolumeMeasure I M (g lo) := by
        apply integral_congr_ae
        filter_upwards [(volume_ac g₀ (g lo)).ae_le hf₀] with x hx
        rw [max_eq_right (neg_nonpos.mpr hx)]
        simp
      _ = 0 := integral_zero _ _
  have hload : ∀ᵐ r ∂ν, 0 ≤ ∫ x, F r x * χ x * max (-j (V r) x) 0 ∂μ r := by
    filter_upwards [hF] with r hr
    apply integral_nonneg_of_ae
    filter_upwards [(volume_ac g₀ (g (pt r))).ae_le hr] with x hx
    exact mul_nonneg (mul_nonneg hx (sq_nonneg _)) (le_max_right _ _)
  obtain ⟨A, Dρ, hA, hDρ, ha, hgρ⟩ := exists_scalarH1Mul_bounds_of_compactSupport g₀ ρ hρ hc
  let Lρ := scalarH1Mul g₀ ρ hρ A Dρ hA hDρ ha hgρ
  have hc₂ : HasCompactSupport χ := by
    apply hc.mono
    intro x hx hz
    exact hx (by simp only [χ, hz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  have hgrad : ∀ᵐ r ∂ν, e (pt r) (V r) (Lχ (N r)) ≤ err := by
    filter_upwards [hVB] with r hr
    have hnB : ∀ᵐ x ∂μ₀, |j (N r) x| ≤ B := by
      filter_upwards [hr, (hNscalar r).1] with x hx hn
      change |scalarH1ToL2 g₀ (scalarH1NegPart g₀ (V r)) x| ≤ B
      rw [hn, abs_of_nonneg (le_max_right _ _)]
      exact hx
    have hid := transported_cutoff_identity g₀ (g (pt r)) (hb _ (pt r).property)
      ρ hρ hc A Dρ A₂ B₂ hA hDρ ha hgρ hA₂ hB₂ ha₂ hg₂ (N r)
    have hbnd := cutoff_error_bound g₀ (g (pt r)) (hb _ (pt r).property) ρ hρ hc hρi (N r) hB hnB
    have hpos := scalarMinimalEnergy_nonneg (g (pt r))
      (scalarH1MetricEquiv g₀ (g (pt r)) (hb _ (pt r).property) (Lρ (N r)))
    have hneg := transported_negPart_identity g₀ (g (pt r)) (hb _ (pt r).property)
      χ (hρ.pow 2) hc₂ A₂ B₂ hA₂ hB₂ ha₂ hg₂ (V r)
    change e (pt r) (N r) (Lχ (N r)) = _ at hid
    change e (pt r) (V r) (Lχ (N r)) = -e (pt r) (N r) (Lχ (N r)) at hneg
    change _ ≤ err at hbnd
    linarith
  have hcurv (r : ℝ) : -κ * (∫ x, χ x * (max (-j (V r) x) 0)^2 ∂μ r) ≤
      ∫ x, metricScalarAt (g (pt r)) x * χ x * (max (-j (V r) x) 0)^2 ∂μ r := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((hs r).1.const_mul (-κ)) (hs r).2.2.1
    filter_upwards with x
    have hh := mul_le_mul_of_nonneg_right (hScalar _ (pt r).property x)
      (mul_nonneg (sq_nonneg (ρ x)) (sq_nonneg (max (-j (V r) x) 0)))
    nlinarith only [hh]
  have hdiff : ∀ᵐ r ∂ν,
      -2 * (∫ x, F r x * χ x * max (-j (V r) x) 0 ∂μ r) +
        2 * e (pt r) (V r) (Lχ (N r)) -
        (∫ x, metricScalarAt (g (pt r)) x * χ x * (max (-j (V r) x) 0)^2 ∂μ r) ≤
      κ * Z r + 2 * err := by
    filter_upwards [hload, hgrad, hZE] with r hl hg' hz'
    have hh := hcurv r
    change Z r = ∫ x, χ x * (max (-j (V r) x) 0)^2 ∂μ r at hz'
    rw [hz']
    linarith
  have hfinal (t : ℝ) (ht : t ∈ Icc lo hi) :
      Z t ≤ 2 * err * (hi - lo) * Real.exp (κ * (hi - lo)) :=
    ac_constant_bound hlt hκ (mul_nonneg (by norm_num) herr) hZ hrate hz hd hdiff t ht
  filter_upwards [hZE, ae_restrict_mem measurableSet_Icc] with r hr hrt
  have hh := hfinal r hrt
  rw [hr] at hh
  convert hh using 1
  dsimp only [err, cap, μ₀]
  ring

private lemma weakBoundary_neg_zero
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hScalar : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (ell : M → ℝ) (hEll : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hEllPos : ∀ x, 1 ≤ ell x) (hProper : IsProperMap ell)
    (hEllEnergy : Integrable
      (fun x => g₀.inner x (gradFun g₀ ell x) (gradFun g₀ ell x))
      (riemannianVolumeMeasure I M g₀))
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (hw : weakBoundary g₀ hlt hb f₀ F V)
    (hf₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ f₀ x)
    (hF : ∀ᵐ r ∂volume.restrict (Icc lo hi),
      ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ F r x)
    {B : ℝ} (hB : 0 ≤ B)
    (hVB : ∀ᵐ r ∂volume.restrict (Icc lo hi), ∀ᵐ x ∂riemannianVolumeMeasure I M g₀,
      max (-scalarH1ToL2 g₀ (V r) x) 0 ≤ B) :
    ∀ᵐ r ∂volume.restrict (Icc lo hi), scalarH1NegPart g₀ (V r) = 0 := by
  obtain ⟨Q, ρ, _, hρ, hpoint, hcap, _⟩ :=
    DifferentialGeometry.Analysis.Sobolev.IntrinsicLp.exists_scalar_cutoffs_of_finite_energy_proper
      g₀ ell hEll hEllPos hProper hEllEnergy
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let j := scalarH1ToL2 g₀
  let A := 2 * B^2 * C * Real.sqrt (C ^ Module.finrank ℝ E) * (hi - lo) *
    Real.exp (κ * (hi - lo))
  have hn (n : ℕ) : ∀ᵐ r ∂ν,
      (∫ x, ρ n x ^ 2 * (max (-j (V r) x) 0)^2 ∂μ r) ≤
      A * ∫ x, g₀.inner x (gradFun g₀ (ρ n) x) (gradFun g₀ (ρ n) x) ∂μ₀ :=
    cutoff_negative_bound g₀ hg hlt hKD hb hpde κ hκ hScalar (ρ n) (hρ n).1
      (hρ n).2.1 (hρ n).2.2.2.2.2.1 f₀ F V hw hf₀ hF hB hVB
  filter_upwards [ae_all_iff.mpr hn] with r hr
  let n := scalarH1NegPart g₀ (V r)
  have hns : (fun x => j n x) =ᵐ[μ r] fun x => max (-j (V r) x) 0 :=
    (volume_ac g₀ (g (pt r))).ae_eq (scalarH1NegPart_scalar g₀ (V r))
  have hnj : MemLp (fun x => j n x) 2 (μ r) :=
    MemLp.ae_eq (scalarH1MetricEquiv_ae g₀ (g (pt r)) (hb _ (pt r).property) n).2
      (Lp.memLp (scalarH1ToL2 (g (pt r))
        (scalarH1MetricEquiv g₀ (g (pt r)) (hb _ (pt r).property) n)))
  have hj : MemLp (fun x => max (-j (V r) x) 0) 2 (μ r) := hnj.ae_eq hns
  have hdct : Tendsto (fun n => ∫ x, ρ n x ^ 2 * (max (-j (V r) x) 0)^2 ∂μ r) atTop
      (𝓝 (∫ x, (max (-j (V r) x) 0)^2 ∂μ r)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (max (-j (V r) x) 0)^2)
    · intro n
      exact ((hρ n).1.continuous.pow 2).aestronglyMeasurable.mul
        hj.integrable_sq.aestronglyMeasurable
    · exact hj.integrable_sq
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hsq : ρ n x ^ 2 ≤ 1 := by
        nlinarith [((hρ n).2.2.1 x).1, ((hρ n).2.2.1 x).2]
      exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)
    · filter_upwards with x
      simpa only [one_pow, one_mul] using ((hpoint x).pow 2).mul_const ((max (-j (V r) x) 0)^2)
  have hmass : (∫ x, (max (-j (V r) x) 0)^2 ∂μ r) = 0 := by
    apply le_antisymm
    · have hzero : Tendsto (fun n => A * ∫ x,
          g₀.inner x (gradFun g₀ (ρ n) x) (gradFun g₀ (ρ n) x) ∂μ₀) atTop (𝓝 0) := by
        simpa only [mul_zero] using hcap.const_mul A
      exact le_of_tendsto_of_tendsto' hdct hzero hr
    · exact integral_nonneg (fun _ => sq_nonneg _)
  have hsqzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hj.integrable_sq).mp hmass
  have hnzero : (fun x => j n x) =ᵐ[μ r] fun _ => 0 := by
    filter_upwards [hns, hsqzero] with x hx hs
    rw [hx]
    exact eq_zero_of_pow_eq_zero (by simpa only [Pi.zero_apply] using hs)
  have hjzero : j n = 0 := by
    apply Lp.ext
    exact ((volume_ac (g (pt r)) g₀).ae_eq hnzero).trans (Lp.coeFn_zero ℝ 2 μ₀).symm
  exact scalarH1ToL2_injective g₀ (by simpa only [map_zero] using hjzero)

private lemma nonneg_of_negPart_zero (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (ha : scalarH1NegPart g a = 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g a x := by
  have hs := scalarH1NegPart_scalar g a
  rw [ha, map_zero] at hs
  filter_upwards [hs, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
  rw [hz] at hx
  simp only [Pi.zero_apply] at hx
  have hn := (le_max_left (-scalarH1ToL2 g a x) 0).trans_eq hx.symm
  exact neg_nonpos.mp hn

/-- Nonnegative original data and forcing preserve the native scalar order under a genuine
one-sided negative-part bound and proper finite-energy exhaustion. -/
theorem scalarWeakBoundaryNonneg
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hScalar : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (ell : M → ℝ) (hEll : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hEllPos : ∀ x, 1 ≤ ell x) (hProper : IsProperMap ell)
    (hEllEnergy : Integrable
      (fun x => g₀.inner x (gradFun g₀ ell x) (gradFun g₀ ell x))
      (riemannianVolumeMeasure I M g₀)) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let WeakBoundary := fun (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν) =>
    ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
        Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
        (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
          -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)
  ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
    WeakBoundary f₀ F V →
    (∀ᵐ x ∂μ₀, 0 ≤ f₀ x) →
    (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, 0 ≤ F r x) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀,
      max (-scalarH1ToL2 g₀ (V r) x) 0 ≤ B) →
    ∀ᵐ r ∂ν,
      scalarH1NegPart g₀ (V r) = 0 ∧
      (∀ᵐ x ∂μ₀, 0 ≤ scalarH1ToL2 g₀ (V r) x) ∧
      (∀ᵐ x ∂μ r, 0 ≤ scalarH1ToL2 g₀ (V r) x)
 := by
  dsimp only
  intro f₀ F V hw hf₀ hF hbound
  obtain ⟨B, hB, hVB⟩ := hbound
  have hz := weakBoundary_neg_zero g₀ hg hlt hKD hb hpde κ hκ hScalar
    ell hEll hEllPos hProper hEllEnergy f₀ F V hw hf₀ hF hB hVB
  filter_upwards [hz] with r hr
  have hn := nonneg_of_negPart_zero g₀ (V r) hr
  exact ⟨hr, hn, (volume_ac g₀ (g (projIcc lo hi hlt.le r))).ae_le hn⟩

private lemma weakBoundary_sub_data
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (f₁ f₂ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F₁ F₂ : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V₁ V₂ : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (h₁ : weakBoundary g₀ hlt hb f₁ F₁ V₁) (h₂ : weakBoundary g₀ hlt hb f₂ F₂ V₂) :
    weakBoundary g₀ hlt hb (f₁ - f₂) (F₁ - F₂) (V₁ - V₂) := by
  intro ψ hψ hψc
  dsimp only
  intro η hη hηhi
  obtain ⟨B, R, _, hR, _⟩ := scalarMetricCompactTest g₀ hg hlt hKD hb hpde ψ hψ hψc
  let μ₀ := riemannianVolumeMeasure I M g₀
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  let J := scalarL2MetricFamilyMass g₀ g hb
  have hψMem : MemLp ψ 2 μ₀ := by
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g₀
    exact hψ.continuous.memLp_of_hasCompactSupport hψc
  let ψL := hψMem.toLp ψ
  have hpair (t : Icc lo hi) (f : Lp ℝ 2 μ₀) :
      (∫ x, f x * ψ x ∂riemannianVolumeMeasure I M (g t)) = J t f ψL := by
    rw [(scalarL2MetricFamilyMass_pair g₀ g hb t f ψL).2]
    apply integral_congr_ae
    filter_upwards [(volume_ac g₀ (g t)).ae_eq hψMem.coeFn_toLp] with x hx
    rw [hx]
  let T := fun (F : Lp (Lp ℝ 2 μ₀) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi))) (r : ℝ) =>
    deriv η r * m (pt r) (V r) b + η r * (J (pt r) (F r) ψL - e (pt r) (V r) b + R (pt r) (V r))
  have heq (F : Lp (Lp ℝ 2 μ₀) 2 (volume.restrict (Icc lo hi)))
      (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi))) (r : ℝ) :
      deriv η r * (∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r) +
      η r * ((∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r) = T F V r := by
    dsimp only [T]
    rw [(hR (pt r) (V r)).2.1, (hR (pt r) (V r)).2.2.2.1, hpair (pt r) (F r)]
    ring
  have hh₁ := h₁ ψ hψ hψc η hη hηhi
  have hh₂ := h₂ ψ hψ hψc η hη hηhi
  have h₁i : Integrable (T F₁ V₁) (volume.restrict (Icc lo hi)) :=
    hh₁.1.congr (ae_of_all _ (heq F₁ V₁))
  have h₂i : Integrable (T F₂ V₂) (volume.restrict (Icc lo hi)) :=
    hh₂.1.congr (ae_of_all _ (heq F₂ V₂))
  have h₁e : (∫ r, T F₁ V₁ r ∂volume.restrict (Icc lo hi)) =
      -η lo * ∫ x, f₁ x * ψ x ∂riemannianVolumeMeasure I M (g lo) :=
    (integral_congr_ae (ae_of_all _ (heq F₁ V₁))).symm.trans hh₁.2
  have h₂e : (∫ r, T F₂ V₂ r ∂volume.restrict (Icc lo hi)) =
      -η lo * ∫ x, f₂ x * ψ x ∂riemannianVolumeMeasure I M (g lo) :=
    (integral_congr_ae (ae_of_all _ (heq F₂ V₂))).symm.trans hh₂.2
  have ha : (fun r => deriv η r * (∫ x, scalarH1ToL2 g₀ ((V₁ - V₂) r) x * ψ x ∂μ r) +
      η r * ((∫ x, (F₁ - F₂) r x * ψ x ∂μ r) - e (pt r) ((V₁ - V₂) r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ ((V₁ - V₂) r) x * ψ x ∂μ r))
      =ᵐ[volume.restrict (Icc lo hi)] fun r => T F₁ V₁ r - T F₂ V₂ r := by
    filter_upwards [Lp.coeFn_sub V₁ V₂, Lp.coeFn_sub F₁ F₂] with r hr hf
    rw [heq]
    dsimp only [T]
    rw [hr, hf]
    simp only [Pi.sub_apply, map_sub, sub_apply]
    ring
  refine ⟨(h₁i.sub h₂i).congr ha.symm, ?_⟩
  rw [integral_congr_ae ha, integral_sub h₁i h₂i, h₁e, h₂e]
  have hp := hpair ⟨lo, left_mem_Icc.mpr hlt.le⟩
  simp only at hp
  rw [hp f₁, hp f₂, hp (f₁ - f₂)]
  simp only [map_sub, sub_apply]
  ring

/-- Ordered original data and forcing give physical order on one time-conull set,
under a bounded positive violation and actual finite-energy proper exhaustion. -/
theorem scalarWeakBoundaryComparison
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hScalar : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (ell : M → ℝ) (hEll : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hEllPos : ∀ x, 1 ≤ ell x) (hProper : IsProperMap ell)
    (hEllEnergy : Integrable
      (fun x => g₀.inner x (gradFun g₀ ell x) (gradFun g₀ ell x))
      (riemannianVolumeMeasure I M g₀)) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let WeakBoundary := fun (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν) =>
    ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
        Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
        (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
          -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)
  ∀ (f₁ f₂ : L) (F₁ F₂ : Lp L 2 ν) (V₁ V₂ : Lp X 2 ν),
    WeakBoundary f₁ F₁ V₁ → WeakBoundary f₂ F₂ V₂ →
    (∀ᵐ x ∂μ₀, f₁ x ≤ f₂ x) →
    (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, F₁ r x ≤ F₂ r x) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀,
      max (scalarH1ToL2 g₀ (V₁ r) x - scalarH1ToL2 g₀ (V₂ r) x) 0 ≤ B) →
    ∀ᵐ r ∂ν,
      scalarH1NegPart g₀ ((V₂ - V₁) r) = 0 ∧
      (∀ᵐ x ∂μ₀, scalarH1ToL2 g₀ (V₁ r) x ≤ scalarH1ToL2 g₀ (V₂ r) x) ∧
      (∀ᵐ x ∂μ r, scalarH1ToL2 g₀ (V₁ r) x ≤ scalarH1ToL2 g₀ (V₂ r) x)
 := by
  dsimp only
  intro f₁ f₂ F₁ F₂ V₁ V₂ h₁ h₂ hf hF hbound
  obtain ⟨B, hB, hVB⟩ := hbound
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  have hw := weakBoundary_sub_data g₀ hg hlt hKD hb hpde f₂ f₁ F₂ F₁ V₂ V₁ h₂ h₁
  have hfi : ∀ᵐ x ∂μ₀, 0 ≤ (f₂ - f₁) x := by
    filter_upwards [hf, Lp.coeFn_sub f₂ f₁] with x hx hs
    rw [hs]
    exact sub_nonneg.mpr hx
  have hFs : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, 0 ≤ (F₂ - F₁) r x := by
    filter_upwards [hF, Lp.coeFn_sub F₂ F₁] with r hr hs
    rw [hs]
    simp only [Pi.sub_apply]
    filter_upwards [hr, Lp.coeFn_sub (F₂ r) (F₁ r)] with x hx hxs
    rw [hxs]
    exact sub_nonneg.mpr hx
  have hVs : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀,
      max (-scalarH1ToL2 g₀ ((V₂ - V₁) r) x) 0 ≤ B := by
    filter_upwards [hVB, Lp.coeFn_sub V₂ V₁] with r hr hs
    rw [hs]
    simp only [Pi.sub_apply, map_sub]
    filter_upwards [hr, Lp.coeFn_sub (scalarH1ToL2 g₀ (V₂ r))
      (scalarH1ToL2 g₀ (V₁ r))] with x hx hxs
    rw [hxs]
    simpa only [Pi.sub_apply, neg_sub] using hx
  have hz := weakBoundary_neg_zero g₀ hg hlt hKD hb hpde κ hκ hScalar
    ell hEll hEllPos hProper hEllEnergy (f₂ - f₁) (F₂ - F₁) (V₂ - V₁)
    hw hfi hFs hB hVs
  filter_upwards [hz, Lp.coeFn_sub V₂ V₁] with r hr hs
  have hn := nonneg_of_negPart_zero g₀ ((V₂ - V₁) r) hr
  rw [hs] at hn
  simp only [Pi.sub_apply, map_sub] at hn
  have hle : ∀ᵐ x ∂μ₀, scalarH1ToL2 g₀ (V₁ r) x ≤ scalarH1ToL2 g₀ (V₂ r) x := by
    filter_upwards [hn, Lp.coeFn_sub (scalarH1ToL2 g₀ (V₂ r))
      (scalarH1ToL2 g₀ (V₁ r))] with x hx hxs
    rw [hxs] at hx
    exact sub_nonneg.mp hx
  exact ⟨hr, hle, (volume_ac g₀ (g (projIcc lo hi hlt.le r))).ae_le hle⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
