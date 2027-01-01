/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarContinuousEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassZero

/-! # Uniqueness of the actual reversed scalar mass trace -/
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

private lemma curvature_integral_lower_bound
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (φ f : Y → ℝ) (k : ℝ)
    (hi : Integrable (fun x => f x * f x) μ)
    (hr : Integrable (fun x => φ x * (f x * f x)) μ)
    (hb : ∀ x, -k ≤ φ x) :
    -k * (∫ x, f x * f x ∂μ) ≤ ∫ x, φ x * (f x * f x) ∂μ := by
  have hh := integral_mono (hi.const_mul (-k)) hr
    (fun x => mul_le_mul_of_nonneg_right (hb x) (mul_self_nonneg (f x)))
  rwa [integral_const_mul] at hh

private lemma mass_trace_unique
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T N C B K : ℝ} (hT : 0 < T) (j : X →L[ℝ] L) (hj : DenseRange j)
    (m f : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ a b, Continuous (fun t => R t a b))
    (hN : 0 ≤ N) (hRb : ∀ t, ‖R t‖ ≤ N)
    (hsym : ∀ t a b, J t a b = J t b a)
    (hd : ∀ (a b : L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    (hC : 0 < C) (hco : ∀ t a, C * ‖a‖ ^ 2 ≤ J t a a)
    (hB : 0 ≤ B)
    (hLip : ∀ s t : Icc (0 : ℝ) T, ‖J t - J s‖ ≤ B * |(t : ℝ) - s|)
    (hK : 0 ≤ K) (hsame : ∀ t a b, J t (j a) (j b) = m t a b)
    (hrate : ∀ t a, 2 * f t a a - R t (j a) (j a) ≤ K * J t (j a) (j a))
    (W₁ W₂ : timeL2 X T) (p₁ p₂ : timeH1 (X →L[ℝ] ℝ) T)
    (hp₁ : p₁.toFun =ᵐ[timeMeasure T] fun t => m (projIcc 0 T hT.le t) (W₁ t))
    (hp₂ : p₂.toFun =ᵐ[timeMeasure T] fun t => m (projIcc 0 T hT.le t) (W₂ t))
    (hd₁ : p₁.deriv =ᵐ[timeMeasure T] fun t => f (projIcc 0 T hT.le t) (W₁ t))
    (hd₂ : p₂.deriv =ᵐ[timeMeasure T] fun t => f (projIcc 0 T hT.le t) (W₂ t))
    (hinit : p₁.initial = p₂.initial)
    (v₁ v₂ : Icc (0 : ℝ) T → L) (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (hm₁ : ∀ t z, J t (v₁ t) (j z) = p₁.toFun t z)
    (hm₂ : ∀ t z, J t (v₂ t) (j z) = p₂.toFun t z) : v₁ = v₂ := by
  let pt := projIcc 0 T hT.le
  let W := W₁ - W₂
  let p := p₁ + (-1 : ℝ) • p₂
  have hpf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      p.toFun t = p₁.toFun t - p₂.toFun t := by
    dsimp only [p]
    rw [timeH1.toFun_add _ _ ht, timeH1.toFun_smul _ _ ht, neg_one_smul, sub_eq_add_neg]
  have hmass : p.toFun =ᵐ[timeMeasure T] (fun t => (J (pt t) (j (W t))).comp j) := by
    filter_upwards [hp₁, hp₂, Lp.coeFn_sub W₁ W₂, ae_restrict_mem measurableSet_Icc]
      with t h₁ h₂ hW ht
    rw [hpf t ht, h₁, h₂]
    change m (pt t) (W₁ t) - m (pt t) (W₂ t) = (J (pt t) (j (W t))).comp j
    have hw : W t = W₁ t - W₂ t := hW
    rw [hw, ← map_sub]
    ext z
    exact (hsame _ _ z).symm
  have hder : p.deriv =ᵐ[timeMeasure T] (fun t => f (pt t) (W t)) := by
    have hdp : p.deriv = p₁.deriv - p₂.deriv := by
      dsimp only [p]
      rw [timeH1.deriv_add, timeH1.deriv_smul, neg_one_smul, sub_eq_add_neg]
    rw [hdp]
    filter_upwards [hd₁, hd₂, Lp.coeFn_sub p₁.deriv p₂.deriv, Lp.coeFn_sub W₁ W₂]
      with t h₁ h₂ hp hW
    rw [hp, Pi.sub_apply, h₁, h₂]
    change _ = f (pt t) ((W₁ - W₂) t)
    rw [hW, Pi.sub_apply, map_sub]
  have hp0 : p.toFun 0 = 0 := by
    rw [hpf 0 ⟨le_rfl, hT.le⟩, p₁.toFun_zero, p₂.toFun_zero, hinit, sub_self]
  have hQ : ∀ᵐ t ∂timeMeasure T,
      2 * p.deriv t (W t) - R (pt t) (j (W t)) (j (W t)) ≤
        K * J (pt t) (j (W t)) (j (W t)) := by
    filter_upwards [hder] with t ht
    rw [ht]
    exact hrate (pt t) (W t)
  have hvm (t : Icc (0 : ℝ) T) (z : X) :
      J t ((v₁ - v₂) t) (j z) = p.toFun t z := by
    rw [hpf t t.property]
    simp only [Pi.sub_apply, map_sub, sub_apply, hm₁, hm₂]
  have hz := moving_mass_zero_of_energy_inequality hT j hj J R hJ hR hN hRb hsym hd
    hC hco hB hLip hK W p hmass hp0 hQ (v₁ - v₂) (hv₁.sub hv₂) hvm
  exact sub_eq_zero.mp hz

private lemma nonpositive_energy_rate (d k a r : ℝ) (hd : 0 ≤ d) (hr : -k * a ≤ r) :
    2 * (-d) - r ≤ k * a := by
  linarith

/-- The actual scalar mass-dual evolution determines its physical trajectory uniquely. -/
theorem native_reversed_scalar_mass_trace_unique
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
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
    ∀ (W₁ W₂ : timeL2 (TensorH1Compl q 0 0) T)
      (p₁ p₂ : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T),
      p₁.toFun =ᵐ[ν] (fun t => m (pt t) (W₁ t)) →
      p₂.toFun =ᵐ[ν] (fun t => m (pt t) (W₂ t)) →
      p₁.deriv =ᵐ[ν] (fun t => -e (pt t) (W₁ t)) →
      p₂.deriv =ᵐ[ν] (fun t => -e (pt t) (W₂ t)) →
      p₁.initial = p₂.initial →
      ∀ (v₁ v₂ : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        Continuous v₁ → Continuous v₂ →
        (∀ t z, J t (v₁ t) (j z) = p₁.toFun t z) →
        (∀ t z, J t (v₂ t) (j z) = p₂.toFun t z) → v₁ = v₂ := by
  intro q g ν pt m e j J W₁ W₂ p₁ p₂ hp₁ hp₂ hd₁ hd₂ hinit v₁ v₂ hv₁ hv₂ hm₁ hm₂
  obtain ⟨R, hRval, hsame, hRc, _hFTC, hderiv, L, hL, hbd, hLip⟩ :=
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
  have hRcont (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      Continuous (fun t => R t a b) :=
    hRc.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (a, b))))
  have hRb (t : Icc (0 : ℝ) T) : ‖R t‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hL)
    intro a b
    exact (hbd t a b).2.1
  have hC : 0 < C := zero_lt_one.trans_le (hb 0 ⟨le_rfl, hT.le⟩).1
  have hco : ∀ t a, (Real.sqrt (C ^ Module.finrank ℝ E))⁻¹ * ‖a‖ ^ 2 ≤ J t a a :=
    scalar_mass_coercivity q g hb
  have hr (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 0 0) :
      2 * ((-e t) a a) - R t (j a) (j a) ≤ KS * J t (j a) (j a) := by
    have hlower := curvature_integral_lower_bound (riemannianVolumeMeasure I M (g t))
      (metricScalarAt (g t)) (j a) KS
      (scalarL2MetricFamilyMass_pair q g hb t (j a) (j a)).1
      (hRval t (j a) (j a)).1
      (fun x => (abs_le.mp (hSc t t.property x)).1)
    rw [← (scalarL2MetricFamilyMass_pair q g hb t (j a) (j a)).2,
      ← (hRval t (j a) (j a)).2] at hlower
    exact nonpositive_energy_rate (e t a a) KS (J t (j a) (j a)) (R t (j a) (j a))
      (scalarMetricFamilyForms_norm q g hb t a).2.1 hlower
  exact mass_trace_unique hT j (scalarH1ToL2_denseRange q) m (fun t => -e t) J R
    hJ hRcont (zero_le_one.trans hL) hRb hsym hderiv
    (inv_pos.2 (Real.sqrt_pos.2 (pow_pos hC _))) hco (zero_le_one.trans hL) hLip
    hKS hsame hr W₁ W₂ p₁ p₂ hp₁ hp₂ hd₁ hd₂ hinit v₁ v₂ hv₁ hv₂ hm₁ hm₂

end DifferentialGeometry.PDE.RicciFlow
