/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Analysis.L2ApproximateIdentity
public import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-! The weak equation is tested against genuine smooth compact scalar tests.
No individual weak derivative of the input is supplied. -/
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal NNReal Topology ContDiff Convolution
namespace Smoothability.FirstOrderGraphMollification
open L2ApproximateIdentity FirstOrderKernelMoment FirstOrderCancellationL2 KernelL2Operator
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (μ : Measure E) [IsAddHaarMeasure μ] [IsNegInvariant μ] [Fintype ι]

/-- The actual classical finite-direction first-order expression. -/
@[expose] def firstOrder (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) (u : E → V) (x : E) : W :=
  (∑ j, a j x (fderiv ℝ u x (v j))) + b x (u x)

/-- A scalar-test vector-valued distribution equation. Each derivative falls
on the actual test or coefficient; no derivative of u is mentioned. -/
@[expose] def WeakEquation (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) (u : E → V) (f : E → W) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • f x ∂μ) =
      -(∑ j, ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ) -
        (∑ j, ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) +
          ∫ x, φ x • b x (u x) ∂μ

omit [IsNegInvariant μ] in
/-- Compact continuous operator coefficients multiply actual L2 inputs to
honest Bochner-integrable functions. -/
theorem integrable_compact_clm_apply {k : E → V →L[ℝ] W}
    (hk : Continuous k) (hc : HasCompactSupport k) {u : E → V} (hu : MemLp u 2 μ) :
    Integrable (fun x => k x (u x)) μ := by
  have hm : Integrable (fun x => ‖k x‖ * ‖u x‖) μ := by
    simpa only [smul_eq_mul] using
      (hu.norm.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        hk.norm hc.norm
  apply hm.mono'
    ((ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂
      hu.aestronglyMeasurable hk.aestronglyMeasurable)
  exact Eventually.of_forall fun x => (k x).le_opNorm (u x)

omit [IsNegInvariant μ] in
/-- Every scalar-weighted coefficient summand used below is integrable. -/
theorem integrable_scalar_coefficient {φ : E → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {a : E → V →L[ℝ] W} (ha : Continuous a)
    {u : E → V} (hu : MemLp u 2 μ) : Integrable (fun x => φ x • a x (u x)) μ := by
  change Integrable (fun x => (φ x • a x) (u x)) μ
  exact integrable_compact_clm_apply μ (hφ.smul ha) hc.smul_right hu

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The translated scalar test has the necessary minus derivative sign. -/
theorem fderiv_translated_kernel {κ : E → ℝ} (hκ : Differentiable ℝ κ) (x y v : E) :
    fderiv ℝ (fun z => κ (x - z)) y v = -fderiv ℝ κ (x - y) v := by
  have h := (hκ (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  have hv := congrArg (fun T : E →L[ℝ] ℝ => T v) h.fderiv
  simpa only [ContinuousLinearMap.comp_apply, _root_.sub_apply, zero_apply,
    ContinuousLinearMap.id_apply, zero_sub, map_neg, _root_.neg_apply, Function.comp_def] using hv

omit [IsNegInvariant μ] in
/-- The classical derivative of the genuine mollified L2 representative. -/
theorem fderiv_mollify {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {ε : ℝ} (hε : 0 < ε)
    {u : E → V} (hu : MemLp u 2 μ) (x v : E) :
    fderiv ℝ (mollify μ ρ ε u) x v =
      ∫ y, fderiv ℝ (dilateKernel ρ ε) (x - y) v • u y ∂μ := by
  let κ := dilateKernel ρ ε
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip
  have he : MeasureTheory.convolution u κ L μ = mollify μ ρ ε u := by
    funext y
    simp only [MeasureTheory.convolution_def, L, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, mollify, κ]
  have hd := HasCompactSupport.fderiv_convolution_right_apply
    (μ := μ) (f := u) (g := κ) L (hasCompactSupport_dilateKernel hc hε)
    (hu.locallyIntegrable (by norm_num)) ((contDiff_dilateKernel hρ ε).of_le (by simp)) x v
  rw [he] at hd
  simpa only [MeasureTheory.convolution_def, L, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply, κ] using hd



omit [IsNegInvariant μ] [Fintype ι] in
/-- Every summand in the distributional test equation is separately integrable
for actual L2 u and f and actual smooth compact tests. -/
theorem weak_test_integrable
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {b : E → V →L[ℝ] W} (hb : Continuous b) (v : ι → E)
    {u : E → V} (hu : MemLp u 2 μ) {f : E → W} (hf : MemLp f 2 μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x • f x) μ ∧
    (∀ j, Integrable (fun x => fderiv ℝ φ x (v j) • a j x (u x)) μ) ∧
    (∀ j, Integrable (fun x => φ x • (fderiv ℝ (a j) x (v j)) (u x)) μ) ∧
    Integrable (fun x => φ x • b x (u x)) μ := by
  refine ⟨(hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hc, ?_, ?_, integrable_scalar_coefficient μ hφ.continuous hc hb hu⟩
  · intro j
    exact integrable_scalar_coefficient μ
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ (v j)) (ha j).continuous hu
  · intro j
    exact integrable_scalar_coefficient μ hφ.continuous hc
      (((ha j).continuous_fderiv (by norm_num)).clm_apply continuous_const) hu

variable [CompleteSpace V] [CompleteSpace W]
omit [IsNegInvariant μ] in
/-- The genuine distributional convolution identity. Both first-order signs
are positive, and every integral subtraction is justified separately. -/
theorem firstOrder_mollify_sub_mollify
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {b : E → V →L[ℝ] W} (hb : Continuous b) (v : ι → E)
    {u : E → V} (hu : MemLp u 2 μ) {f : E → W}
    (hw : WeakEquation μ a b v u f)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    firstOrder a b v (mollify μ ρ ε u) x - mollify μ ρ ε f x =
      (∑ j, twoTerm μ (a j) ρ ε (v j) u x) +
        ∫ y, coefficientKernel b ρ ε (x, y) (u y) ∂μ := by
  let κ := dilateKernel ρ ε
  have hκ : ContDiff ℝ ∞ κ := contDiff_dilateKernel hρ ε
  have hκc : HasCompactSupport κ := hasCompactSupport_dilateKernel hc hε
  let φ : E → ℝ := fun y => κ (x - y)
  have hφ : ContDiff ℝ ∞ φ := hκ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hκc.comp_homeomorph (Homeomorph.subLeft x)
  have hD (j : ι) : Continuous (fun y => fderiv ℝ κ (x - y) (v j)) :=
    (((hκ.continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const)
  have hDc (j : ι) : HasCompactSupport (fun y => fderiv ℝ κ (x - y) (v j)) :=
    (hκc.fderiv_apply ℝ (v j)).comp_homeomorph (Homeomorph.subLeft x)
  have hiD (j : ι) : Integrable (fun y => fderiv ℝ κ (x - y) (v j) • u y) μ :=
    (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (hD j) (hDc j)
  have hiK : Integrable (fun y => κ (x - y) • u y) μ :=
    (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc
  have hiDx (j : ι) : Integrable
      (fun y => fderiv ℝ κ (x - y) (v j) • a j x (u y)) μ :=
    integrable_scalar_coefficient μ (hD j) (hDc j) continuous_const hu
  have hiDy (j : ι) : Integrable
      (fun y => fderiv ℝ κ (x - y) (v j) • a j y (u y)) μ :=
    integrable_scalar_coefficient μ (hD j) (hDc j) (ha j).continuous hu
  have hiBx : Integrable (fun y => κ (x - y) • b x (u y)) μ :=
    integrable_scalar_coefficient μ hφ.continuous hφc continuous_const hu
  have hiBy : Integrable (fun y => κ (x - y) • b y (u y)) μ :=
    integrable_scalar_coefficient μ hφ.continuous hφc hb hu
  have ht := hw φ hφ hφc
  simp_rw [φ, fderiv_translated_kernel (hκ.differentiable (by simp)),
    neg_smul, integral_neg, Finset.sum_neg_distrib, neg_neg] at ht
  have hterm (j : ι) : twoTerm μ (a j) ρ ε (v j) u x =
      a j x (fderiv ℝ (mollify μ ρ ε u) x (v j)) -
        (∫ y, fderiv ℝ κ (x - y) (v j) • a j y (u y) ∂μ) +
        ∫ y, κ (x - y) • (fderiv ℝ (a j) y (v j)) (u y) ∂μ := by
    rw [fderiv_mollify μ hρ hc hε hu]
    rw [← (a j x).integral_comp_comm (hiD j)]
    simp_rw [map_smul]
    rw [← integral_sub (hiDx j) (hiDy j)]
    apply congrArg (fun z => z + ∫ y, κ (x - y) • (fderiv ℝ (a j) y (v j)) (u y) ∂μ)
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [coefficientDerivativeKernel, _root_.smul_apply, _root_.sub_apply, smul_sub, κ]
  have hzeroth : (∫ y, coefficientKernel b ρ ε (x, y) (u y) ∂μ) =
      b x (mollify μ ρ ε u x) - ∫ y, κ (x - y) • b y (u y) ∂μ := by
    change _ = b x (∫ y, κ (x - y) • u y ∂μ) - _
    rw [← (b x).integral_comp_comm hiK]
    simp_rw [map_smul]
    rw [← integral_sub hiBx hiBy]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [coefficientKernel, _root_.smul_apply, _root_.sub_apply, smul_sub, κ]
  simp_rw [hterm]
  rw [hzeroth]
  change (∑ j, a j x (fderiv ℝ (mollify μ ρ ε u) x (v j))) +
    b x (mollify μ ρ ε u x) - (∫ y, κ (x - y) • f y ∂μ) = _
  rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel



/-- The actual classical image of every positive-radius mollification is an
honest L2 function, on the same ordinary Haar measure. -/
theorem memLp_firstOrder_mollify
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {C : ι → ℝ≥0} (hLip : ∀ j, LipschitzWith (C j) (a j))
    {b : E → V →L[ℝ] W} {Cb : ℝ≥0} (hb : LipschitzWith Cb b) (v : ι → E)
    {u : E → V} (hu : MemLp u 2 μ) {f : E → W} (hf : MemLp f 2 μ)
    (hw : WeakEquation μ a b v u f)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1)
    {ε : ℝ} (hε : 0 < ε) : MemLp (firstOrder a b v (mollify μ ρ ε u)) 2 μ := by
  have hterm (j : ι) : MemLp (twoTerm μ (a j) ρ ε (v j) u) 2 μ := by
    obtain ⟨_, T, _, he, _⟩ := exists_twoTerm_family_tendsto_zero μ
      (hρ.of_le (by simp)) hc (ha j) (hLip j) (v j)
    exact (memLp_congr_ae (he ε hε u hu)).mp (Lp.memLp (T ε (hu.toLp u)))
  obtain ⟨_, hzero⟩ := exists_coefficient_kernel_linear_radius_bound μ hρ.continuous hc hb
  have htotal := ((memLp_finsetSum Finset.univ (fun j _ => hterm j)).add
    (hzero ε hε u hu).2.1).add (scalar_kernel_bound μ hρ.continuous hc hn hm hε f hf).2.1
  convert htotal using 1
  funext x
  have hx := firstOrder_mollify_sub_mollify μ ha hb.continuous v hu hw hρ hc hε x
  exact (sub_eq_iff_eq_add).mp hx

/-- Genuine Euclidean first-order graph approximation: the mollified input
and its actual classical first-order image both converge in L2. -/
theorem tendsto_firstOrder_mollify_sub
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {C : ι → ℝ≥0} (hLip : ∀ j, LipschitzWith (C j) (a j))
    {b : E → V →L[ℝ] W} {Cb : ℝ≥0} (hb : LipschitzWith Cb b) (v : ι → E)
    {u : E → V} (hu : MemLp u 2 μ) {f : E → W} (hf : MemLp f 2 μ)
    (hw : WeakEquation μ a b v u f)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b v (mollify μ ρ ε u) - f) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hterm (j : ι) := tendsto_twoTerm_eLpNorm_zero μ
    (hρ.of_le (by simp)) hc (ha j) (hLip j) (v j) u hu
  have hsum : Tendsto (fun ε : ℝ => ∑ j, eLpNorm (twoTerm μ (a j) ρ ε (v j) u) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hzero := tendsto_coefficient_kernel_eLpNorm_zero μ hρ.continuous hc hb u hu
  have happ := tendsto_mollify_sub_eLpNorm μ hρ hc hn hm f hf
  have hall := (hsum.add hzero).add happ
  simp only [add_zero] at hall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall
    (Eventually.of_forall fun ε => zero_le)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have he : firstOrder a b v (mollify μ ρ ε u) - f =
      (fun x => ∑ j, twoTerm μ (a j) ρ ε (v j) u x) +
      (fun x => ∫ y, coefficientKernel b ρ ε (x, y) (u y) ∂μ) +
      (mollify μ ρ ε f - f) := by
    funext x
    have hx := firstOrder_mollify_sub_mollify μ ha hb.continuous v hu hw hρ hc hε x
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [← hx]
    abel
  rw [he]
  let A : E → W := fun x => ∑ j, twoTerm μ (a j) ρ ε (v j) u x
  let B : E → W := fun x => ∫ y, coefficientKernel b ρ ε (x, y) (u y) ∂μ
  let D : E → W := mollify μ ρ ε f - f
  have hA : eLpNorm A 2 μ ≤ ∑ j, eLpNorm (twoTerm μ (a j) ρ ε (v j) u) 2 μ :=
    by
      have hAeq : A = ∑ j, twoTerm μ (a j) ρ ε (v j) u := by
        funext x
        simp only [A, Finset.sum_apply]
      rw [hAeq]
      exact eLpNorm_sum_le (by norm_num)
  have hAB : eLpNorm (A+B) 2 μ ≤ eLpNorm A 2 μ + eLpNorm B 2 μ :=
    eLpNorm_add_le (by norm_num)
  have hABD : eLpNorm (A+B+D) 2 μ ≤ eLpNorm (A+B) 2 μ + eLpNorm D 2 μ :=
    eLpNorm_add_le (by norm_num)
  exact hABD.trans ((add_le_add hAB le_rfl).trans
    (add_le_add (add_le_add hA le_rfl) le_rfl))

/-- Compact smooth coefficient fields supply their global Lipschitz constants;
no quantitative coefficient bound is assumed by this graph endpoint. -/
theorem tendsto_graph_mollify_of_compact_coefficients
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (v : ι → E)
    {u : E → V} (hu : MemLp u 2 μ) {f : E → W} (hf : MemLp f 2 μ)
    (hw : WeakEquation μ a b v u f)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify μ ρ ε u - u) 2 μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b v (mollify μ ρ ε u) - f) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
  choose C hC using fun j => (ha j).lipschitzWith_of_hasCompactSupport (hac j) (by simp)
  obtain ⟨Cb, hCb⟩ := hb.lipschitzWith_of_hasCompactSupport hbc (by simp)
  exact ⟨tendsto_mollify_sub_eLpNorm μ hρ hc hn hm u hu,
    tendsto_firstOrder_mollify_sub μ (fun j => (ha j).of_le (by simp)) hC hCb v hu hf hw
      hρ hc hn hm⟩

end Smoothability.FirstOrderGraphMollification
