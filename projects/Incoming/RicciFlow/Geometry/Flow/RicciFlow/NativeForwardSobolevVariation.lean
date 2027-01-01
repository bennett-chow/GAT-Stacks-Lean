/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardFormVariation
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinDualTime
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEnergyLimit

/-! # First variation of the moving Dirichlet form on the full minimal space -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Difference estimates and physical derivative for arbitrary fixed Sobolev
lifts. The constants refer to the original slab evolution. -/
def nativeForwardFixedVariation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT) : Prop :=
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let e := scalarMetricFamilyEnergy q g hb
  let pt := projIcc 0 T hT.le
  let L := Real.sqrt (F.metricConstant ^ Module.finrank ℝ E) * F.metricConstant
  let K := 3 * F.curvatureConstant
  ∀ a : TensorH1Compl q 0 0, ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
    (∀ r ∈ Icc (0 : ℝ) T,
      |e (pt r) a a - e (pt t) a a| ≤ K * L * ‖a‖ ^ 2 * |r - t|) ∧
      let μ := riemannianVolumeMeasure I M (g t)
      let H := scalarGlobalGradient (g t) (scalarH1MetricEquiv q (g t) (hb t ht) a)
      let W := fun x => 2 * ricciTensor (g t) x (H x) (H x) -
        metricScalarAt (g t) x * (g t).inner x (H x) (H x)
      Integrable W μ ∧
      HasDerivWithinAt (fun r => e (pt r) a a) (∫ x, W x ∂μ) (Icc 0 T) t ∧
      |∫ x, W x ∂μ| ≤ K * e (pt t) a a

/-- The physical derivative is obtained for the entire fixed Sobolev space. -/
def nativeForwardSobolevVariationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ F : NativeSlabEvolution (c := c) S hT, nativeForwardFixedVariation S hT F

section Hilbert
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {e : ℝ → X →L[ℝ] X →L[ℝ] ℝ} {T C : ℝ}

private lemma form_limit (A : X →L[ℝ] X →L[ℝ] ℝ) {v : ℕ → X} {a : X}
    (h : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun n => A (v n) (v n)) atTop (𝓝 (A a a)) :=
  ((A.continuous.clm_apply continuous_id).tendsto a).comp h

private lemma form_lipschitz {U : Set X} (hd : Dense U)
    (hv : ∀ a ∈ U, ∀ t ∈ Icc 0 T, ∃ d, HasDerivWithinAt (fun r => e r a a) d
      (Icc 0 T) t ∧ |d| ≤ C * ‖a‖ ^ 2)
    (a : X) (t : ℝ) (ht : t ∈ Icc 0 T) (r : ℝ) (hr : r ∈ Icc 0 T) :
    |e r a a - e t a a| ≤ C * ‖a‖ ^ 2 * |r - t| := by
  obtain ⟨v, hU, h⟩ := mem_closure_iff_seq_limit.mp (hd a)
  refine le_of_tendsto_of_tendsto' ((form_limit (e r) h).sub (form_limit (e t) h)).abs
    (((h.norm.pow 2).const_mul C).mul_const |r - t|) ?_
  intro n
  choose! d h₁ h₂ using hv (v n) (hU n)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      h₁ (fun x hx => by rw [Real.norm_eq_abs]; exact h₂ x hx) ht hr

open private abs_bilin_le_of_quadratic bilin_difference_bound from
  RicciFlow.Analysis.Sobolev.ScalarMetricFamilyForms in
private lemma form_slope_bound
    (hs : ∀ r x y, e r x y = e r y x)
    {r t : ℝ} (hne : r ≠ t)
    (hl : ∀ a, |e r a a - e t a a| ≤ C * ‖a‖ ^ 2 * |r - t|) (a b : X) :
    |slope (fun s => e s a a) t r - slope (fun s => e s b b) t r| ≤
      C * ‖a - b‖ * ‖a‖ + C * ‖b‖ * ‖a - b‖ := by
  let B := (r - t)⁻¹ • (e r - e t)
  have hb (x y : X) : B x y = B y x := by
    simp only [B, smul_apply, sub_apply, hs r x y, hs t x y]
  have hq (x : X) : B x x = slope (fun s => e s x x) t r := by
    simp only [slope_def_field, B, smul_apply, sub_apply, smul_eq_mul, div_eq_inv_mul]
  have hm (x y : X) : |B x y| ≤ C * ‖x‖ * ‖y‖ := by
    apply abs_bilin_le_of_quadratic B.toLinearMap₁₂ hb ?_ x y
    intro v
    change |B v v| ≤ _
    rw [hq, slope_def_field, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr (hl v)
  rw [← hq, ← hq]
  exact bilin_difference_bound B hm a a b b

private lemma form_derivative_limit (hs : ∀ r x y, e r x y = e r y x)
    {t : ℝ} (hl : ∀ a r, r ∈ Icc 0 T → |e r a a - e t a a| ≤ C * ‖a‖ ^ 2 * |r - t|)
    {v : ℕ → X} {a : X} (ha : Tendsto v atTop (𝓝 a))
    {w : ℕ → ℝ} {z : ℝ} (hz : Tendsto w atTop (𝓝 z))
    (hd : ∀ n, HasDerivWithinAt (fun r => e r (v n) (v n)) (w n) (Icc 0 T) t) :
    HasDerivWithinAt (fun r => e r a a) z (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have h₀ : Tendsto (fun n => ‖a - v n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).sub ha).norm
  have h₁ : Tendsto (fun n => C * ‖a - v n‖ * ‖a‖ + C * ‖v n‖ * ‖a - v n‖) atTop
      (𝓝 0) := by
    simpa using ((h₀.const_mul C).mul_const ‖a‖).add ((ha.norm.const_mul C).mul h₀)
  obtain ⟨n, hn, hn'⟩ := ((h₁.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).and
    (Metric.tendsto_nhds.mp hz (ε / 3) (by positivity))).exists
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp (hd n))
      (ε / 3) (by positivity)] with r hr h
  have he := (form_slope_bound hs (show r ≠ t from hr.2)
    (fun b => hl b r hr.1) a (v n)).trans_lt hn
  rw [← Real.dist_eq] at he
  exact lt_of_le_of_lt (dist_triangle4 _ (slope (fun s => e s (v n) (v n)) t r) (w n) _)
    (by linarith only [he, h, hn'])

end Hilbert

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private lemma quadratic_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (N : X → ℝ) (K : ℝ) (h : ∀ u v, |B u v| ≤ K * N u * N v)
    (v : ℕ → X) (a : X) (he : Tendsto (fun n => N (v n - a)) atTop (𝓝 0)) :
    Tendsto (fun n => B (v n) (v n)) atTop (𝓝 (B a a)) := by
  let d := fun n => v n - a
  have ht : Tendsto (fun n => B (d n) (d n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (h (d n) (d n)))
      (by simpa using (he.const_mul K).mul he)
  have hm : Tendsto (fun n => B (d n) a) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (h (d n) a))
      (by simpa using (he.const_mul K).mul_const (N a))
  have hlim := (ht.add (hm.const_mul 2)).add (tendsto_const_nhds (x := B a a))
  simp only [mul_zero, add_zero, zero_add] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  simp only [d, map_sub, sub_apply, hs a (v n)]
  ring

omit [SigmaCompactSpace M] in
private lemma curvature_limit (g : SmoothRiemannianMetric I M) {K : ℝ} (hk : 0 ≤ K)
    (hr : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (x : M) (v : ℕ → TangentSpace I x) (a : TangentSpace I x)
    (he : Tendsto (fun n => Real.sqrt (g.inner x (v n - a) (v n - a))) atTop (𝓝 0)) :
    Tendsto (fun n => g.inner x (v n) (v n)) atTop (𝓝 (g.inner x a a)) ∧
    Tendsto (fun n => 2 * ricciTensor g x (v n) (v n) -
      metricScalarAt g x * g.inner x (v n) (v n)) atTop
      (𝓝 (2 * ricciTensor g x a a - metricScalarAt g x * g.inner x a a)) := by
  let N := fun y => Real.sqrt (g.inner x y y)
  have h := quadratic_limit (g.inner x) (g.symm x) N 1 (fun u w => by
    rw [one_mul]
    exact g.abs_metric_inner_le_sqrt_metric_quadratic x _ _) v a he
  have h' := quadratic_limit (ricciTensor g x) (ricciTensor_symm g x) N K
    (abs_ricciTensor_le_of_quadratic g hk hr x) v a he
  exact ⟨h, (h'.const_mul 2).sub (h.const_mul _)⟩

open private signed_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEnergyLimit in
private lemma signed_rate_recovery (g : SmoothRiemannianMetric I M) {K : ℝ} (hk : 0 ≤ K)
    (hr : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (hs : ∀ x, |metricScalarAt g x| ≤ K)
    (a : TensorH1Compl g 0 0) (f : ℕ → M → ℝ) (hf : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (f n))
    (hc : ∀ n, HasCompactSupport (f n)) :
    let μ := riemannianVolumeMeasure I M g
    let U := fun n => gradFun g (f n)
    let H := scalarGlobalGradient g a
    let W := fun x (w : TangentSpace I x) =>
      2 * ricciTensor g x w w - metricScalarAt g x * g.inner x w w
    Tendsto (fun n => smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (f n) (hf n) (hc n)⟩) atTop (𝓝 a) →
    (∀ n, Integrable (fun x => W x (U n x)) μ) →
    Integrable (fun x => W x (H x)) μ ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => ∫ x, W x (U (σ n) x) ∂μ)
      atTop (𝓝 (∫ x, W x (H x) ∂μ)) := by
  intro μ U H W ha hi
  have hl := (scalarGlobalGradient_core_tendsto g a
    (fun n => ⟨SmoothCcTensor.ofScalar g (f n) (hf n) (hc n)⟩) ha).2.2.1
  let d := fun n x => Real.sqrt (g.inner x (U n x - H x) (U n x - H x))
  have hm : TendstoInMeasure μ d atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    simpa only [Pi.sub_def, sub_zero, SmoothCcTensor.scalar0_ofScalar] using hl
  obtain ⟨σ, hσ, he⟩ := hm.exists_seq_tendsto_ae
  have hp := he.mono (fun x hx => curvature_limit g hk hr x (fun n => U (σ n) x) (H x) hx)
  let G := fun n x => g.inner x (U n x) (U n x)
  have hG (n : ℕ) : Integrable (G n) μ := by
    let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    apply (normGradSqFun_continuous g (hf n)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hc n)
    intro x hx
    by_contra he'
    apply hx
    rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp he')]
    simp
  obtain ⟨hH, ha'⟩ := scalarMinimalEnergy_eq_integral_globalGradient g a a
  have ht : Tendsto (fun n => ∫ x, G (σ n) x ∂μ) atTop (𝓝 (∫ x, g.inner x (H x) (H x) ∂μ)) := by
    have ht' := form_limit (scalarMinimalEnergy g) (ha.comp hσ.tendsto_atTop)
    simpa only [Function.comp_apply, scalarMinimalEnergy_smoothToTensorH1Compl,
      SmoothCcTensor.scalar0_ofScalar, ha'] using ht'
  have ht' : Tendsto (fun n => ∫ x, 3 * K * G (σ n) x ∂μ) atTop
      (𝓝 (∫ x, 3 * K * g.inner x (H x) (H x) ∂μ)) := by
    simpa only [integral_const_mul] using ht.const_mul (3 * K)
  have hL := signed_limit (fun n => (hG (σ n)).const_mul (3 * K)) (hH.const_mul (3 * K))
    (hp.mono (fun x hx => hx.1.const_mul (3 * K))) ht' (fun n => hi (σ n))
    (hp.mono (fun x hx => hx.2)) (by
      intro n
      filter_upwards with x
      let y := U (σ n) x
      change |2 * ricciTensor g x y y - metricScalarAt g x * g.inner x y y| ≤
        3 * K * g.inner x y y
      refine (abs_sub _ _).trans ?_
      have hn := metric_inner_self_nonneg g x y
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hn]
      linarith only [hr x y, mul_le_mul_of_nonneg_right (hs x) hn])
  exact ⟨hL.1, σ, hσ, hL.2⟩

/-- The scalar minimal form varies at every fixed lift with the actual
signed curvature rate, without additional regularity of the lift. -/
theorem native_forward_sobolev_variation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardSobolevVariationContract S := by
  intro hS c T hT hKD F
  unfold nativeForwardFixedVariation
  intro q g hb e pt L K a t ht
  have hcore := native_forward_form_variation S hS c T hT hKD F
  have hk : 0 ≤ F.curvatureConstant := zero_le_one.trans F.curvatureConstant_ge_one
  have hp : 0 ≤ K := mul_nonneg (by norm_num) hk
  let A := fun r => e (pt r)
  have hl (b : TensorH1Compl q 0 0) (r : ℝ) (hr : r ∈ Icc 0 T) :
      |A r b b - A t b b| ≤ K * L * ‖b‖ ^ 2 * |r - t| := by
    refine form_lipschitz (e := A) (dense_scalar_lifts_tensorH1Compl q) ?_ b t ht r hr
    rintro _ ⟨f, hf, hc, rfl⟩ s hs
    let v := smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q f hf hc⟩
    obtain ⟨_, _, hd, hv⟩ := hcore f hf hc s hs
    refine ⟨_, hd, hv.trans ?_⟩
    have hn := scalarMetricFamilyForms_norm q g hb (pt s) v
    have hu : A s v v ≤ L * ‖v‖ ^ 2 := (le_add_of_nonneg_left hn.1).trans hn.2.2.2.1
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left hu hp
  refine ⟨hl a, ?_⟩
  intro μ H W
  obtain ⟨v, hv, ha⟩ := mem_closure_iff_seq_limit.mp (dense_scalar_lifts_tensorH1Compl q a)
  choose f hf hc he using hv
  let J := scalarH1MetricEquiv q (g t) (hb t ht)
  have hj : Tendsto (fun n => smoothToTensorH1Compl (g t) 0 0
      ⟨SmoothCcTensor.ofScalar (g t) (f n) (hf n) (hc n)⟩) atTop (𝓝 (J a)) := by
    refine ((J.continuous.tendsto a).comp ha).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, he n, J, scalarH1MetricEquiv_ofScalar]
  have hm : c - T + t ∈ Icc (c - T) c :=
    ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  have hv' n := hcore (f n) (hf n) (hc n) t ht
  obtain ⟨hi, σ, hσ, hw⟩ := signed_rate_recovery (g t) hk (F.ricciBound _ hm)
    (F.scalarBound _ hm) (J a) f hf hc hj (fun n => (hv' n).2.1)
  refine ⟨hi, ?_, ?_⟩
  · have hs (r : ℝ) (x y : TensorH1Compl q 0 0) : A r x y = A r y x :=
      (scalarMetricFamilyForms_symm q g hb (pt r) x y).2
    apply form_derivative_limit hs hl (ha.comp hσ.tendsto_atTop) hw
    intro n
    simp only [Function.comp_apply, he (σ n)]
    exact (hv' (σ n)).2.2.1
  · apply le_of_tendsto_of_tendsto' hw.abs
      ((form_limit (A t) (ha.comp hσ.tendsto_atTop)).const_mul K)
    intro n
    simp only [Function.comp_apply, he (σ n)]
    exact (hv' (σ n)).2.2.2

end DifferentialGeometry.PDE.RicciFlow
end
