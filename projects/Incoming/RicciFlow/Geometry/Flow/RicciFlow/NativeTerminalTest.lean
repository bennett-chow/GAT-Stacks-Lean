/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSourcePair
import RicciFlow.Analysis.Sobolev.CanonicalTerminalPairing
import RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource

/-! # Testing the physical terminal trace with a moving, noncompact differential -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- The fixed compact tests of the physical weak trace on the original open carriers. -/
def nativeLocalCovectorTrace (g : ℝ → SmoothRiemannianMetric I M)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c : ℝ)
    (X : ℝ → ∀ x : M, TangentSpace I x) (Z : ∀ x : M, TangentSpace I x) : Prop :=
  let : ∀ V : AdjointCarrier M, SigmaCompactSpace V.val := fun V =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  ∀ V : AdjointCarrier M,
    let μ := fun r => riemannianVolumeMeasure I V.val ((g r).restrictOpen V.val)
    ∀ β : Yuan.MovingSourceTrace.CovectorField I V.val, Pro.MovingMass.CovSmooth β →
      IsCompact (closure {x : V.val | β x ≠ 0}) →
      Tendsto (fun r => ∫ x : V.val, k r x * β x (X r x) ∂μ r)
        (𝓝[<] c) (𝓝 (∫ x : V.val, k c x * β x (Z x) ∂μ c))

/-- The constant moving pairing is identified by the terminal field at the same pole. -/
def nativeTerminalTestContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (a c C A : ℝ) (U : Set ℝ), a < c → 0 ≤ C → IsOpen U → U ⊆ D.regular → Icc a c ⊆ U →
  ∀ (k u : ℝ → C^∞⟮I, M; ℝ⟯) (X : ℝ → ∀ x : M, TangentSpace I x)
    (Z : ∀ x : M, TangentSpace I x),
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => k p.1 p.2) (U ×ˢ (univ : Set M)) →
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
  let g := S.family.metric
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  (∀ t ∈ Icc a c, (∀ x, 0 < k t x) ∧ (∫ x, k t x ∂μ t) = 1) →
  (∀ t ∈ Icc a c, ∀ x, normGradSqFun (g t) (u t) x ≤ C ^ 2) →
  (∀ t ∈ Ioo a c, @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
    (fun x => (⟨x, X t x⟩ : TangentBundle I M)) ∧ ∀ x, (g t).inner x (X t x) (X t x) ≤ 1) →
  @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
    (fun x => (⟨x, Z x⟩ : TangentBundle I M)) →
  (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
  nativeLocalCovectorTrace g k c X Z →
  (∀ t ∈ Ioo a c, (∫ x, k t x * (g t).inner x (X t x) (gradFun (g t) (u t) x) ∂μ t) = A) →
  let B := fun x => k c x * (g c).inner x (Z x) (gradFun (g c) (u c) x)
  Integrable B (μ c) ∧ (∫ x, B x ∂μ c) = A

open DifferentialGeometry.Analysis
open private compact_product from RicciFlow.Geometry.Flow.RicciFlow.NativeVectorGreen
open private compact_section_chart from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private measurable_pairing from RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource

private def unitTestMeas (Z : ∀ x : M, TangentSpace I x) : Prop :=
  @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
    (fun x => (⟨x, Z x⟩ : TangentBundle I M))

private def testValue (g : SmoothRiemannianMetric I M) (k u : C^∞⟮I, M; ℝ⟯)
    (Z : ∀ x : M, TangentSpace I x) : M → ℝ :=
  fun x => k x * g.inner x (Z x) (gradFun g u x)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma value_meas (g : SmoothRiemannianMetric I M) (k u : C^∞⟮I, M; ℝ⟯)
    (Z : ∀ x : M, TangentSpace I x) (hz : unitTestMeas Z) :
    Measurable (testValue g k u Z) :=
  k.contMDiff.continuous.measurable.mul (measurable_pairing g Z hz (gradG g u))

private lemma covector_carrier (q : SmoothRiemannianMetric I M)
    (u χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    ∃ (V : AdjointCarrier M) (β : Yuan.MovingSourceTrace.CovectorField I V.val),
      Pro.MovingMass.CovSmooth β ∧ IsCompact (closure {x : V.val | β x ≠ 0}) ∧
      (∀ x : V.val, ∀ v, β x v = χ x * q.inner x v (gradFun q u x)) ∧
      ∀ x ∉ V.val, χ x • gradFun q u x = 0 := by
  obtain ⟨A, ha⟩ := compact_product χ hs (gradG q u)
  obtain ⟨V, hv, U, hu, _⟩ :=
    compact_section_chart q A (fun _ => 1) contMDiff_const
  let qV := q.restrictOpen V.val
  let β : Yuan.MovingSourceTrace.CovectorField I V.val := fun x => qV.inner x (U.val x)
  have hβ : Pro.MovingMass.CovSmooth β :=
    ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
      (E₂ := fun x : V.val => TangentSpace I x →L[ℝ] ℝ) (b := id)
      qV.contMDiff U.val.contMDiff
  refine ⟨V, β, hβ, ?_, ?_, ?_⟩
  · refine (compactlySupportedSmoothTangentSections_support U).of_isClosed_subset
      isClosed_closure (closure_mono ?_)
    intro x hx he
    apply hx
    dsimp only [β]
    rw [show U.val x = 0 from he, map_zero]
  · intro x v
    have he : U.val x = χ x • gradFun q u x :=
      (hu x).trans ((one_smul ℝ _).trans (ha x))
    change q.inner (x : M) (U.val x) v = _
    refine (q.symm (x : M) (U.val x) v).trans ?_
    erw [he, map_smul, smul_eq_mul]
  · intro x hx
    exact (ha x).symm.trans (image_eq_zero_of_notMem_tsupport (fun h => hx (hv h)))

private lemma lift_integral (q g : SmoothRiemannianMetric I M) (k u χ : C^∞⟮I, M; ℝ⟯)
    (V : AdjointCarrier M) [SigmaCompactSpace V.val]
    (β : Yuan.MovingSourceTrace.CovectorField I V.val)
    (he : ∀ x : V.val, ∀ v, β x v = χ x * q.inner x v (gradFun q u x))
    (hs : ∀ x ∉ V.val, χ x • gradFun q u x = 0)
    (Z : ∀ x : M, TangentSpace I x) (hz : unitTestMeas Z) :
    (∫ x : V.val, k x * β x (Z x) ∂riemannianVolumeMeasure I V.val (g.restrictOpen V.val)) =
      ∫ x, χ x * testValue q k u Z x ∂riemannianVolumeMeasure I M g := by
  let p := fun x => χ x * testValue q k u Z x
  have hp : Measurable p := χ.contMDiff.continuous.measurable.mul (value_meas q k u Z hz)
  have hv : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ V.val → p x = 0 := by
    filter_upwards with x hx
    dsimp only [p, testValue]
    have he' := congrArg (q.inner x (Z x)) (hs x hx)
    rw [map_smul, smul_eq_mul, map_zero] at he'
    rw [mul_left_comm, he', mul_zero]
  change _ = ∫ x, p x ∂riemannianVolumeMeasure I M g
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hv,
    ← map_riemannianVolumeMeasure_restrictOpen g V.val,
    integral_map continuous_subtype_val.measurable.aemeasurable hp.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [p, testValue]
  exact (congrArg (fun z => k x * z) (he x (Z x))).trans (mul_left_comm _ _ _)

private lemma fixed_limit (g : ℝ → SmoothRiemannianMetric I M)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (X : ℝ → ∀ x : M, TangentSpace I x)
    (Z : ∀ x : M, TangentSpace I x) {a c : ℝ} (ha : a < c)
    (hx : ∀ t ∈ Ioo a c, unitTestMeas (X t)) (hz : unitTestMeas Z)
    (h : nativeLocalCovectorTrace g k c X Z)
    (u χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    Tendsto (fun t => ∫ x, χ x * testValue (g c) (k t) u (X t) x ∂μ t)
      (𝓝[<] c) (𝓝 (∫ x, χ x * testValue (g c) (k c) u Z x ∂μ c)) := by
  intro μ
  obtain ⟨V, β, hβ, hc, he, hn⟩ := covector_carrier (g c) u χ hs
  let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  rw [← lift_integral (g c) (g c) (k c) u χ V β he hn Z hz]
  apply (h V β hβ hc).congr'
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  exact lift_integral (g c) (g t) (k t) u χ V β he hn (X t) (hx t ht)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma dual_estimate (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : TangentSpace I x) (hv : g.inner x v v ≤ 1) :
    g.inner x v (gradFun g u x) ^ 2 ≤ normGradSqFun g u x :=
  (g.metric_inner_cauchy_schwarz_sq x v _).trans
    (mul_le_of_le_one_left (metric_inner_self_nonneg g x _) hv)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma value_abs (g : SmoothRiemannianMetric I M) (k u : C^∞⟮I, M; ℝ⟯)
    (Z : ∀ x : M, TangentSpace I x) (x : M) {C : ℝ} (hc : 0 ≤ C)
    (hk : 0 < k x) (hq : normGradSqFun g u x ≤ C ^ 2) (hz : g.inner x (Z x) (Z x) ≤ 1) :
    |testValue g k u Z x| ≤ C * k x := by
  rw [testValue, abs_mul, abs_of_pos hk, mul_comm C]
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply (sq_le_sq₀ (abs_nonneg _) hc).mp
  rw [sq_abs]
  exact (dual_estimate g u x _ hz).trans hq

private lemma value_integrable (g : SmoothRiemannianMetric I M) (k u : C^∞⟮I, M; ℝ⟯)
    (Z : ∀ x : M, TangentSpace I x) (hz : unitTestMeas Z) {C : ℝ} (hc : 0 ≤ C)
    (hk : ∀ x, 0 < k x) (hq : ∀ x, normGradSqFun g u x ≤ C ^ 2) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, k x ∂μ) = 1 → (∀ᵐ x ∂μ, g.inner x (Z x) (Z x) ≤ 1) →
    Integrable (testValue g k u Z) μ := by
  intro μ hm hn
  have hi : Integrable k μ := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hm)
  refine (hi.const_mul C).mono' (value_meas g k u Z hz).aestronglyMeasurable ?_
  filter_upwards [hn] with x hx
  rw [Real.norm_eq_abs]
  exact value_abs g k u Z x hc (hk x) (hq x) hx

private lemma residual_real {v w k z C ε Q : ℝ} (hk : 0 < k) (he : 0 < ε)
    (hz : z ∈ Icc 0 1) (hb : |v| ≤ C * k) (hw : (v - w) ^ 2 ≤ k ^ 2 * Q) :
    |v - z * w| ≤ C * (k - z * k) + ε * k + (1 / (4 * ε)) * (z * k * Q) := by
  have h : |v - w| ≤ ε * k + (1 / (4 * ε)) * (k * Q) := by
    have hl : 0 < 4 * ε * k := by positivity
    apply le_of_mul_le_mul_left _ hl
    have hq : 4 * ε * k * (1 / (4 * ε) * (k * Q)) = k ^ 2 * Q := by field_simp
    have h' : |v - w| ^ 2 ≤ k ^ 2 * Q := by rwa [sq_abs]
    linarith only [h', hq, sq_nonneg (|v - w| - 2 * ε * k)]
  rw [show v - z * w = (1 - z) * v + z * (v - w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2), abs_of_nonneg hz.1]
  have hh := mul_le_mul_of_nonneg_left h hz.1
  linarith only [hh, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hz.2),
    mul_le_of_le_one_left (mul_nonneg he.le hk.le) hz.2]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma variation (g q : SmoothRiemannianMetric I M) (u v : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x) (hw : g.inner x w w ≤ 1) :
    (g.inner x w (gradFun g u x) - q.inner x w (gradFun q v x)) ^ 2 ≤
      normGradSqFun g ⇑(u + (-1 : ℝ) • v : C^∞⟮I, M; ℝ⟯) x := by
  let f := u + (-1 : ℝ) • v
  have hv : gradFun g ⇑((-1 : ℝ) • v : C^∞⟮I, M; ℝ⟯) x =
      (-1 : ℝ) • gradFun g v x :=
    Geometry.Operator.gradFun_const_smul g (-1) (v.contMDiff.mdifferentiable (by simp) x)
  have hg : gradFun g f x = gradFun g u x + (-1 : ℝ) • gradFun g v x := by
    rw [← hv]
    exact Geometry.Operator.gradFun_add g (u.contMDiff.mdifferentiable (by simp) x)
      (((-1 : ℝ) • v).contMDiff.mdifferentiable (by simp) x)
  have h := dual_estimate g f x w hw
  rw [hg, map_add, map_smul, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg,
    inner_gradFun_right, inner_gradFun_right] at h
  rw [inner_gradFun_right, inner_gradFun_right]
  exact h

private lemma compare_integrals {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k f p m q : Ω → ℝ} {C ε : ℝ}
    (hk : (∫ x, k x ∂μ) = 1) (hf : Integrable f μ) (hp : Measurable p)
    (hm : Integrable m μ) (hq : Integrable q μ)
    (h : ∀ x, |f x - p x| ≤ C * (k x - m x) + ε * k x + (1 / (4 * ε)) * q x) :
    |(∫ x, f x ∂μ) - ∫ x, p x ∂μ| ≤
      C * (1 - ∫ x, m x ∂μ) + ε + (1 / (4 * ε)) * ∫ x, q x ∂μ := by
  have hi : Integrable k μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hk)
  have hi₁ := (hi.sub hm).const_mul C
  have hi₂ := hi.const_mul ε
  have hi₃ := hq.const_mul (1 / (4 * ε))
  have hB := (hi₁.add hi₂).add hi₃
  have hA : Integrable (f - p) μ := by
    refine hB.mono' (hf.aestronglyMeasurable.sub hp.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact h x
  have hi' : Integrable p μ := by simpa using hf.sub hA
  have he := integral_mono hA.abs hB (fun x => h x)
  rw [integral_add' (hi₁.add hi₂) hi₃, integral_add' hi₁ hi₂, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub' hi hm, hk, mul_one] at he
  rw [← integral_sub' hf hi']
  exact abs_integral_le_integral_abs.trans he

private def changeCost (g : SmoothRiemannianMetric I M)
    (u v : C^∞⟮I, M; ℝ⟯) : M → ℝ :=
  normGradSqFun g ⇑(u + (-1 : ℝ) • v : C^∞⟮I, M; ℝ⟯)

private lemma compare_slice (g q : SmoothRiemannianMetric I M)
    (k u v χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hχ : ∀ x, χ x ∈ Icc 0 1)
    (X : ∀ x : M, TangentSpace I x) (hx : unitTestMeas X)
    (hn : ∀ x, g.inner x (X x) (X x) ≤ 1) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (hk : ∀ x, 0 < k x) (hu : ∀ x, normGradSqFun g u x ≤ C ^ 2) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, k x ∂μ) = 1 →
    |(∫ x, testValue g k u X x ∂μ) - ∫ x, χ x * testValue q k v X x ∂μ| ≤
      C * (1 - ∫ x, χ x * k x ∂μ) + ε +
        (1 / (4 * ε)) * ∫ x, χ x * k x * changeCost g u v x ∂μ := by
  intro μ hm
  have hf := value_integrable g k u X hx hc hk hu hm (Eventually.of_forall hn)
  have hp := χ.contMDiff.continuous.measurable.mul (value_meas q k v X hx)
  have h₁ := χ.contMDiff.continuous.mul k.contMDiff.continuous
  have h₂ : Continuous (changeCost g u v) :=
    normGradSqFun_continuous g (u + (-1 : ℝ) • v).contMDiff
  refine compare_integrals μ hm hf hp
    (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g h₁ hs.mul_right)
    (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (h₁.mul h₂) hs.mul_right.mul_right) ?_
  intro x
  refine residual_real (hk x) he (hχ x) (value_abs g k u X x hc (hk x) (hu x) (hn x)) ?_
  dsimp only [testValue]
  rw [← mul_sub, mul_pow]
  exact mul_le_mul_of_nonneg_left (variation g q u v x _ (hn x)) (sq_nonneg _)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma change_zero (q : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    changeCost q u u x = 0 := by
  have hf : (⇑(u + (-1 : ℝ) • u : C^∞⟮I, M; ℝ⟯) : M → ℝ) = fun _ => 0 := by
    funext y
    change u y + -1 * u y = 0
    ring
  rw [changeCost, hf, normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero q
    (EventuallyEq.rfl : (fun _ : M => (0 : ℝ)) =ᶠ[𝓝 x] fun _ => 0)]
  simp

omit [I.Boundaryless] in
private lemma cost_limits {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {U : Set ℝ} (ho : IsOpen U) (hj : U ⊆ D.regular) {c : ℝ} (hc : c ∈ U)
    (k u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (U ×ˢ (univ : Set M)))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let m := fun t => ∫ x, χ x * k t x ∂μ t
    let d := fun t => ∫ x, χ x * k t x * changeCost (g t) (u t) (u c) x ∂μ t
    Tendsto m (𝓝[<] c) (𝓝 (m c)) ∧ Tendsto d (𝓝[<] c) (𝓝 0) := by
  intro g μ m d
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let v := fun t => u t + (-1 : ℝ) • u c
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v p.1 p.2) (U ×ˢ (univ : Set M)) :=
    hu.add ((contMDiffOn_const (c := (-1 : ℝ))).mul
      ((u c).contMDiff.comp contMDiff_snd).contMDiffOn)
  have hd : ContinuousOn (fun p : ℝ × M => changeCost (g p.1) (u p.1) (u c) p.2)
      (U ×ˢ (univ : Set M)) :=
    (gradSq_joint g ho (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) hj α i j) (fun t x => v t x) hv).continuousOn
  have hm : ContinuousOn (fun p : ℝ × M => χ p.2 * k p.1 p.2)
      (U ×ˢ (univ : Set M)) :=
    (χ.contMDiff.continuous.comp continuous_snd).continuousOn.mul hk.continuousOn
  have H (f : ℝ → M → ℝ)
      (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (U ×ˢ (univ : Set M)))
      (hz : ∀ t ∈ U, ∀ x ∉ tsupport χ, f t x = 0) :
      ContinuousOn (fun t => ∫ x, f t x ∂μ t) U :=
    continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
      (fun α i j => hS.smoothMetric.chartGramMatrix_continuousOn (G := S.family) hj α i j)
      f hf hs hz
  have hm' : ContinuousOn m U := H (fun t x => χ x * k t x) hm
    (fun _ _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have hd' : ContinuousOn d U := H
    (fun t x => χ x * k t x * changeCost (g t) (u t) (u c) x) (hm.mul hd)
    (fun _ _ x hx => by simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have he : d c = 0 := by simp [d, change_zero]
  refine ⟨(hm'.continuousAt (ho.mem_nhds hc)).continuousWithinAt, ?_⟩
  exact he ▸ (show Tendsto d (𝓝[<] c) (𝓝 (d c)) from
    (hd'.continuousAt (ho.mem_nhds hc)).continuousWithinAt)

private lemma terminal_bound {c A C y m : ℝ} (f h q : ℝ → ℝ)
    (hf : Tendsto f (𝓝[<] c) (𝓝 y)) (hh : Tendsto h (𝓝[<] c) (𝓝 m))
    (hq : Tendsto q (𝓝[<] c) (𝓝 0))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] c,
      |A - f t| ≤ C * (1 - h t) + ε + (1 / (4 * ε)) * q t) :
    |A - y| ≤ C * (1 - m) := by
  have hε (ε : ℝ) (hε : 0 < ε) : |A - y| ≤ C * (1 - m) + ε := by
    have h₁ := (hf.const_sub A).abs
    have h₂ := (((hh.const_sub 1).const_mul C).add_const ε).add (hq.const_mul (1 / (4 * ε)))
    simpa only [mul_zero, add_zero] using le_of_tendsto_of_tendsto h₁ h₂ (he ε hε)
  exact le_of_forall_pos_le_add hε

omit [I.Boundaryless] in
private lemma terminal_exhaust (μ : Measure M) (k f : M → ℝ) (C A : ℝ)
    (hk : (∫ x, k x ∂μ) = 1) (hf : Integrable f μ)
    (h : ∀ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport χ → (∀ x, χ x ∈ Icc 0 1) →
      |A - ∫ x, χ x * f x ∂μ| ≤ C * (1 - ∫ x, χ x * k x ∂μ)) :
    (∫ x, f x ∂μ) = A := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let K := CompactExhaustion.choice M
  have hcut (n : ℕ) := DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
    (I := I) (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
  choose η hη hc hs hb he using hcut
  let χ : ℕ → C^∞⟮I, M; ℝ⟯ := fun n => ⟨η n, hη n⟩
  have ht (x : M) : ∀ᶠ n in atTop, η n x = 1 := by
    obtain ⟨m, hm⟩ := K.exists_mem x
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ((eventually_nhdsSet_iff_forall.mp (he n)) x (K.subset hn hm)).self_of_nhds
  have hl (v : M → ℝ) (hi : Integrable v μ) :
      Tendsto (fun n => ∫ x, η n x * v x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |v x|)
      (fun n => (hη n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) hi.abs
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb n x).2
    · apply tendsto_const_nhds.congr'
      filter_upwards [ht x] with n hn
      rw [hn, one_mul]
  have hi : Integrable k μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hk)
  have hz := le_of_tendsto_of_tendsto' ((hl f hf).const_sub A).abs
    (((hl k hi).const_sub 1).const_mul C) (fun n => h (χ n) (hc n) (hb n))
  rw [hk, sub_self, mul_zero] at hz
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hz)).symm

/-- Recover the terminal differential from local fixed smooth covectors. -/
theorem native_terminal_test {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeTerminalTestContract S := by
  intro hS a c C A U ha hc ho hj hU k u X Z hk hu g μ hm hq hx hz hn hweak hA B
  have hcc := right_mem_Icc.mpr ha.le
  have hi : Integrable B (μ c) :=
    value_integrable (g c) (k c) (u c) Z hz hc (hm c hcc).1 (hq c hcc) (hm c hcc).2 hn
  refine ⟨hi, terminal_exhaust (I := I) (μ c) (k c) B C A (hm c hcc).2 hi ?_⟩
  intro χ hs hχ
  obtain ⟨h₁, h₂⟩ := cost_limits S hS ho hj (hU hcc) k u hk hu χ hs
  have h₃ := fixed_limit g k X Z ha (fun t ht => (hx t ht).1) hz hweak (u c) χ hs
  refine terminal_bound _ _ _ h₃ h₁ h₂ ?_
  intro ε he
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have htc := Ioo_subset_Icc_self ht
  rw [← hA t ht]
  exact compare_slice (g t) (g c) (k t) (u t) (u c) χ hs hχ (X t)
    (hx t ht).1 (hx t ht).2 hc he (hm t htc).1 (hq t htc) (hm t htc).2

end DifferentialGeometry.PDE.RicciFlow
end
