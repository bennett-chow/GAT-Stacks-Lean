/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.VectorPoincare
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Actual gradient Gram variance from Hessian energy.
The estimate retains the mean of the actual Gram entry, a threefold
Poincare buffer, and the curvature-scale constant. It requires a coarse
pointwise gradient bound but neither harmonicity nor noncollapse. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Finset
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Connection Tensor0SBundle Integral.Measure
  RicciFlow.Analysis.Estimates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Hessian energy and a coarse gradient bound control the actual Gram
variance around its average. The estimate uses the precise threefold
Poincare buffer and no volume lower bound. -/
theorem integral_cond_gram_variance_le_hessian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {κ r ρ a K : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hρ : 3 * r < ρ) (hscale : κ * r ≤ a)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {f h : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g p ρ))
    (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (riemannianBallOf g p ρ))
    (hfg : ∀ x ∈ riemannianBallOf g p (3 * r),
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ K)
    (hhg : ∀ x ∈ riemannianBallOf g p (3 * r),
      Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ K) :
    let G := fun x => g.inner x (gradFun g f x) (gradFun g h x)
    (∫ x, (G x - ∫ y, G y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤
      2 * normalizedL2PoincareConstant (Module.finrank ℝ E) a * K ^ 2 * r ^ 2 *
        ∫ x, normSq0S g x 2 (hessTensorAt g f x) + normSq0S g x 2 (hessTensorAt g h x)
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (3 * r)] := by
  let μ := riemannianVolumeMeasure I M g
  let W := riemannianBallOf g p ρ
  let U := riemannianBallOf g p (3 * r)
  let ν := μ[|U]
  let G := fun x => g.inner x (gradFun g f x) (gradFun g h x)
  let Hf := fun x => normSq0S g x 2 (hessTensorAt g f x)
  let Hh := fun x => normSq0S g x 2 (hessTensorAt g h x)
  have hopen : IsOpen W := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hUopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hUW : U ⊆ W := riemannianBallOf_mono g p hρ.le
  have hG : ContMDiffOn I 𝓘(ℝ) ∞ G W := contMDiffOn_inner_gradFun g hopen hf hh
  have hp := integral_cond_sub_average_sq_le_uniform_gradient g hg hn p hκ hr hρ
    hscale hRic (hG.of_le (by norm_num))
  have hpoint (x : M) (hx : x ∈ U) :
      g.inner x (gradFun g G x) (gradFun g G x) ≤ 2 * K ^ 2 * (Hf x + Hh x) := by
    have hG0 := metric_inner_self_nonneg g x (gradFun g G x)
    have hF0 := normSq0S_nonneg g x 2 (hessTensorAt g f x)
    have hH0 := normSq0S_nonneg g x 2 (hessTensorAt g h x)
    have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans (hfg x hx)
    have hb : Real.sqrt (g.inner x (gradFun g G x) (gradFun g G x)) ≤
        Real.sqrt (Hf x) * Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) +
          Real.sqrt (Hh x) * Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) :=
      sqrt_inner_gradFun_pairing_le_of_contMDiffOn g hopen (hUW hx) hf hh
    have hb' : Real.sqrt (g.inner x (gradFun g G x) (gradFun g G x)) ≤
        Real.sqrt (Hf x) * K + Real.sqrt (Hh x) * K := hb.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hhg x hx) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (hfg x hx) (Real.sqrt_nonneg _)))
    have hB0 : 0 ≤ Real.sqrt (Hf x) * K + Real.sqrt (Hh x) * K :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK0) (mul_nonneg (Real.sqrt_nonneg _) hK0)
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) hB0).mpr hb'
    rw [Real.sq_sqrt hG0] at hs
    have hfs : (Real.sqrt (Hf x)) ^ 2 = Hf x := Real.sq_sqrt hF0
    have hhs : (Real.sqrt (Hh x)) ^ 2 = Hh x := Real.sq_sqrt hH0
    calc
      _ ≤ (Real.sqrt (Hf x) * K + Real.sqrt (Hh x) * K) ^ 2 := hs
      _ ≤ 2 * ((Real.sqrt (Hf x) * K) ^ 2 + (Real.sqrt (Hh x) * K) ^ 2) := add_sq_le
      _ = _ := by rw [mul_pow, mul_pow, hfs, hhs]; ring
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsub : riemannianClosedBallOf g p (3 * r) ⊆ W := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr hρ)
  have hUK : U ⊆ riemannianClosedBallOf g p (3 * r) := fun _ hx =>
    (show riemannianEDistOf g p _ < ENNReal.ofReal (3 * r) from hx).le
  have hessInt {q : M → ℝ} (hq : ContMDiffOn I 𝓘(ℝ) ∞ q W) :
      Integrable (fun x => normSq0S g x 2 (hessTensorAt g q x)) ν := by
    have hi := integrableOn_normSq_hessTensorAt_of_contMDiffOn (μ := μ) g hopen
      (hg.closedEBall_isCompact p (3 * r)) hsub hUK hq
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hgradInt : Integrable (fun x => g.inner x (gradFun g G x) (gradFun g G x)) ν := by
    have hi : IntegrableOn (fun x => g.inner x (gradFun g G x) (gradFun g G x)) U μ :=
      (((contMDiffOn_inner_gradFun g hopen hG hG).continuousOn.mono hsub).integrableOn_compact
        (hg.closedEBall_isCompact p (3 * r))).mono_set hUK
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hint : Integrable (fun x => Hf x + Hh x) ν := (hessInt hf).add (hessInt hh)
  have hb : (∫ x, g.inner x (gradFun g G x) (gradFun g G x) ∂ν) ≤
      2 * K ^ 2 * ∫ x, Hf x + Hh x ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono_ae hgradInt (hint.const_mul _)
      (ProbabilityTheory.ae_cond_of_forall_mem hUopen.measurableSet hpoint)
  apply hp.trans
  have hc : 0 ≤ normalizedL2PoincareConstant (Module.finrank ℝ E) a * r ^ 2 :=
    mul_nonneg (normalizedL2PoincareConstant_pos _ _).le (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hb hc).trans_eq (by ring)
end CheegerJiangNaber
