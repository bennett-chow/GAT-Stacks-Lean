/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.SolitonBlowup

/-!
# Global canonical control for steady solitons

The actual Hamilton value bounds scalar curvature and gradient squared globally.
Canonical pullback preserves these bounds at every time, and divergent metric
scales make them uniformly small. Actual canonical maps have globally bounded
speed and vanishing rescaled backward displacement. The zero Hamilton value is
included. Source: CFSZ arXiv v2, Section 2.4, Proposition 7.
-/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

omit [T2Space (TangentBundle I M)] in
/-- The actual Hamilton value of a complete steady soliton bounds scalar
curvature and the squared potential gradient globally, including value zero. -/
theorem steadyRicciSoliton_scalar_grad_le_hamilton_value
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0) (o : M) :
    let C := metricScalarAt g o + normGradSqFun g f o
    0 ≤ C ∧ ∀ x : M, |metricScalarAt g x| ≤ C ∧ normGradSqFun g f x ≤ C := by
  have hR (x : M) : 0 ≤ metricScalarAt g x := by
    simpa only [mul_zero, zero_div, min_self] using
      gradientRicciSoliton_scalar_lower_bound g f 0 hg hsol x
  obtain ⟨C, hC⟩ := gradientRicciSoliton_hamilton_constant hsol
  have hid (x : M) : metricScalarAt g x + normGradSqFun g f x = C := by
    simpa only [zero_mul, sub_zero, normGradSqFun_def] using hC x
  constructor
  · exact add_nonneg (hR o) (normGradSqFun_nonneg g f o)
  · intro x
    have hn := normGradSqFun_nonneg g f x
    have hx := hid x
    have ho := hid o
    rw [abs_of_nonneg (hR x)]
    constructor <;> linarith [hR x]

/-- Every time of the actual complete canonical steady flow has the same global
scalar and gradient bound given by the original Hamilton value. -/
theorem canonicalMetric_steady_scalar_grad_le_hamilton_value
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0)
    (o : M) (t : ℝ) (x : M) :
    let C := metricScalarAt g o + normGradSqFun g f o
    |metricScalarAt (canonicalMetricFamily g f 0 hg hsol t) x| ≤ C ∧
      normGradSqFun (canonicalMetricFamily g f 0 hg hsol t)
        (canonicalPotential g f 0 hg hsol t) x ≤ C := by
  have ht : t ∈ canonicalTimeDomain 0 := mem_canonicalTimeDomain_iff.mpr (by norm_num)
  rw [canonicalMetricFamily_eq g f 0 hg hsol ht, canonicalMetric_scalar,
    canonicalMetric_normGradSqFun]
  simp only [zero_mul, sub_zero, inv_one, one_mul]
  exact (steadyRicciSoliton_scalar_grad_le_hamilton_value g f hg hsol o).2 _

/-- Divergent positive scales make scalar curvature and squared potential gradient
uniformly small everywhere and at every time of the canonical steady flow. -/
theorem steadyRicciSoliton_eventually_small_on_rescaled_canonical_flow
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0) (o : M)
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (hlim : Tendsto c atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t : ℝ, ∀ x : M,
      |metricScalarAt (scaleMetric (c i) (hc i) (canonicalMetricFamily g f 0 hg hsol t)) x| < ε ∧
      normGradSqFun (scaleMetric (c i) (hc i) (canonicalMetricFamily g f 0 hg hsol t))
        (canonicalPotential g f 0 hg hsol t) x < ε := by
  let C := metricScalarAt g o + normGradSqFun g f o
  have hratio : Tendsto (fun i => C / c i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim
  filter_upwards [hratio.eventually (Iio_mem_nhds hε)] with i hi t x
  have hb := canonicalMetric_steady_scalar_grad_le_hamilton_value g f hg hsol o t x
  rw [metricScalarAt_scaleMetric, normGradSqFun_scaleMetric,
    abs_mul, abs_of_pos (inv_pos.mpr (hc i))]
  constructor
  · exact (mul_le_mul_of_nonneg_left hb.1 (inv_nonneg.mpr (hc i).le)).trans_lt
      (by simpa only [div_eq_mul_inv, mul_comm] using hi)
  · exact (mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr (hc i).le)).trans_lt
      (by simpa only [div_eq_mul_inv, mul_comm] using hi)
end DifferentialGeometry.PDE.RicciFlow.Soliton

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry Curvature Operator
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual complete canonical steady flow has global backward speed bounded
by the square root of its Hamilton value. -/
theorem canonicalFlowMap_steady_backward_drift
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0) (o : M)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    riemannianEDistOf g
      (canonicalFlowMap g f 0 hg hsol (canonicalFlowParameter 0 t) x) x ≤
        ENNReal.ofReal ((-t) * Real.sqrt (metricScalarAt g o + normGradSqFun g f o)) := by
  let C := metricScalarAt g o + normGradSqFun g f o
  let γ : ℝ → M := fun s =>
    canonicalFlowMap g f 0 hg hsol (canonicalFlowParameter 0 s) x
  have hdomain (s : ℝ) : s ∈ canonicalTimeDomain 0 :=
    mem_canonicalTimeDomain_iff.mpr (by norm_num)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc t 0) := by
    intro s _hs
    have hh := canonicalFlowMap_contMDiffAt g f 0 hg hsol (hdomain s) x
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun r : ℝ => (r, x)) s := contMDiffAt_id.prodMk contMDiffAt_const
    have hcurve := hh.comp s hpair
    exact (hcurve.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contMDiffWithinAt
  have hvel : ∀ s ∈ Icc t 0, Real.sqrt (g.inner (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) ≤ Real.sqrt C := by
    intro s _hs
    have hderiv := (canonicalFlowMap_hasMFDerivAt g f 0 hg hsol (hdomain s) x).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) I γ s = _ at hderiv
    have hv : mfderiv 𝓘(ℝ, ℝ) I γ s 1 =
        (1 / (1 - 0 * s)) • gradFun g f (γ s) := by
      convert congrArg (fun L : ℝ →L[ℝ] TangentSpace I (γ s) => L 1) hderiv using 1
      · simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
        rfl
    simp only [zero_mul, sub_zero, div_one, one_smul] at hv
    rw [hv]
    exact Real.sqrt_le_sqrt
      ((steadyRicciSoliton_scalar_grad_le_hamilton_value g f hg hsol o).2 (γ s)).2
  have hh := riemannianEDistOf_le_of_speed_bound g ht (Real.sqrt_nonneg C) hγ hvel
  have hzero : γ 0 = x := by
    dsimp only [γ]
    rw [canonicalFlowParameter_zero]
    exact congrFun (canonicalFlowMap_zero g f 0 hg hsol) x
  simpa only [hzero, zero_sub, mul_comm] using hh
end DifferentialGeometry.PDE.RicciFlow.Soliton

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry Curvature Operator
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Parabolic scaling gives a global backward displacement bound for the actual
steady canonical maps in the initial scaled metric. -/
theorem canonicalFlowMap_steady_rescaled_backward_drift
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0) (o : M)
    (c : ℝ) (hc : 0 < c) {s : ℝ} (hs : s ≤ 0) (x : M) :
    riemannianEDistOf (scaleMetric c hc g)
      (canonicalFlowMap g f 0 hg hsol (canonicalFlowParameter 0 (s / c)) x) x ≤
        ENNReal.ofReal ((-s) *
          Real.sqrt ((metricScalarAt g o + normGradSqFun g f o) / c)) := by
  have ht : s / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hc.le
  have hh := canonicalFlowMap_steady_backward_drift g f hg hsol o ht x
  rw [edistOf_scale]
  apply (mul_le_mul_right hh (ENNReal.ofReal (Real.sqrt c))).trans_eq
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  rw [Real.sqrt_div (steadyRicciSoliton_scalar_grad_le_hamilton_value g f hg hsol o).1]
  have hsq := Real.sq_sqrt hc.le
  have hroot : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp
  rw [hsq]
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Along divergent scales, the actual canonical steady maps approach the identity
uniformly over the entire manifold on every fixed backward rescaled interval. -/
theorem steadyRicciSoliton_eventually_small_backward_drift
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0) (o : M)
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (hlim : Tendsto c atTop atTop)
    {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x : M, ∀ s ∈ Icc (-T) 0,
      riemannianEDistOf (scaleMetric (c i) (hc i) g)
        (canonicalFlowMap g f 0 hg hsol (canonicalFlowParameter 0 (s / c i)) x) x <
          ENNReal.ofReal ε := by
  let C := metricScalarAt g o + normGradSqFun g f o
  have hden : 0 < T + 1 := by linarith
  have hδ : 0 < (ε / (T + 1)) ^ 2 := sq_pos_of_pos (div_pos hε hden)
  have hratio : Tendsto (fun i => C / c i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim
  filter_upwards [hratio.eventually (Iio_mem_nhds hδ)] with i hi x s hs
  apply (canonicalFlowMap_steady_rescaled_backward_drift g f hg hsol o (c i) (hc i) hs.2 x).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  have hroot : Real.sqrt (C / c i) < ε / (T + 1) :=
    (Real.sqrt_lt' (div_pos hε hden)).mpr hi
  calc
    (-s) * Real.sqrt (C / c i) ≤ T * Real.sqrt (C / c i) :=
      mul_le_mul_of_nonneg_right (by linarith [hs.1]) (Real.sqrt_nonneg _)
    _ ≤ (T + 1) * Real.sqrt (C / c i) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ < (T + 1) * (ε / (T + 1)) := mul_lt_mul_of_pos_left hroot hden
    _ = ε := by field_simp
end DifferentialGeometry.PDE.RicciFlow.Soliton
