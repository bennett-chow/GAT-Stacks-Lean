/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import CheegerColdingNaber.Geometry.Manifold.Riemannian.CurveLength
import CheegerColdingNaber.Geometry.Metric.RicciSoliton.BlowupBounds

/-!
# Backward control of the actual canonical shrinking flow

The potential increases with physical time. Hence every earlier potential is
bounded by its initial value, which controls scalar curvature, the gradient,
and the displacement of the canonical diffeomorphism. The flow is the pinned
canonical construction from complete soliton data; its existence is not an input.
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

/-- For a complete steady or shrinking soliton, the canonical potential is at most
its initial value at every nonpositive physical time. -/
theorem canonicalPotential_le_initial_of_nonpos
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (σ : ℝ) (hσ : 0 ≤ σ) (hg : RiemannianMetricComplete g)
    (hsol : gradientRicciSoliton g f σ) {t : ℝ} (ht : t ≤ 0) (x : M) :
    canonicalPotential g f σ hg hsol t x ≤ f x := by
  have hdomain {s : ℝ} (hs : s ≤ 0) : s ∈ canonicalTimeDomain σ := by
    apply mem_canonicalTimeDomain_iff.mpr
    have hh := mul_nonpos_of_nonneg_of_nonpos hσ hs
    linarith
  have hd {s : ℝ} (hs : s ≤ 0) := canonicalPotential_evolution g f σ hg hsol (hdomain hs) x
  have hmono : MonotoneOn (fun s => canonicalPotential g f σ hg hsol s x) (Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic (0 : ℝ))
    · intro s hs
      exact (hd hs).continuousAt.continuousWithinAt
    · intro s hs
      have hs0 : s ≤ 0 := interior_subset (s := Iic (0 : ℝ)) hs
      exact (hd hs0).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : s ≤ 0 := interior_subset (s := Iic (0 : ℝ)) hs
      rw [(hd hs0).deriv]
      exact mul_nonneg (div_nonneg zero_le_one
        (mem_canonicalTimeDomain_iff.mp (hdomain hs0)).le)
        (normGradSqFun_nonneg _ _ _)
  have hh := hmono ht (by simp : 0 ∈ Iic (0 : ℝ)) ht
  simpa only [canonicalPotential_zero] using hh

/-- On the entire backward time ray, actual canonical scalar curvature and gradient
squared are bounded by the initial normalized shrinking potential. -/
theorem canonicalMetric_shrinker_scalar_grad_le_initial_potential
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) {t : ℝ} (ht : t ≤ 0)
    (x : M) :
    |metricScalarAt (canonicalMetricFamily g f 1 h.1 h.2.1 t) x| ≤ f x ∧
      normGradSqFun (canonicalMetricFamily g f 1 h.1 h.2.1 t)
        (canonicalPotential g f 1 h.1 h.2.1 t) x ≤ f x := by
  have htdomain : t ∈ canonicalTimeDomain 1 := by
    apply mem_canonicalTimeDomain_iff.mpr
    linarith
  rw [canonicalMetricFamily_eq g f 1 h.1 h.2.1 htdomain]
  let y := canonicalFlowMap g f 1 h.1 h.2.1 (canonicalFlowParameter 1 t) x
  have hR := normalizedGradientRicciSoliton_scalar_nonneg h y
  have hgrad := normGradSqFun_nonneg g (f : M → ℝ) y
  have hf := normalizedGradientRicciSoliton_potential_nonneg h y
  have heq := h.2.2 y
  have hfy : f y ≤ f x := by
    have hh := canonicalPotential_le_initial_of_nonpos g f 1 (by norm_num) h.1 h.2.1 ht x
    change f (canonicalFlowDiffeomorph g f 1 h.1 h.2.1 (canonicalFlowParameter 1 t) x) ≤ f x at hh
    rw [canonicalFlowDiffeomorph_apply] at hh
    exact hh
  have hscale : 0 < 1 - 1 * t := by linarith
  have hinv : (1 - 1 * t)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ hscale).mpr
    linarith
  rw [canonicalMetric_scalar, canonicalMetric_normGradSqFun]
  change |(1 - 1 * t)⁻¹ * metricScalarAt g y| ≤ f x ∧
    (1 - 1 * t)⁻¹ * normGradSqFun g f y ≤ f x
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hscale.le) hR)]
  constructor
  · calc
      _ ≤ (1 - 1 * t)⁻¹ * f y := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hscale.le)
      _ ≤ f y := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv hf
      _ ≤ f x := hfy
  · calc
      _ ≤ (1 - 1 * t)⁻¹ * f y := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hscale.le)
      _ ≤ f y := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv hf
      _ ≤ f x := hfy
end DifferentialGeometry.PDE.RicciFlow.Soliton

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry DifferentialGeometry.Geometry Curvature Operator
open DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual canonical shrinking diffeomorphism has backward displacement at most
`(-t) * sqrt (f x)`, measured in the original metric. -/
theorem canonicalFlowMap_shrinker_backward_drift
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) {t : ℝ} (ht : t ≤ 0) (x : M) :
    riemannianEDistOf g
      (canonicalFlowMap g f 1 h.1 h.2.1 (canonicalFlowParameter 1 t) x) x ≤
        ENNReal.ofReal ((-t) * Real.sqrt (f x)) := by
  let γ : ℝ → M := fun s =>
    canonicalFlowMap g f 1 h.1 h.2.1 (canonicalFlowParameter 1 s) x
  have hdomain {s : ℝ} (hs : s ≤ 0) : s ∈ canonicalTimeDomain 1 := by
    apply mem_canonicalTimeDomain_iff.mpr
    linarith
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc t 0) := by
    intro s hs
    have hh := canonicalFlowMap_contMDiffAt g f 1 h.1 h.2.1 (hdomain hs.2) x
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun r : ℝ => (r, x)) s := contMDiffAt_id.prodMk contMDiffAt_const
    have hcurve := hh.comp s hpair
    exact (hcurve.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contMDiffWithinAt
  have hvel : ∀ s ∈ Icc t 0, Real.sqrt (g.inner (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) ≤
      Real.sqrt (f x) := by
    intro s hs
    have hderiv := (canonicalFlowMap_hasMFDerivAt g f 1 h.1 h.2.1
      (hdomain hs.2) x).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) I γ s = _ at hderiv
    have hv : mfderiv 𝓘(ℝ, ℝ) I γ s 1 =
        (1 / (1 - 1 * s)) • gradFun g f (γ s) := by
      convert congrArg (fun L : ℝ →L[ℝ] TangentSpace I (γ s) => L 1) hderiv using 1
      · simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
        rfl
    rw [hv, sqrt_inner_smul]
    have hscale : 0 < 1 - 1 * s := mem_canonicalTimeDomain_iff.mp (hdomain hs.2)
    rw [abs_of_pos (div_pos zero_lt_one hscale)]
    have hcoef : 1 / (1 - 1 * s) ≤ 1 := by
      apply (div_le_one hscale).mpr
      linarith [hs.2]
    have hf : f (γ s) ≤ f x := by
      have hh := canonicalPotential_le_initial_of_nonpos g f 1 (by norm_num)
        h.1 h.2.1 hs.2 x
      change f (canonicalFlowDiffeomorph g f 1 h.1 h.2.1
        (canonicalFlowParameter 1 s) x) ≤ f x at hh
      rw [canonicalFlowDiffeomorph_apply] at hh
      exact hh
    have hgrad : g.inner (γ s) (gradFun g f (γ s)) (gradFun g f (γ s)) ≤ f x := by
      have heq := h.2.2 (γ s)
      have hR := normalizedGradientRicciSoliton_scalar_nonneg h (γ s)
      change metricScalarAt g (γ s) + g.inner (γ s)
        (gradFun g f (γ s)) (gradFun g f (γ s)) = f (γ s) at heq
      linarith
    calc
      _ ≤ Real.sqrt (g.inner (γ s) (gradFun g f (γ s)) (gradFun g f (γ s))) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (f x) := Real.sqrt_le_sqrt hgrad
  have hh := riemannianEDistOf_le_of_speed_bound g ht (Real.sqrt_nonneg (f x)) hγ hvel
  have hzero : γ 0 = x := by
    dsimp only [γ]
    rw [canonicalFlowParameter_zero]
    exact congrFun (canonicalFlowMap_zero g f 1 h.1 h.2.1) x
  simpa only [hzero, zero_sub, mul_comm] using hh
end DifferentialGeometry.PDE.RicciFlow.Soliton

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry DifferentialGeometry.Geometry Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Small initial potential on full rescaled balls controls scalar curvature and
gradient squared there for every nonpositive canonical physical time. -/
theorem normalizedShrinker_eventually_small_on_rescaled_canonical_past
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (o : M)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hbase : Tendsto (fun i => ((riemannianEDistOf g o (p i)).toReal + 1) ^ 2 / c i)
      atTop (𝓝 0)) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) R,
      ∀ t ≤ 0,
        |metricScalarAt (scaleMetric (c i) (hc i)
          (canonicalMetricFamily g f 1 h.1 h.2.1 t)) x| < ε ∧
        normGradSqFun (scaleMetric (c i) (hc i)
          (canonicalMetricFamily g f 1 h.1 h.2.1 t))
          (canonicalPotential g f 1 h.1 h.2.1 t) x < ε := by
  filter_upwards [normalizedGradientRicciSoliton_eventually_small_on_rescaled_closedBall
    h o p c hc hbase hR hε] with i hi x hx t ht
  have hb := (hi x hx).1
  have hbounds := canonicalMetric_shrinker_scalar_grad_le_initial_potential h ht x
  constructor
  · rw [metricScalarAt_scaleMetric, abs_mul, abs_of_pos (inv_pos.mpr (hc i))]
    apply lt_of_le_of_lt ?_ hb
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hbounds.1 (inv_nonneg.mpr (hc i).le)
  · rw [normGradSqFun_scaleMetric]
    apply lt_of_le_of_lt ?_ hb
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hbounds.2 (inv_nonneg.mpr (hc i).le)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- In the initial rescaled metric, physical time `s / c` has displacement at most
`(-s) * sqrt (f x / c)` for all nonpositive rescaled times. -/
theorem canonicalFlowMap_shrinker_rescaled_backward_drift
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (c : ℝ) (hc : 0 < c)
    {s : ℝ} (hs : s ≤ 0) (x : M) :
    riemannianEDistOf (scaleMetric c hc g)
      (canonicalFlowMap g f 1 h.1 h.2.1 (canonicalFlowParameter 1 (s / c)) x) x ≤
        ENNReal.ofReal ((-s) * Real.sqrt (f x / c)) := by
  have ht : s / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hc.le
  have hh := canonicalFlowMap_shrinker_backward_drift h ht x
  rw [edistOf_scale]
  apply (mul_le_mul_right hh (ENNReal.ofReal (Real.sqrt c))).trans_eq
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  rw [Real.sqrt_div (normalizedGradientRicciSoliton_potential_nonneg h x)]
  have hsq := Real.sq_sqrt hc.le
  have hroot : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp
  rw [hsq]
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The canonical shrinking maps tend uniformly to the identity in initial
rescaled distance on every fixed ball and bounded backward rescaled time interval. -/
theorem normalizedShrinker_eventually_small_backward_drift
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (o : M)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hbase : Tendsto (fun i => ((riemannianEDistOf g o (p i)).toReal + 1) ^ 2 / c i)
      atTop (𝓝 0)) {R : ℝ} (hR : 0 ≤ R) {T : ℝ} (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) R,
      ∀ s ∈ Icc (-T) 0,
        riemannianEDistOf (scaleMetric (c i) (hc i) g)
          (canonicalFlowMap g f 1 h.1 h.2.1 (canonicalFlowParameter 1 (s / c i)) x) x <
            ENNReal.ofReal ε := by
  have hden : 0 < T + 1 := by linarith
  have hδ : 0 < (ε / (T + 1)) ^ 2 := sq_pos_of_pos (div_pos hε hden)
  filter_upwards [normalizedGradientRicciSoliton_eventually_small_on_rescaled_closedBall
    h o p c hc hbase hR hδ] with i hi x hx s hs
  apply (canonicalFlowMap_shrinker_rescaled_backward_drift h (c i) (hc i) hs.2 x).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  have hroot : Real.sqrt (f x / c i) < ε / (T + 1) := by
    exact (Real.sqrt_lt' (div_pos hε hden)).mpr (hi x hx).1
  calc
    (-s) * Real.sqrt (f x / c i) ≤ T * Real.sqrt (f x / c i) :=
      mul_le_mul_of_nonneg_right (by linarith [hs.1]) (Real.sqrt_nonneg _)
    _ ≤ (T + 1) * Real.sqrt (f x / c i) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ < (T + 1) * (ε / (T + 1)) := mul_lt_mul_of_pos_left hroot hden
    _ = ε := by field_simp
end DifferentialGeometry.PDE.RicciFlow.Soliton
