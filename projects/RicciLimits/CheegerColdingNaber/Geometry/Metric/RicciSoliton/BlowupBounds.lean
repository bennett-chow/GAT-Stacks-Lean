/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Uniform spatial bounds in shrinking-soliton blowups

For the actual complete normalized shrinking soliton, potential growth controls
scalar curvature and the gradient on entire fixed rescaled balls. The single
small-ratio hypothesis implies that the scale tends to infinity.
Source: Chow et al., MSM206 Part IV, chapter27.tex, Corollary
`notes_and_commentary:lbl70`, equation `notes_and_commentary:lbl72`;
CFSZ arXiv v2, Proposition 8 and Section 2.5.
-/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry
open Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- The Hamilton identity and scalar nonnegativity bound both summands by the potential. -/
theorem normalizedGradientRicciSoliton_scalar_grad_le_potential
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (x : M) :
    |metricScalarAt g x| ≤ f x ∧ normGradSqFun g f x ≤ f x := by
  have heq := h.2.2 x
  have hR := normalizedGradientRicciSoliton_scalar_nonneg h x
  have hgrad := normGradSqFun_nonneg g (f : M → ℝ) x
  rw [abs_of_nonneg hR]
  constructor <;> linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The arbitrary-basepoint potential estimate holds uniformly on a full closed ball. -/
theorem normalizedGradientRicciSoliton_potential_bound_on_closedBall
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (o p : M) {r : ℝ} (hr : 0 ≤ r)
    {x : M} (hx : x ∈ riemannianClosedBallOf g p r) :
    f x ≤ 1 / 4 * ((riemannianEDistOf g o p).toReal + r +
      2 * Real.sqrt (f o)) ^ 2 := by
  have hxbound : (riemannianEDistOf g p x).toReal ≤ r := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    simpa only [ENNReal.toReal_ofReal hr] using hh
  have htriangle := riemannianEDistOf_toReal_triangle g o p x
    (riemannianEDistOf_ne_top g o p) (riemannianEDistOf_ne_top g p x)
  apply (normalizedGradientRicciSoliton_potential_le_sq_distance h o x).trans
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  apply pow_le_pow_left₀ (by positivity : 0 ≤ (riemannianEDistOf g o x).toReal +
    2 * Real.sqrt (f o))
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An explicit potential bound on the actual positively rescaled metric ball. -/
theorem normalizedGradientRicciSoliton_scaled_potential_bound_on_closedBall
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (o p : M) (c : ℝ) (hc : 0 < c)
    {R : ℝ} (hR : 0 ≤ R) {x : M}
    (hx : x ∈ riemannianClosedBallOf (scaleMetric c hc g) p R) :
    f x / c ≤ 1 / 4 * (((riemannianEDistOf g o p).toReal +
      2 * Real.sqrt (f o)) / Real.sqrt c + R / c) ^ 2 := by
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hradius : Real.sqrt c * (R / Real.sqrt c) = R := by field_simp
  have hx' : x ∈ riemannianClosedBallOf g p (R / Real.sqrt c) := by
    rw [← hradius, riemannianClosedBallOf_scaleMetric] at hx
    exact hx
  have hb := normalizedGradientRicciSoliton_potential_bound_on_closedBall h o p
    (div_nonneg hR hsqrt.le) hx'
  apply (div_le_div_of_nonneg_right hb hc.le).trans_eq
  have hdiv : ((riemannianEDistOf g o p).toReal + R / Real.sqrt c +
      2 * Real.sqrt (f o)) / Real.sqrt c =
      ((riemannianEDistOf g o p).toReal + 2 * Real.sqrt (f o)) / Real.sqrt c + R / c := by
    rw [add_div, add_div, div_div, ← pow_two, hsq, add_div]
    ring
  calc
    _ = 1 / 4 * (((riemannianEDistOf g o p).toReal + R / Real.sqrt c +
        2 * Real.sqrt (f o)) / Real.sqrt c) ^ 2 := by rw [div_pow, hsq]; ring
    _ = _ := by rw [hdiv]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A vanishing distance-to-scale ratio gives uniform potential, scalar and gradient
squared bounds on each fixed rescaled ball. No separate scale-divergence assumption is needed. -/
theorem normalizedGradientRicciSoliton_eventually_small_on_rescaled_closedBall
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (o : M)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hbase : Tendsto (fun i => ((riemannianEDistOf g o (p i)).toReal + 1) ^ 2 / c i)
      atTop (𝓝 0)) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) R,
      f x / c i < ε ∧ |metricScalarAt (scaleMetric (c i) (hc i) g) x| < ε ∧
        normGradSqFun (scaleMetric (c i) (hc i) g) f x < ε := by
  have hcInv : Tendsto (fun i => (c i)⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => inv_nonneg.mpr (hc i).le) (fun i => ?_) hbase
    rw [← one_div]
    apply div_le_div_of_nonneg_right ?_ (hc i).le
    have hd := ENNReal.toReal_nonneg (a := riemannianEDistOf g o (p i))
    nlinarith
  have hInvRight : Tendsto (fun i => (c i)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcInv,
      Eventually.of_forall fun i => inv_pos.mpr (hc i)⟩
  have hlarge : Tendsto c atTop atTop := by
    simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp hInvRight
  have hroot : Tendsto (fun i => ((riemannianEDistOf g o (p i)).toReal + 1) /
      Real.sqrt (c i)) atTop (𝓝 0) := by
    have ht := hbase.sqrt
    have heq (i : ℕ) : Real.sqrt
        (((riemannianEDistOf g o (p i)).toReal + 1) ^ 2 / c i) =
        ((riemannianEDistOf g o (p i)).toReal + 1) / Real.sqrt (c i) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    simpa only [heq, Real.sqrt_zero] using ht
  have hdist : Tendsto (fun i => (riemannianEDistOf g o (p i)).toReal /
      Real.sqrt (c i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => by positivity) (fun i => ?_) hroot
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hsqrt := Real.tendsto_sqrt_atTop.comp hlarge
  have hinv : Tendsto (fun i => (Real.sqrt (c i))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hcoef : Tendsto (fun i => 1 / 4 * (((riemannianEDistOf g o (p i)).toReal +
      2 * Real.sqrt (f o)) / Real.sqrt (c i) + R / c i) ^ 2) atTop (𝓝 0) := by
    have ht := ((hdist.add (hinv.const_mul (2 * Real.sqrt (f o)))).add
      (hcInv.const_mul R)).pow 2 |>.const_mul (1 / 4 : ℝ)
    simpa only [add_div, div_eq_mul_inv, add_mul, mul_zero, add_zero,
      zero_pow (by norm_num : 2 ≠ 0)]
      using ht
  filter_upwards [hcoef.eventually (Iio_mem_nhds hε)] with i hi x hx
  have hb := (normalizedGradientRicciSoliton_scaled_potential_bound_on_closedBall
    h o (p i) (c i) (hc i) hR hx).trans_lt hi
  have hbounds := normalizedGradientRicciSoliton_scalar_grad_le_potential h x
  refine ⟨hb, ?_, ?_⟩
  · rw [metricScalarAt_scaleMetric, abs_mul, abs_of_pos (inv_pos.mpr (hc i))]
    apply lt_of_le_of_lt ?_ hb
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hbounds.1 (inv_nonneg.mpr (hc i).le)
  · rw [normGradSqFun_scaleMetric]
    apply lt_of_le_of_lt ?_ hb
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hbounds.2 (inv_nonneg.mpr (hc i).le)

end DifferentialGeometry.Geometry
