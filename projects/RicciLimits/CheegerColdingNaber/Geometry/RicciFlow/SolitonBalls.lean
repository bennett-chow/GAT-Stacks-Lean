/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.SolitonBlowup

/-!
# Initial and backward metric balls in shrinking blowups

The square-root potential bound and the actual canonical distance formula give
an additive distance comparison. Backward balls therefore stay inside larger
initial balls uniformly on fixed rescaled regions and backward time intervals.
This is the spatial-domain bridge for local Shi estimates.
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
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The square root of the normalized shrinking potential has global Lipschitz
constant one half for the actual metric distance. -/
theorem normalizedShrinker_sqrt_potential_le
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (x y : M) :
    Real.sqrt (f y) ≤ (riemannianEDistOf g x y).toReal / 2 + Real.sqrt (f x) := by
  have hh := normalizedGradientRicciSoliton_potential_le_sq_distance h x y
  have hsquare := Real.sq_sqrt (normalizedGradientRicciSoliton_potential_nonneg h y)
  have hsqrt := Real.sqrt_nonneg (f y)
  have hsqrtx := Real.sqrt_nonneg (f x)
  have hd := ENNReal.toReal_nonneg (a := riemannianEDistOf g x y)
  nlinarith

/-- The actual scaled canonical distance is the initial scaled distance between
flow images, multiplied by the square root of the canonical scale factor. -/
theorem parabolicCanonicalMetric_edist_of_nonpos
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (σ : ℝ) (hσ : 0 ≤ σ) (hg : RiemannianMetricComplete g)
    (hsol : gradientRicciSoliton g f σ) (c : ℝ) (hc : 0 < c)
    {t : ℝ} (ht : t ≤ 0) (x y : M) :
    riemannianEDistOf (scaleMetric c hc (canonicalMetricFamily g f σ hg hsol t)) x y =
      ENNReal.ofReal (Real.sqrt (1 - σ * t)) *
        riemannianEDistOf (scaleMetric c hc g)
          (canonicalFlowMap g f σ hg hsol (canonicalFlowParameter σ t) x)
          (canonicalFlowMap g f σ hg hsol (canonicalFlowParameter σ t) y) := by
  have hscale : 0 < 1 - σ * t := by
    have := mul_nonpos_of_nonneg_of_nonpos hσ ht
    linarith
  rw [canonicalMetricFamily_eq g f σ hg hsol (mem_canonicalTimeDomain_iff.mpr hscale)]
  rw [edistOf_scale, canonicalMetric, Diffeomorph.pullbackMetric_edist,
    edistOf_scale, edistOf_scale, canonicalFlowDiffeomorph_apply, canonicalFlowDiffeomorph_apply]
  ac_rfl
end DifferentialGeometry.PDE.RicciFlow.Soliton

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Initial scaled distance is controlled by backward distance and a potential
error when the scale dominates the backward time length. -/
theorem normalizedShrinker_initial_distance_le_backward_distance
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (c : ℝ) (hc : 0 < c)
    {T s : ℝ} (hT : 0 ≤ T) (hTc : T ≤ c) (hs : s ∈ Icc (-T) 0) (x y : M) :
    (riemannianEDistOf (scaleMetric c hc g) x y).toReal ≤
      2 * (riemannianEDistOf (scaleMetric c hc
        (canonicalMetricFamily g f 1 h.1 h.2.1 (s / c))) x y).toReal +
        4 * T * Real.sqrt (f x / c) := by
  let g0 := scaleMetric c hc g
  let gt := scaleMetric c hc (canonicalMetricFamily g f 1 h.1 h.2.1 (s / c))
  let Φ := canonicalFlowMap g f 1 h.1 h.2.1 (canonicalFlowParameter 1 (s / c))
  let D := (riemannianEDistOf g0 x y).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have ht : s / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hc.le
  have hmove (z : M) : (riemannianEDistOf g0 (Φ z) z).toReal ≤
      T * Real.sqrt (f z / c) := by
    have hh := canonicalFlowMap_shrinker_rescaled_backward_drift h c hc hs.2 z
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (mul_nonneg (neg_nonneg.mpr hs.2) (Real.sqrt_nonneg _))] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (by linarith [hs.1]) (Real.sqrt_nonneg _))
  have hmid : (riemannianEDistOf g0 (Φ x) (Φ y)).toReal ≤
      (riemannianEDistOf gt x y).toReal := by
    apply ENNReal.toReal_mono (riemannianEDistOf_ne_top gt x y)
    change riemannianEDistOf g0 (Φ x) (Φ y) ≤
      riemannianEDistOf (scaleMetric c hc
        (canonicalMetricFamily g f 1 h.1 h.2.1 (s / c))) x y
    rw [parabolicCanonicalMetric_edist_of_nonpos g f 1 (by norm_num) h.1 h.2.1 c hc ht]
    have hroot : 1 ≤ Real.sqrt (1 - 1 * (s / c)) := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 - 1 * (s / c))
    have hone : (1 : ENNReal) ≤ ENNReal.ofReal (Real.sqrt (1 - 1 * (s / c))) := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hroot
    simpa only [one_mul] using mul_le_mul_left hone (riemannianEDistOf g0 (Φ x) (Φ y))
  have hyroot : Real.sqrt (f y / c) ≤ D / (2 * c) + Real.sqrt (f x / c) := by
    rw [Real.sqrt_div (normalizedGradientRicciSoliton_potential_nonneg h y),
      Real.sqrt_div (normalizedGradientRicciSoliton_potential_nonneg h x)]
    apply (div_le_div_of_nonneg_right (normalizedShrinker_sqrt_potential_le h x y)
      (Real.sqrt_nonneg c)).trans_eq
    dsimp only [D, g0]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    have hsq := Real.sq_sqrt hc.le
    have hroot : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp
    rw [hsq]
    ring
  have hpart : T * (D / (2 * c)) ≤ D / 2 := by
    have hratio : T / c ≤ 1 := (div_le_one hc).mpr hTc
    calc
      _ = (T / c) * (D / 2) := by ring
      _ ≤ 1 * (D / 2) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := one_mul _
  have htri1 := riemannianEDistOf_toReal_triangle g0 x (Φ x) y
    (riemannianEDistOf_ne_top g0 x (Φ x)) (riemannianEDistOf_ne_top g0 (Φ x) y)
  have htri2 := riemannianEDistOf_toReal_triangle g0 (Φ x) (Φ y) y
    (riemannianEDistOf_ne_top g0 (Φ x) (Φ y)) (riemannianEDistOf_ne_top g0 (Φ y) y)
  rw [riemannianEDistOf_comm g0 x (Φ x)] at htri1
  have hY := (hmove y).trans (mul_le_mul_of_nonneg_left hyroot hT)
  have hX := hmove x
  change D ≤ _ at htri1 ⊢
  change D ≤ 2 * (riemannianEDistOf gt x y).toReal + 4 * T * Real.sqrt (f x / c)
  nlinarith
end DifferentialGeometry.PDE.RicciFlow.Soliton

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every fixed backward metric ball about a point of a fixed initial scaled ball
lies in a uniformly larger initial ball, eventually in the blowup sequence. -/
theorem normalizedShrinker_eventually_backward_ball_subset
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (o : M)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hbase : Tendsto (fun i => ((riemannianEDistOf g o (p i)).toReal + 1) ^ 2 / c i)
      atTop (𝓝 0)) {R ρ T : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) R,
      ∀ s ∈ Icc (-T) 0,
        riemannianClosedBallOf (scaleMetric (c i) (hc i)
          (canonicalMetricFamily g f 1 h.1 h.2.1 (s / c i))) x ρ ⊆
            riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) (R + 2 * ρ + 1) := by
  have hlarge : ∀ᶠ i in atTop, T ≤ c i := by
    by_cases hTzero : T = 0
    · exact Eventually.of_forall fun i => hTzero ▸ (hc i).le
    · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hTzero)
      filter_upwards [hbase.eventually (Iio_mem_nhds (one_div_pos.mpr hTpos))] with i hi
      have hrecip : 1 / c i ≤ ((riemannianEDistOf g o (p i)).toReal + 1) ^ 2 / c i := by
        apply div_le_div_of_nonneg_right ?_ (hc i).le
        have hd := ENNReal.toReal_nonneg (a := riemannianEDistOf g o (p i))
        nlinarith
      exact ((one_div_lt_one_div (hc i) hTpos).mp (hrecip.trans_lt hi)).le
  have hden : 0 < 4 * T + 1 := by linarith
  have hδ : 0 < (1 / (4 * T + 1)) ^ 2 := sq_pos_of_pos (one_div_pos.mpr hden)
  filter_upwards [hlarge,
    normalizedGradientRicciSoliton_eventually_small_on_rescaled_closedBall
      h o p c hc hbase hR hδ] with i hci hi x hx s hs y hy
  have hroot : Real.sqrt (f x / c i) < 1 / (4 * T + 1) :=
    (Real.sqrt_lt' (one_div_pos.mpr hden)).mpr (hi x hx).1
  have herror : 4 * T * Real.sqrt (f x / c i) ≤ 1 := by
    have hh := (lt_div_iff₀ hden).mp hroot
    nlinarith [Real.sqrt_nonneg (f x / c i)]
  have hxy := normalizedShrinker_initial_distance_le_backward_distance h (c i) (hc i)
    hT hci hs x y
  have hyR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  rw [ENNReal.toReal_ofReal hρ] at hyR
  have hxR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [ENNReal.toReal_ofReal hR] at hxR
  have htri := riemannianEDistOf_toReal_triangle (scaleMetric (c i) (hc i) g) (p i) x y
    (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
  change riemannianEDistOf (scaleMetric (c i) (hc i) g) (p i) y ≤ ENNReal.ofReal _
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (scaleMetric (c i) (hc i) g) (p i) y)]
  apply ENNReal.ofReal_le_ofReal
  linarith
end DifferentialGeometry.PDE.RicciFlow.Soliton
