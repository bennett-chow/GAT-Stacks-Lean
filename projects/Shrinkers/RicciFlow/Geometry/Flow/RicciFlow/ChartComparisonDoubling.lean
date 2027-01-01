/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonFiber
import DifferentialGeometry.Geometry.Exponential.AreaFormula
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.CompactBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.SectionalFromCurvatureBound

/-!
# The doubling lemma for fibre counts of the exponential cover

Let `(M, g)` be a Riemannian manifold, `p ∈ M`, `0 < r`, and let `R < (π / 2) r` be a radius such
that the closure of `B(p, R)` is compact and `|Rm| ≤ r⁻²` on `B(p, R)`. The framed exponential map
`π = framedExpMap g p` is then a local diffeomorphism on `B(0, R)` (Lemma C), but it may wrap
many times around a collapsed region, so the fibre counts `N_y(ρ) = #(π⁻¹ y ∩ B(0, ρ))` can be
arbitrarily large. This file proves that they nevertheless **double** with a constant depending
only on the dimension and the ratio of radii:

`N_p(ρ) ≤ (2ρ/s + 1)ⁿ e^{(n-1)(ρ + s/2)/r} N_p(s)`.

This is Lemma D of the W0 design for Lemma 9.19(b) (Cheeger–Gromov 1991, Lemma 5.3 type).

## Proof

Put `σ = s / 2`, `J` the Jacobian density of `π` and `Ṽ(ρ) = ∫_{B(0, ρ)} J`. By the area formula
on `M` (DifferentialGeometry),
1. `N_p(ρ) vol B(p, σ) ≤ ∫_{B(p, σ)} N_y(ρ + σ) ≤ Ṽ(ρ + σ)`, using (F1);
2. `Ṽ(σ) = ∫_{B(p, σ)} N_y(σ) ≤ N_p(2σ) vol B(p, σ)`, using (F2) and `d(p, π z) ≤ |z|`;
3. `Ṽ(ρ + σ) ≤ λⁿ e^{(n-1)(ρ+σ)/r} Ṽ(σ)` with `λ = (ρ + σ)/σ`: a **scaling form of
   Bishop–Gromov on Euclidean balls**. Change variables `z = λ w` and compare `J(λ w)` with
   `J(w)` along the ray through `w`, using the monotonicity of the Jacobian ratio
   `J / sinh_q^{n-1}` below the conjugate radius under `Ric ≥ -(n-1) r⁻²`
   (DifferentialGeometry, `antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity`).
   No completeness, cover manifold or polar coordinates are needed.

Since `0 < vol B(p, σ) < ∞`, the ratio bound follows. No injectivity radius, completeness or
noncollapsing is assumed.

## Main results

- `ricciTensor_lower_of_curvDerivNorm_le`: `|Rm| ≤ r⁻²` implies `Ric ≥ -(n-1) r⁻²`.
- `coverDensity`, `coverDensity_smul_le`: the Jacobian density of `π` and its ray comparison.
- `lintegral_ball_eq_smul`: the scaling identity for integrals over Euclidean balls.
- `fiberCount_le_doubling`: **Lemma D**.
- `fiberCount_le_doublingConst_mul_fiberCount`: **Corollary D′**: if `d(p, y) < r / 4` and
  `17 r / 16 < R`, then `N_p(r) ≤ 17ⁿ e^{17(n-1)/16} N_y(3r/8)`.
-/

noncomputable section

open Bundle Function Manifold Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates VolumeComparison
open DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **Scaling of integrals over Euclidean balls.** For an additive Haar measure `μ` and
`0 < c`, `∫_{B(0, c σ)} f = cⁿ ∫_{B(0, σ)} f(c ·)`. -/
theorem lintegral_ball_eq_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] (f : F → ℝ≥0∞) {c σ : ℝ} (hc : 0 < c) :
    ∫⁻ w in Metric.ball (0 : F) (c * σ), f w ∂μ =
      ENNReal.ofReal (c ^ Module.finrank ℝ F) *
        ∫⁻ w in Metric.ball (0 : F) σ, f (c • w) ∂μ := by
  have hc0 : c ≠ 0 := hc.ne'
  let e : F ≃ᵐ F := MeasurableEquiv.smul₀ c hc0
  have he : ∀ w, e w = c • w := fun _ => rfl
  have hind : ∀ w : F, (Metric.ball (0 : F) σ).indicator (fun w => f (c • w)) w =
      (Metric.ball (0 : F) (c * σ)).indicator f (e w) := by
    intro w
    rw [he]
    have hmem : c • w ∈ Metric.ball (0 : F) (c * σ) ↔ w ∈ Metric.ball (0 : F) σ := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_lt_mul_iff_right₀ hc
    by_cases hw : w ∈ Metric.ball (0 : F) σ
    · rw [indicator_of_mem hw, indicator_of_mem (hmem.2 hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun h => hw (hmem.1 h))]
  have hmap : Measure.map e μ =
      ENNReal.ofReal |(c ^ Module.finrank ℝ F)⁻¹| • μ :=
    Measure.map_addHaar_smul μ hc0
  have hpow : 0 < c ^ Module.finrank ℝ F := pow_pos hc _
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  simp_rw [hind]
  rw [← lintegral_map_equiv _ e, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hpow.le, abs_of_pos (inv_pos.2 hpow), mul_inv_cancel₀ hpow.ne',
    ENNReal.ofReal_one, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Ricci lower bound from a curvature bound.** If `|Rm| ≤ r⁻²` at `y`, then
`Ric ≥ -(n - 1) r⁻²` at `y`. -/
theorem ricciTensor_lower_of_curvDerivNorm_le
    (g : SmoothRiemannianMetric I M) (y : M) {r : ℝ}
    (hRm : CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹) (v : TangentSpace I y) :
    -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (1 / r) ^ 2) * g.inner y v v ≤
      DifferentialGeometry.Geometry.Curvature.ricciTensor g y v v := by
  have hdef : CheegerGromovCompactness.curvDerivNorm 0 g y =
      Real.sqrt (Tensor0SBundle.normSq0S g y 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At g y)) := by
    unfold CheegerGromovCompactness.curvDerivNorm CheegerGromovCompactness.curvDerivNormSq
    rw [show CheegerGromovCompactness.curvCovDeriv g 0 =
        DifferentialGeometry.Geometry.Curvature.metricRm04 g from rfl,
      DifferentialGeometry.Geometry.Curvature.metricRm04_apply]
  rw [hdef] at hRm
  have hsq : Tensor0SBundle.normSq0S g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At g y) ≤ ((r ^ 2)⁻¹) ^ 2 := by
    set x := Tensor0SBundle.normSq0S g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At g y)
    by_cases hx : 0 ≤ x
    · have h1 := Real.sq_sqrt hx
      nlinarith [Real.sqrt_nonneg x]
    · have : 0 ≤ ((r ^ 2)⁻¹) ^ 2 := sq_nonneg _
      linarith
  have hsec := DifferentialGeometry.PDE.RicciFlow.sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le
    g y hsq
  rw [Real.sqrt_sq (inv_nonneg.2 (sq_nonneg r))] at hsec
  have hric := ricci_lower_of_sectionalBoundedBelowAt g y hsec v
  calc _ = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(r ^ 2)⁻¹) * g.inner y v v := by
        rw [one_div, inv_pow]
        ring
    _ ≤ _ := hric

/-- The **Jacobian density** of the framed exponential map `π = framedExpMap g p` at `w`: the
volume density of the radial Jacobi fields of `normalFrame g p w` in a normal basis, at time
`1`. The area formula reads `∫_M #(π⁻¹ y ∩ U) dvol(y) = ∫_U coverDensity g p`. -/
def coverDensity (g : SmoothRiemannianMetric I M) (p : M) (w : E) : ℝ :=
  Variation.curveDensity g (radialCurve g p (normalFrame g p w))
    (fun i => radialJacobiField g p (normalFrame g p w) (normalBasis g p i)) 1

omit [I.Boundaryless] [T2Space M] in
/-- The Jacobian density is nonnegative. -/
theorem coverDensity_nonneg (g : SmoothRiemannianMetric I M) (p : M) (w : E) :
    0 ≤ coverDensity g p w :=
  Real.sqrt_nonneg _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- A local diffeomorphism on `U` is locally injective on every subset of `U`. -/
theorem isLocallyInjective_domRestrict_of_isLocalDiffeomorphOn {F : E → M} {U V : Set E}
    (hVU : V ⊆ U) (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F U) :
    IsLocallyInjective (V.domRestrict F) := by
  intro x
  obtain ⟨Φ, hxΦ, hFΦ⟩ := hloc ⟨x, hVU x.2⟩
  refine ⟨Subtype.val ⁻¹' Φ.source, Φ.open_source.preimage continuous_subtype_val, hxΦ, ?_⟩
  intro a ha b hb hab
  apply Subtype.ext
  have hab' : Φ a = Φ b := by
    rw [← hFΦ ha, ← hFΦ hb]
    exact hab
  exact Φ.toPartialEquiv.injOn ha hb hab'

/-- **The ray comparison of the Jacobian density.** Under the standing hypotheses of Lemma C,
for `1 ≤ c` and `|c w| < R`, `J(c w) ≤ e^{(n-1) |c w| / r} J(w)`. This is the pointwise
Bishop–Gromov monotonicity of `J / sinh^{n-1}` along the ray through `w`, valid below the
conjugate radius without completeness. -/
theorem coverDensity_smul_le [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r R : ℝ} (hr : 0 < r)
    (hRπ : R < Real.pi / 2 * r)
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal R}))
    (hRm : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹)
    {w : E} {c : ℝ} (hc : 1 ≤ c) (hcw : ‖c • w‖ < R) :
    coverDensity g p (c • w) ≤
      Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (‖c • w‖ / r)) * coverDensity g p w := by
  classical
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [smul_zero, norm_zero, zero_div, mul_zero, Real.exp_zero, one_mul, le_refl]
  have hdomR : ∀ z : E, ‖z‖ < R → normalFrame g p z ∈ expDomain g p :=
    fun z hz => normalFrame_mem_expDomain_of_isCompact g p hcpt hz
  set d : ℕ := Module.finrank ℝ E - 1 with hd
  set q : ℝ := 1 / r with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hc0 : 0 < c := one_pos.trans_le hc
  set a : ℝ := ‖w‖ with ha_def
  have ha : 0 < a := norm_pos_iff.2 hw
  set b : ℝ := c * a with hb_def
  have hb : 0 < b := mul_pos hc0 ha
  have hab : a ≤ b := le_mul_of_one_le_left ha.le hc
  set û : E := a⁻¹ • w with hû_def
  have hû : ‖û‖ = 1 := by
    rw [hû_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne']
  have hwa : w = a • û := by
    rw [hû_def, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hcwb : c • w = b • û := by
    rw [hwa, smul_smul]
  have hbR : b < R := by
    have : ‖c • w‖ = b := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
    rw [← this]
    exact hcw
  have haR : a < R := hab.trans_lt hbR
  set uT : E := normalFrame g p û with huT_def
  have hframe : ∀ t : ℝ, normalFrame g p (t • û) = t • uT := fun t =>
    (normalFrame g p).map_smul t û
  have huT : g.inner p uT uT = 1 := by
    rw [huT_def, normalFrame_inner, real_inner_self_eq_norm_sq, hû, one_pow]
  have hû0 : û ≠ 0 := by
    intro h
    rw [h, norm_zero] at hû
    exact zero_ne_one hû
  have huT0 : uT ≠ 0 := fun h =>
    hû0 ((normalFrame g p).injective (h.trans (map_zero (normalFrame g p)).symm))
  have hnorm_t : ∀ t : ℝ, 0 < t → ‖t • û‖ = t := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.le, hû, mul_one]
  have hdomt : ∀ t : ℝ, 0 < t → t < R →
      (show TangentSpace I p from t • uT) ∈ expDomain g p := fun t ht htR => by
    rw [← hframe]
    exact hdomR _ ((hnorm_t t ht).trans_lt htR)
  obtain ⟨v, hON, hperp'⟩ := exists_perp_pos g p uT (by rw [huT]; norm_num)
  have hperp : ∀ i, g.inner p uT (v i) = 0 := by
    intro i
    rw [g.symm]
    exact hperp' i
  have hLI : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro κ hκ i
    have h := congrArg (fun x : E => g.inner p x (v i)) hκ
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, hON, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero,
      zero_apply] at h
    exact h
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := normalBasis g p
  let C : ℝ := |(Tensor.Coordinates.chartModelBasis E).det B|
  let N : ℝ := paramDensity g
    (fun x : E => expMap g p (show TangentSpace I p from x)) 0
  let Dt : ℝ → ℝ := fun t =>
    Variation.curveDensity g (radialCurve g p uT) (fun i => radialJacobiField g p uT (v i)) t
  have hscale : ∀ t : ℝ, 0 < t → t < R →
      coverDensity g p (t • û) * t ^ d = C * N * Dt t := by
    intro t ht htR
    have hdom := hdomt t ht htR
    have h1 : coverDensity g p (t • û) = C *
        Variation.curveDensity g (radialCurve g p (t • uT))
          (fun i => radialJacobiField g p (t • uT)
            (Tensor.Coordinates.chartModelBasis E i)) 1 := by
      unfold coverDensity
      rw [hframe t]
      exact curveDensity_radialJacobiField_basis g p (t • uT) hdom
        (Tensor.Coordinates.chartModelBasis E) B
    have h2 := paramDensity_expMap_eq_curveDensity g p (t • uT) hdom
    have h3 := paramDensity_expMap_smul_mul_pow_of_orthonormal g p uT v hON hperp t hdom
    rw [abs_of_pos ht] at h3
    rw [h1, ← h2]
    calc C * paramDensity g (fun x : E => expMap g p (show TangentSpace I p from x))
          (t • uT) * t ^ d =
        C * (paramDensity g (fun x : E => expMap g p (show TangentSpace I p from x))
          (t • uT) * t ^ d) := by ring
      _ = C * (N * Dt t) := by rw [h3]
      _ = C * N * Dt t := by ring
  have hCN : 0 ≤ C * N := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hanti := antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity g p uT huT0
    v hLI hperp (Fintype.card_fin _) q R hq0
    (fun t ht => hdomt t ht.1 ht.2)
    (fun t ht => by
      rw [← hframe]
      exact injective_mfderiv_expMap_of_curvDerivNorm_le g p hr hRπ hcpt hRm
        ((hnorm_t t ht.1).trans_lt ht.2))
    (fun t ht => by
      have hdist : riemannianEDistOf g p (radialCurve g p uT t) < ENNReal.ofReal R := by
        have hle := riemannianEDistOf_expMap_le g p _ (hdomt t ht.1 ht.2)
        refine (show riemannianEDistOf g p (radialCurve g p uT t) ≤ _ from hle).trans_lt ?_
        have hnorm : Real.sqrt (g.inner p (t • uT) (t • uT)) = t := by
          rw [← hframe, normalFrame_sqrt, hnorm_t t ht.1]
        rw [hnorm]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.1.trans ht.2)).2 ht.2
      exact ricciTensor_lower_of_curvDerivNorm_le g _ (hRm _ hdist) _)
  have hratio : Dt b / hyperbolicDensity q d b ≤ Dt a / hyperbolicDensity q d a := by
    have h := hanti ⟨ha, haR⟩ ⟨hb, hbR⟩ hab
    simpa only [huT, Real.sqrt_one, mul_one] using h
  have hHa : 0 < hyperbolicDensity q d a := hyperbolicDensity_pos hq0 ha
  have hHb : 0 < hyperbolicDensity q d b := hyperbolicDensity_pos hq0 hb
  have hcross : Dt b * hyperbolicDensity q d a ≤ Dt a * hyperbolicDensity q d b :=
    (div_le_div_iff₀ hHb hHa).1 hratio
  have hJa := hscale a ha haR
  have hJb := hscale b hb hbR
  have hJw : coverDensity g p w = coverDensity g p (a • û) := by rw [← hwa]
  have hJcw : coverDensity g p (c • w) = coverDensity g p (b • û) := by rw [hcwb]
  have hJa0 : 0 ≤ coverDensity g p (a • û) := coverDensity_nonneg g p _
  -- `a^d ≤ sinh_q(a)^d` and `sinh_q(b)^d ≤ b^d e^{d q b}`
  have hlowA : a ^ d ≤ hyperbolicDensity q d a :=
    pow_le_pow_left₀ ha.le (hyperbolicSn_ge_self hq0 ha.le) d
  have hupB : hyperbolicDensity q d b ≤ b ^ d * Real.exp ((d : ℝ) * (q * b)) := by
    have hsn : hyperbolicSn q b ≤ b * Real.exp (q * b) := hyperbolicSn_le_mul_exp hq0
    have hsn0 : 0 ≤ hyperbolicSn q b := (hyperbolicSn_ge_self hq0 hb.le).trans' hb.le
    calc hyperbolicDensity q d b = hyperbolicSn q b ^ d := rfl
      _ ≤ (b * Real.exp (q * b)) ^ d := pow_le_pow_left₀ hsn0 hsn d
      _ = b ^ d * Real.exp ((d : ℝ) * (q * b)) := by rw [mul_pow, Real.exp_nat_mul]
  have hkey : coverDensity g p (b • û) * (b ^ d * hyperbolicDensity q d a) ≤
      (Real.exp ((d : ℝ) * (q * b)) * coverDensity g p (a • û)) *
        (b ^ d * hyperbolicDensity q d a) := by
    calc coverDensity g p (b • û) * (b ^ d * hyperbolicDensity q d a) =
          (coverDensity g p (b • û) * b ^ d) * hyperbolicDensity q d a := by ring
      _ = (C * N) * (Dt b * hyperbolicDensity q d a) := by rw [hJb]; ring
      _ ≤ (C * N) * (Dt a * hyperbolicDensity q d b) :=
          mul_le_mul_of_nonneg_left hcross hCN
      _ = (coverDensity g p (a • û) * a ^ d) * hyperbolicDensity q d b := by rw [hJa]; ring
      _ ≤ (coverDensity g p (a • û) * hyperbolicDensity q d a) *
            (b ^ d * Real.exp ((d : ℝ) * (q * b))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlowA hJa0) hupB hHb.le
          exact mul_nonneg hJa0 hHa.le
      _ = (Real.exp ((d : ℝ) * (q * b)) * coverDensity g p (a • û)) *
            (b ^ d * hyperbolicDensity q d a) := by ring
  have hpos : 0 < b ^ d * hyperbolicDensity q d a := mul_pos (pow_pos hb d) hHa
  have hfinal := le_of_mul_le_mul_right hkey hpos
  have hqb : q * b = ‖c • w‖ / r := by
    rw [hq, norm_smul, Real.norm_of_nonneg hc0.le]
    ring
  rw [hJcw, hJw, ← hqb]
  exact hfinal

/-- **Lemma D (doubling of fibre counts).** Let the closure of `B(p, R)` be compact, let
`|Rm| ≤ r⁻²` on `B(p, R)`, and let `R < (π / 2) r`. If `0 < s ≤ 2ρ` and `ρ + s / 2 < R`, then
`N_p(ρ) ≤ (2ρ/s + 1)ⁿ e^{(n-1)(ρ + s/2)/r} N_p(s)`, where `N_p(ρ)` counts the lifts of `p` of
norm `< ρ` under the framed exponential map. No injectivity radius, completeness or
noncollapsing is assumed. -/
theorem fiberCount_le_doubling [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r R : ℝ} (hr : 0 < r)
    (hRπ : R < Real.pi / 2 * r)
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal R}))
    (hRm : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹)
    {ρ s : ℝ} (hs : 0 < s) (hsρ : s ≤ 2 * ρ) (hρR : ρ + s / 2 < R) :
    (fiberCount g p p ρ : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * ρ / s + 1) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((ρ + s / 2) / r))) *
        (fiberCount g p p s : ℝ≥0∞) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set σ : ℝ := s / 2 with hσ_def
  have hσ : 0 < σ := by positivity
  have hσρ : σ ≤ ρ := by rw [hσ_def]; linarith
  have hρ : 0 < ρ := hσ.trans_le hσρ
  have hsσ : σ + σ = s := by rw [hσ_def]; ring
  have hσR : σ + σ < R := by linarith
  have hdomR : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p := by
    intro z hz
    exact normalFrame_mem_expDomain_of_isCompact g p hcpt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le g p hr hRπ hcpt hRm
  have hdomU : ∀ {ρ' : ℝ}, ρ' ≤ R →
      ∀ w ∈ Metric.ball (0 : E) ρ', normalFrame g p w ∈ expDomain g p :=
    fun hρ' w hw => hdomR w (Metric.ball_subset_ball hρ' hw)
  have hinjU : ∀ {ρ' : ℝ}, ρ' ≤ R →
      IsLocallyInjective ((Metric.ball (0 : E) ρ').domRestrict (framedExpMap g p)) :=
    fun hρ' => isLocallyInjective_domRestrict_of_isLocalDiffeomorphOn
      (Metric.ball_subset_ball hρ') hloc
  set μ : Measure M := riemannianVolumeMeasure I M g with hμ
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  set B : Set M := {y | riemannianEDistOf g p y < ENNReal.ofReal σ} with hB_def
  have hBopen : IsOpen B := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hBmeas : MeasurableSet B := hBopen.measurableSet
  have hpB : p ∈ B := by
    change riemannianEDistOf g p p < ENNReal.ofReal σ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hσ
  have hB0 : μ B ≠ 0 := hBopen.measure_ne_zero μ ⟨p, hpB⟩
  have hBtop : μ B ≠ ⊤ := by
    have hsub : B ⊆ closure {y | riemannianEDistOf g p y < ENNReal.ofReal R} := by
      intro y hy
      apply subset_closure
      exact (show riemannianEDistOf g p y < ENNReal.ofReal σ from hy).trans
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    exact ((measure_mono hsub).trans_lt hcpt.measure_lt_top).ne
  let V : ℝ → ℝ≥0∞ := fun ρ' =>
    ∫⁻ w in Metric.ball (0 : E) ρ', ENNReal.ofReal (coverDensity g p w)
  -- Step 1: the area formula and (F1)
  have h1 : (fiberCount g p p ρ : ℝ≥0∞) * μ B ≤ V (ρ + σ) := by
    have hfit : ρ + σ < R := hρR
    exact mul_riemannianVolumeMeasure_le_lintegral_curveDensity_framedExpMap g p
      measurableSet_ball (hdomU hfit.le) (hinjU hfit.le) hBmeas
      (fun y hy => fiberCount_le_fiberCount_of_dist_lt g hy hfit hdomR hloc)
  -- Step 2: the area formula, (F2) and the radial distance bound
  have h2 : V σ ≤ (fiberCount g p p s : ℝ≥0∞) * μ B := by
    have hσR' : σ ≤ R := by linarith
    have harea := lintegral_encard_fiber_framedExpMap_eq_lintegral_curveDensity g p
      (measurableSet_ball (x := (0 : E)) (ε := σ)) (hdomU hσR') (hinjU hσR')
    change ∫⁻ y, (fiberCount g p y σ : ℝ≥0∞) ∂μ = V σ at harea
    rw [← harea]
    have hsupp : support (fun y => (fiberCount g p y σ : ℝ≥0∞)) ⊆ B := by
      intro y hy
      by_contra hyB
      apply hy
      have hzero : fiberCount g p y σ = 0 :=
        fiberCount_eq_zero_of_le_dist g p y (hdomU hσR') (not_lt.1 hyB)
      simp only [hzero, ENat.toENNReal_zero]
    rw [← setLIntegral_eq_of_support_subset hsupp]
    calc ∫⁻ y in B, (fiberCount g p y σ : ℝ≥0∞) ∂μ ≤
          ∫⁻ _ in B, (fiberCount g p p s : ℝ≥0∞) ∂μ := by
          refine setLIntegral_mono' hBmeas fun y hy => ENat.toENNReal_mono ?_
          have h := fiberCount_le_fiberCount_center_of_dist_lt g hy hσR hdomR hloc
          rwa [hsσ] at h
      _ = _ := setLIntegral_const B _
  -- Step 3: the scaling form of Bishop–Gromov on Euclidean balls
  set c : ℝ := (ρ + σ) / σ with hc_def
  have hc1 : 1 ≤ c := by
    rw [hc_def, le_div_iff₀ hσ]
    linarith
  have hc0 : 0 < c := one_pos.trans_le hc1
  have hcσ : c * σ = ρ + σ := by
    rw [hc_def]
    field_simp
  have hcval : c = 2 * ρ / s + 1 := by
    rw [hc_def, hσ_def]
    field_simp
  set K : ℝ := Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((ρ + σ) / r)) with hK_def
  have h3 : V (ρ + σ) ≤ ENNReal.ofReal (c ^ Module.finrank ℝ E * K) * V σ := by
    have hscale := lintegral_ball_eq_smul (volume : Measure E)
      (fun w => ENNReal.ofReal (coverDensity g p w)) (σ := σ) hc0
    rw [hcσ] at hscale
    change V (ρ + σ) = _ at hscale
    rw [hscale, ENNReal.ofReal_mul (pow_pos hc0 _).le, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
    have hwσ : ‖w‖ < σ := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    have hcw : ‖c • w‖ < ρ + σ := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le, ← hcσ]
      exact mul_lt_mul_of_pos_left hwσ hc0
    have hray := coverDensity_smul_le g p hr hRπ hcpt hRm hc1 (hcw.trans hρR)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    refine hray.trans (mul_le_mul_of_nonneg_right ?_ (coverDensity_nonneg g p w))
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right hcw.le hr.le
  -- conclusion: cancel `vol B(p, σ) ∈ (0, ∞)`
  have hchain : (fiberCount g p p ρ : ℝ≥0∞) * μ B ≤
      (ENNReal.ofReal (c ^ Module.finrank ℝ E * K) * (fiberCount g p p s : ℝ≥0∞)) * μ B := by
    calc (fiberCount g p p ρ : ℝ≥0∞) * μ B ≤ V (ρ + σ) := h1
      _ ≤ ENNReal.ofReal (c ^ Module.finrank ℝ E * K) * V σ := h3
      _ ≤ ENNReal.ofReal (c ^ Module.finrank ℝ E * K) *
          ((fiberCount g p p s : ℝ≥0∞) * μ B) := mul_le_mul_right h2 _
      _ = _ := by rw [mul_assoc]
  have hfinal := (ENNReal.mul_le_mul_iff_left hB0 hBtop).1 hchain
  rw [← hcval]
  exact hfinal

/-- **Corollary D′ (the normalized lower bound).** Under the hypotheses of Lemma D with
`17 r / 16 < R`, every `y` with `d(p, y) < r / 4` satisfies
`N_p(r) ≤ 17ⁿ e^{17(n-1)/16} N_y(3r/8)`. -/
theorem fiberCount_le_doublingConst_mul_fiberCount [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r R : ℝ} (hr : 0 < r)
    (hRπ : R < Real.pi / 2 * r) (hR : 17 / 16 * r < R)
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal R}))
    (hRm : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹)
    {y : M} (hy : riemannianEDistOf g p y < ENNReal.ofReal (r / 4)) :
    (fiberCount g p p r : ℝ≥0∞) ≤
      ENNReal.ofReal (17 ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (17 / 16))) *
        (fiberCount g p y (3 * r / 8) : ℝ≥0∞) := by
  have hD := fiberCount_le_doubling g p hr hRπ hcpt hRm (ρ := r) (s := r / 8)
    (by positivity) (by linarith) (by linarith)
  have hconst : (2 * r / (r / 8) + 1) ^ Module.finrank ℝ E *
      Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((r + r / 8 / 2) / r)) =
      17 ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (17 / 16)) := by
    have h17 : 2 * r / (r / 8) + 1 = 17 := by
      field_simp
      ring
    have h1716 : (r + r / 8 / 2) / r = 17 / 16 := by
      field_simp
      ring
    rw [h17, h1716]
  rw [hconst] at hD
  have hdomR : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p := by
    intro z hz
    exact normalFrame_mem_expDomain_of_isCompact g p hcpt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le g p hr hRπ hcpt hRm
  have hF1 := fiberCount_le_fiberCount_of_dist_lt g (ρ := r / 8) hy (by linarith) hdomR hloc
  have h38 : r / 8 + r / 4 = 3 * r / 8 := by ring
  rw [h38] at hF1
  exact hD.trans (mul_le_mul_right (ENat.toENNReal_mono hF1) _)

end RicciFlow.Geometry.ChartCutoff
