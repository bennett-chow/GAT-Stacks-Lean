/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted), adapting Peng Lu's (Codex-assisted) Moser chain
-/
import RicciFlow.Analysis.Integration.Measure.Rademacher
import RicciFlow.Geometry.Operator.Gradient.ReferenceLipschitzBound
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import RicciFlow.Analysis.Parabolic.Moser.DampedInnerCylinderGain
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff
import RicciFlow.Analysis.Parabolic.Moser.InnerCylinderMoment
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerReferenceEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerLocalEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Parabolic.Moser.CompactCylinderMoments
import RicciFlow.Analysis.Parabolic.Moser.DyadicCylinderCosts
import RicciFlow.Analysis.Parabolic.Moser.NormalizedNestedIteration
import RicciFlow.Analysis.Parabolic.Moser.NormalizedCylinderGain
import RicciFlow.Analysis.Parabolic.Moser.CompactL1Absorption
import RicciFlow.Analysis.Parabolic.Moser.AbsorptionCylinderCosts
import RicciFlow.Analysis.Parabolic.Moser.RegularizationBounds
import RicciFlow.Analysis.Parabolic.Subsolution.Damping
import RicciFlow.Analysis.Parabolic.Moser.CutoffLocalization
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import RicciFlow.Analysis.Parabolic.Moser.ReferenceMovingLintegral
import RicciFlow.Analysis.Parabolic.Moser.ReferenceMovingMoment
import RicciFlow.Analysis.Parabolic.Moser.StandardScaleCoefficients
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization

/-!
# The local Moser mean value without connectedness

Peng Lu's local `L¹ → L^∞` mean-value chain (`RicciFlow.Analysis.Parabolic`, modules
`Moser/DampedBallCylinderGain` … `Moser/LocalStandardScaleMeanValue`) is stated under
`[PreconnectedSpace M]`. Its proofs use connectedness only once: the intrinsic distance cutoff
`RicciFlow.Geometry.Metric.exists_compact_ball_distance_cutoff` turns the Riemannian extended
distance into a metric (`riemannianEDistOf_ne_top`).

This file removes that hypothesis (adaptation A2 of
the project notes).

* `exists_compact_ball_distance_cutoff`: the cutoff, built from the truncated distance
  `min(d_g(o, ·), R)`, which is `1`-Lipschitz for the extended distance on any manifold. Its
  inner-ball clause is stated with the extended distance.
* `damped_ball_cylinder_gain`, `damped_dyadic_cylinder_moment_gain`, `damped_ball_l2_mean_value`,
  `damped_ball_l1_mean_value`, `nonnegative_ball_l1_mean_value`,
  `local_nonnegative_ball_l1_mean_value`, `local_standard_scale_nonnegative_mean_value`:
  verbatim copies of the originals of the same name in `RicciFlow.Analysis.Parabolic`, with
  `[PreconnectedSpace M]` dropped. The only edit is in `damped_ball_cylinder_gain`, which calls
  the cutoff above (two lines).

The statements are otherwise identical, so every consumer of the originals can switch to these.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.Parabolic.Moser
open DifferentialGeometry.Geometry.Riemannian
open scoped NNReal ENNReal

namespace RicciFlow.Analysis.Parabolic.CompactBall

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Cutoff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The truncated distance `min(d_g(o, x), R)`, as a real number, is `1`-Lipschitz for the
extended distance `d_g`; no connectedness is needed. -/
theorem abs_truncDist_sub_le (g : SmoothRiemannianMetric I M) (o : M) {R : ℝ} (x y : M)
    (hxy : riemannianEDistOf g x y ≠ ⊤) :
    |(min (riemannianEDistOf g o x) (ENNReal.ofReal R)).toReal -
        (min (riemannianEDistOf g o y) (ENNReal.ofReal R)).toReal| ≤
      (riemannianEDistOf g x y).toReal := by
  have key : ∀ a b : M, riemannianEDistOf g a b ≠ ⊤ →
      (min (riemannianEDistOf g o a) (ENNReal.ofReal R)).toReal ≤
        (min (riemannianEDistOf g o b) (ENNReal.ofReal R)).toReal +
          (riemannianEDistOf g a b).toReal := by
    intro a b hab
    have htri : riemannianEDistOf g o a ≤
        riemannianEDistOf g o b + riemannianEDistOf g b a :=
      riemannianEDistOf_triangle g o b a
    rw [riemannianEDistOf_comm g b a] at htri
    have hmin : min (riemannianEDistOf g o a) (ENNReal.ofReal R) ≤
        min (riemannianEDistOf g o b) (ENNReal.ofReal R) + riemannianEDistOf g a b := by
      rcases le_total (riemannianEDistOf g o b) (ENNReal.ofReal R) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans htri
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans le_self_add
    have hfin : min (riemannianEDistOf g o b) (ENNReal.ofReal R) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hab⟩) hmin
    rwa [ENNReal.toReal_add hfin hab] at h2
  have hyx : riemannianEDistOf g y x ≠ ⊤ := by rwa [riemannianEDistOf_comm]
  have h1 := key x y hxy
  have h2 := key y x hyx
  rw [riemannianEDistOf_comm g y x] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **Compact intrinsic distance cutoff without connectedness.** The clipped affine profile of
the truncated distance `min(d_g(o, ·), R)` is one on the inner closed ball, has compact support
in the outer closed ball, is Lipschitz for the extended distance with constant `(R - r)⁻¹`, and
has squared gradient at most `(R - r)⁻²`. This is
`RicciFlow.Geometry.Metric.exists_compact_ball_distance_cutoff` without the hypothesis
`[PreconnectedSpace M]`; the inner-ball clause is stated for the extended distance (the original
uses `toReal`, which equals `0` at infinite distance). -/
theorem exists_compact_ball_distance_cutoff
    (g : SmoothRiemannianMetric I M) (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hcompact : IsCompact {x : M | riemannianEDistOf g o x ≤ ENNReal.ofReal R}) :
    ∃ w : M → ℝ,
      (∀ x, w x ∈ Icc 0 1) ∧
      (∀ x, riemannianEDistOf g o x ≤ ENNReal.ofReal r → w x = 1) ∧
      tsupport w ⊆ {x : M | riemannianEDistOf g o x ≤ ENNReal.ofReal R} ∧
      HasCompactSupport w ∧
      (∀ α : M, LocallyLipschitzOn (extChartAt I α).target
        (w ∘ (extChartAt I α).symm)) ∧
      (∀ x y, edist (w x) (w y) ≤ ENNReal.ofReal ((R - r)⁻¹) * riemannianEDistOf g x y) ∧
      (∀ x, g.inner x (gradientFun g w x) (gradientFun g w x) ≤ (R - r)⁻¹ ^ 2) := by
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hc : 0 < (R - r)⁻¹ := inv_pos.mpr hgap
  let D : M → ℝ := fun x => (min (riemannianEDistOf g o x) (ENNReal.ofReal R)).toReal
  let f : M → ℝ := fun x => (R - D x) * (R - r)⁻¹
  let w : M → ℝ := fun x => max (min (f x) 1) 0
  have hclip : ∀ a b : ℝ, |max (min a 1) 0 - max (min b 1) 0| ≤ |a - b| := by
    intro a b
    have h1 : |min a 1 - min b 1| ≤ |a - b| := abs_min_sub_min_le_max a 1 b 1 |>.trans
      (by simp)
    exact (abs_max_sub_max_le_max (min a 1) 0 (min b 1) 0).trans (by simpa using h1)
  have hw : ∀ x y,
      edist (w x) (w y) ≤ ENNReal.ofReal ((R - r)⁻¹) * riemannianEDistOf g x y := by
    intro x y
    by_cases hxy : riemannianEDistOf g x y = ⊤
    · rw [hxy, ENNReal.mul_top (by simpa using hc)]
      exact le_top
    · rw [edist_dist, Real.dist_eq]
      have hD := abs_truncDist_sub_le g o (R := R) x y hxy
      have hf : |f x - f y| = (R - r)⁻¹ * |D x - D y| := by
        rw [show f x - f y = (D y - D x) * (R - r)⁻¹ by ring, abs_mul, abs_of_pos hc,
          abs_sub_comm]
        ring
      calc ENNReal.ofReal |w x - w y| ≤ ENNReal.ofReal ((R - r)⁻¹ *
            (riemannianEDistOf g x y).toReal) := by
            apply ENNReal.ofReal_le_ofReal
            refine (hclip (f x) (f y)).trans ?_
            rw [hf]
            exact mul_le_mul_of_nonneg_left hD hc.le
        _ = ENNReal.ofReal ((R - r)⁻¹) * riemannianEDistOf g x y := by
            rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hxy]
  have hDle : ∀ x, D x ≤ R := by
    intro x
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (min_le_right (riemannianEDistOf g o x) (ENNReal.ofReal R))
    rwa [ENNReal.toReal_ofReal (hr.trans hrR.le)] at h
  have hsupp : Function.support w ⊆ {x : M | riemannianEDistOf g o x ≤ ENNReal.ofReal R} := by
    intro x hx
    by_contra hn
    apply hx
    have hlt : ENNReal.ofReal R < riemannianEDistOf g o x := lt_of_not_ge hn
    have hDx : D x = R := by
      change (min (riemannianEDistOf g o x) (ENNReal.ofReal R)).toReal = R
      rw [min_eq_right hlt.le, ENNReal.toReal_ofReal (hr.trans hrR.le)]
    have hf0 : f x = 0 := by simp only [f, hDx, sub_self, zero_mul]
    simp only [w, hf0, min_eq_left zero_le_one, max_self]
  have hclosed : IsClosed {x : M | riemannianEDistOf g o x ≤ ENNReal.ofReal R} :=
    DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf g o R
  have hsupport : tsupport w ⊆ {x : M | riemannianEDistOf g o x ≤ ENNReal.ofReal R} :=
    closure_minimal hsupp hclosed
  let L : ℝ≥0 := ⟨(R - r)⁻¹, hc.le⟩
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal ((R - r)⁻¹) := ENNReal.ofReal_coe_nnreal.symm
  have hw' : ∀ x y, edist (w x) (w y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
    rw [hL]; exact hw
  refine ⟨w, ?_, ?_, hsupport, hcompact.of_isClosed_subset (isClosed_tsupport w) hsupport,
    Analysis.Integration.Measure.locallyLipschitzOn_chart_of_distance_bound g hw', hw, ?_⟩
  · intro x
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  · intro x hx
    have hDx : D x ≤ r := by
      have hm : min (riemannianEDistOf g o x) (ENNReal.ofReal R) ≤ ENNReal.ofReal r :=
        (min_le_left _ _).trans hx
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rwa [ENNReal.toReal_ofReal hr] at h
    have hf1 : 1 ≤ f x := by
      simp only [f]
      rw [← div_eq_mul_inv, le_div_iff₀ hgap]
      linarith only [hDx]
    simp only [w, min_eq_right hf1, max_eq_left zero_le_one]
  · intro x
    have h := RicciFlow.Geometry.Operator.gradient_sq_le_of_reference_lipschitz
      g g zero_lt_one (fun _ _ => by rw [one_mul]) hw' x
    change _ ≤ (L : ℝ) ^ 2
    simpa only [one_mul] using h

end Cutoff

section Chain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Without `PreconnectedSpace`.** A copy of
`RicciFlow.Analysis.Parabolic.damped_ball_cylinder_gain`,
whose proof uses connectedness only through the distance cutoff; that call is replaced by
`exists_compact_ball_distance_cutoff` above.

Actual inner-ball higher moments follow from the damped subsolution,
local geometric Sobolev input and metric comparisons. The intrinsic spatial
cutoff and smooth temporal cutoff are constructed, and their radius/time-gap
costs are explicit. No cutoff, energy bound or gained integrability is assumed. -/
theorem damped_ball_cylinder_gain
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c C L p θ ν S κ : ℝ} (hac : a < c) (hcb : c ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hp : 1 ≤ p) (hθ : 0 ≤ θ)
    (hν : 2 < ν) (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M q) ^ ((ν - 2) / ν) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    IntegrableOn (fun z : ℝ × M => u z.1 z.2 ^ (p * (2 + 4 / ν)))
      (Icc c b ×ˢ riemannianClosedBallOf q o r)
      (volume.prod (riemannianVolumeMeasure I M q)) ∧
    (∫ z in Icc c b ×ˢ riemannianClosedBallOf q o r, u z.1 z.2 ^ (p * (2 + 4 / ν))
      ∂volume.prod (riemannianVolumeMeasure I M q)) ≤
      S * (1 / 2 + κ * (b - a)) *
        ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
          (2 * (C * (R - r)⁻¹ ^ 2 + timeCutoffDerivConstant / (c - a))) *
          Real.sqrt (L ^ Module.finrank ℝ E) *
            (∫ t in a..b, ∫ x in riemannianClosedBallOf q o R, (u t x ^ p) ^ 2
              ∂riemannianVolumeMeasure I M q)) ^ (1 + 2 / ν) := by
  obtain ⟨w, hw01, hwone, hwK, _, hw, _, hwgrad⟩ :=
    exists_compact_ball_distance_cutoff q o hr hrR hK
  have hB : 0 ≤ C * (R - r)⁻¹ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
  have hD : 0 ≤ timeCutoffDerivConstant / (c - a) :=
    div_nonneg timeCutoffDerivConstant_nonneg (sub_nonneg.mpr hac.le)
  have hgrad (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ tsupport w) :
      (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ≤ C * (R - r)⁻¹ ^ 2 :=
    (inner_gradFun_le_of_metric_lower_bound q (g t) w x C (hlower t ht x (hwK hx))).trans
      (mul_le_mul_of_nonneg_left (hwgrad x) hC.le)
  have hinner : MeasurableSet (riemannianClosedBallOf q o r) :=
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o r).measurableSet
  apply damped_power_inner_cylinder_gain q g (hac.le.trans hcb) hg hC hL hp hθ hB hD hν hS hκ
    hU hsob w hw (fun x => (hw01 x).1) (fun x => (hw01 x).2) (hwK.trans hKU)
    hK hwK u du hu hdu hd hpos hlower hupper
    (fun t ht x hx => hheat t ht x (hwK hx)) (fun t ht x hx => hvol t ht x (hwK hx)) hgrad
    (contDiff_timeCutoff a c).continuous.continuousOn
    (contDiff_timeCutoffDeriv a c).continuous.continuousOn
    (fun t _ => hasDerivAt_timeCutoff a c t) (timeCutoff_eq_zero a hac)
    (fun t _ => timeCutoff_mem_Icc a c t) (fun t _ => timeCutoffDeriv_le hac t)
    ⟨hac.le, hcb⟩ hinner (fun _ ht => timeCutoff_eq_one_of_le hac ht.1)
  intro x hx
  exact hwone x hx

/-- **Without `PreconnectedSpace`.** A verbatim copy of
`RicciFlow.Analysis.Parabolic.damped_dyadic_cylinder_moment_gain`,
whose proof uses connectedness only through the distance cutoff.

The actual positive damped PDE produces all moments and the geometric
recurrence on one explicit nested-cylinder sequence. All energy, cutoff and
integrability inputs are discharged; the local smooth-test Sobolev inequality
remains the stated geometric input. -/
theorem damped_dyadic_cylinder_moment_gain
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c C L θ ν S κ : ℝ} (hac : a < c) (hcb : c ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ)
    (hν : 2 < ν) (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M q) ^ ((ν - 2) / ν) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let γ := 1 + 2 / ν
    let A := (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (4 * C / (R - r) ^ 2 + 2 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)
    let Q := fun k => Icc (moserTimeLevel a c k) b ×ˢ
      riemannianClosedBallOf q o (moserUpperTimeLevel r R k)
    let m := fun k => ∫ z in Q k, u z.1 z.2 ^ (2 * γ ^ k)
      ∂volume.prod (riemannianVolumeMeasure I M q)
    ∀ k : ℕ, IntegrableOn (fun z : ℝ × M => u z.1 z.2 ^ (2 * γ ^ k)) (Q k)
        (volume.prod (riemannianVolumeMeasure I M q)) ∧ 0 ≤ m k ∧
      m (k + 1) ≤ S * (1 / 2 + κ * (b - a)) * ((A * 16 ^ k) * m k) ^ γ := by
  dsimp only
  let γ : ℝ := 1 + 2 / ν
  let a' := moserTimeLevel a c
  let R' := moserUpperTimeLevel r R
  have hab : a ≤ b := hac.le.trans hcb
  have hγ : 1 ≤ γ := by
    dsimp [γ]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (show 0 ≤ ν by linarith)]
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  have hat (k : ℕ) : a ≤ a' k := moserTimeLevel_le hac k
  have htb (k : ℕ) : a' k ≤ b := (moserTimeLevel_lt hac k).le.trans hcb
  have hR (k : ℕ) : R' k ≤ R := moserUpperTimeLevel_le hrR k
  have hr' (k : ℕ) : 0 ≤ R' k := hr.trans (moserUpperTimeLevel_lt hrR k).le
  have hball (k : ℕ) : riemannianClosedBallOf q o (R' k) ⊆
      riemannianClosedBallOf q o R := fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hR k))
  have hcompact (k : ℕ) : IsCompact (riemannianClosedBallOf q o (R' k)) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (R' k)) (hball k)
  have htime (k : ℕ) : Icc (a' k) b ⊆ Icc a b := fun _ ht => ⟨(hat k).trans ht.1, ht.2⟩
  have htimeo (k : ℕ) : Ioo (a' k) b ⊆ Ioo a b := fun _ ht =>
    ⟨(hat k).trans_lt ht.1, ht.2⟩
  have hm (k : ℕ) := compact_cylinder_power_integral q (htb k)
    (show 0 ≤ 2 * γ ^ k by positivity) (hcompact k)
    (hu.continuousOn.mono (fun z hz => ⟨htime k hz.1, mem_univ z.2⟩))
  intro k
  have hp : 1 ≤ γ ^ k := one_le_pow₀ hγ
  have hpnon : 0 ≤ γ ^ k := (zero_lt_one.trans_le hp).le
  have hstep := damped_ball_cylinder_gain q g (moserTimeLevel_lt_succ hac k) (htb (k + 1))
    (hg.mono (htime k)) hC hL hp hθ hν hS hκ hU hsob o (hr' (k + 1))
    (moserUpperTimeLevel_succ_lt hrR k) (hcompact k) ((hball k).trans hKU)
    u du (hu.mono (prod_mono (htime k) Subset.rfl))
    (hdu.mono (prod_mono (htimeo k) Subset.rfl))
    (fun t ht => hd t (htimeo k ht)) (fun t ht => hpos t (htime k ht))
    (fun t ht x hx => hlower t (htime k ht) x (hball k hx))
    (fun t ht x hx => hupper t (htime k ht) x (hball k hx))
    (fun t ht x hx => hheat t (htimeo k ht) x (hball k hx))
    (fun t ht x hx => hvol t (htimeo k ht) x (hball k hx))
  have hexp : γ ^ k * (2 + 4 / ν) = 2 * γ ^ (k + 1) := by
    rw [pow_succ]; dsimp [γ]; ring
  rw [hexp] at hstep
  have hmass : (∫ t in a' k..b, ∫ x in riemannianClosedBallOf q o (R' k),
      (u t x ^ (γ ^ k)) ^ 2 ∂riemannianVolumeMeasure I M q) =
      ∫ z in Icc (a' k) b ×ˢ riemannianClosedBallOf q o (R' k), u z.1 z.2 ^ (2 * γ ^ k)
        ∂volume.prod (riemannianVolumeMeasure I M q) := by
    rw [(hm k).2]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t
    intro ht
    rw [uIoc_of_le (htb k)] at ht
    apply setIntegral_congr_fun (hcompact k).measurableSet
    intro x _
    dsimp only
    rw [← Real.rpow_natCast (u t x ^ (γ ^ k)) 2,
      ← Real.rpow_mul (hpos t (htime k ⟨ht.1.le, ht.2⟩) x).le]
    congr 1
    ring
  rw [hmass] at hstep
  have hnon : 0 ≤ ∫ z in Icc (a' k) b ×ˢ riemannianClosedBallOf q o (R' k),
      u z.1 z.2 ^ (2 * γ ^ k) ∂volume.prod (riemannianVolumeMeasure I M q) := by
    apply setIntegral_nonneg (measurableSet_Icc.prod (hcompact k).measurableSet)
    intro z hz
    exact Real.rpow_nonneg (hpos z.1 (htime k hz.1) z.2).le _
  refine ⟨(hm k).1, hnon, hstep.2.trans ?_⟩
  have hcost := dyadic_cylinder_cutoff_cost (r := r) (R := R) hac hC.le k
  have hfac : 0 ≤ Real.sqrt (C ^ Module.finrank ℝ E) * L :=
    mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hL)
  have hcost' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hfac)
      (Real.sqrt_nonneg (L ^ Module.finrank ℝ E))) hnon
  have hbase : 0 ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (C * (R' k - R' (k + 1))⁻¹ ^ 2 +
        timeCutoffDerivConstant / (a' (k + 1) - a' k))) *
      Real.sqrt (L ^ Module.finrank ℝ E) *
      (∫ z in Icc (a' k) b ×ˢ riemannianClosedBallOf q o (R' k), u z.1 z.2 ^ (2 * γ ^ k)
        ∂volume.prod (riemannianVolumeMeasure I M q)) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg hfac ?_) (Real.sqrt_nonneg _)) hnon
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hC.le (sq_nonneg _))
      (div_nonneg timeCutoffDerivConstant_nonneg (sub_pos.mpr (moserTimeLevel_lt_succ hac k)).le))
  have hcoef : S * (1 / 2 + κ * (b - a' k)) ≤ S * (1 / 2 + κ * (b - a)) :=
    mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hat k) b) hκ) _) hS
  have hh := mul_le_mul hcoef (Real.rpow_le_rpow hbase hcost' hγpos.le)
    (Real.rpow_nonneg hbase _) (mul_nonneg hS (by positivity : 0 ≤ 1 / 2 + κ * (b - a)))
  dsimp only [γ, a', R'] at hh ⊢
  convert hh using 1
  ring_nf

/-- **Without `PreconnectedSpace`.** A verbatim copy of
`RicciFlow.Analysis.Parabolic.damped_ball_l2_mean_value`,
whose proof uses connectedness only through the distance cutoff.

The actual positive damped subsolution obeys a normalized L2-to-pointwise
mean-value bound on the smaller ball, including both closed time faces. The
local smooth-test Sobolev inequality is the sole unproved geometric input.
The exponent dimension n>2 is independent of the manifold dimension. -/
theorem damped_ball_l2_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) {a b c C L θ S κ N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hac : a < c) (hcb : c < b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ)
    (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let γ := parabolicMoserGain n
    let A := max 1 (T * ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (4 * C / (R - r) ^ 2 + 2 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
    ∀ t ∈ Icc c b, ∀ x ∈ riemannianBallOf q o r,
      u t x ≤ Real.exp (∑' k, moserIterationCost (parabolicMoserDecay n)
        ((parabolicMoserDecay n * Real.log B + Real.log A) / 2)
        (Real.log 16 / 2) k) *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2 ^ (2 : ℝ)
        ∂volume.prod (riemannianVolumeMeasure I M q)) / N) ^ (1 / 2 : ℝ) := by
  dsimp only
  let : NeZero n := ⟨by omega⟩
  have hν : (2 : ℝ) < n := by exact_mod_cast hn
  let γ := parabolicMoserGain n
  let K := (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
    (2 * (4 * C / (R - r) ^ 2 + 2 * timeCutoffDerivConstant / (c - a))) *
    Real.sqrt (L ^ Module.finrank ℝ E)
  let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
  let A := max 1 (T * K)
  let μ : Measure (ℝ × M) := volume.prod (riemannianVolumeMeasure I M q)
  let V := Ioo c b ×ˢ riemannianBallOf q o r
  let Q := fun k => Icc (moserTimeLevel a c k) b ×ˢ
    riemannianClosedBallOf q o (moserUpperTimeLevel r R k)
  let f := fun z : ℝ × M => max (u z.1 z.2) 0
  have hfn (z : ℝ × M) : 0 ≤ f z := le_max_right _ _
  have hQ (k : ℕ) : Q k ⊆ Icc a b ×ˢ univ := fun z hz =>
    ⟨⟨(moserTimeLevel_le hac k).trans hz.1.1, hz.1.2⟩, mem_univ z.2⟩
  have hfQ (k : ℕ) : EqOn f (Function.uncurry u) (Q k) := fun z hz =>
    max_eq_left (hpos z.1 (hQ k hz).1 z.2).le
  have hVQ (k : ℕ) : V ⊆ Q k := by
    intro z hz
    refine ⟨⟨(moserTimeLevel_lt hac k).le.trans hz.1.1.le, hz.1.2.le⟩, ?_⟩
    exact hz.2.le.trans (ENNReal.ofReal_le_ofReal (moserUpperTimeLevel_lt hrR k).le)
  have hV : IsOpen V := isOpen_Ioo.prod
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q o)
      continuous_const)
  let := riemannianVolumeMeasure_isOpenPosMeasure q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (lt_of_le_of_lt (measure_mono (show V ⊆ Icc a b ×ˢ
      riemannianClosedBallOf q o R by simpa [Q, moserTimeLevel_zero,
        moserUpperTimeLevel_zero] using hVQ 0)) (isCompact_Icc.prod hK).measure_lt_top))
  have hraw := damped_dyadic_cylinder_moment_gain q g hac hcb.le hg hC hL hθ hν hS hκ hU hsob
    o hr hrR hK hKU u du hu hdu hd hpos hlower hupper hheat hvol
  have hi (k : ℕ) : IntegrableOn (fun z => f z ^ parabolicMoserExponent n 2 k) (Q k) μ := by
    apply (hraw k).1.congr_fun _ (measurableSet_Icc.prod
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o _).measurableSet)
    intro z hz
    dsimp only
    rw [hfQ k hz]
    rfl
  have hm (k : ℕ) : (∫ z in Q k, f z ^ parabolicMoserExponent n 2 k ∂μ) =
      ∫ z in Q k, u z.1 z.2 ^ (2 * γ ^ k) ∂μ := by
    apply setIntegral_congr_fun (measurableSet_Icc.prod
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o _).measurableSet)
    intro z hz
    dsimp only
    rw [hfQ k hz]
    rfl
  have hKnon : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hL))
      (mul_nonneg (by norm_num) (add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hC.le) (sq_nonneg _))
        (div_nonneg (mul_nonneg (by norm_num) timeCutoffDerivConstant_nonneg)
          (sub_pos.mpr hac).le)))) (Real.sqrt_nonneg _)
  have hstep (k : ℕ) :
      (∫ z in Q (k + 1), f z ^ parabolicMoserExponent n 2 (k + 1) ∂μ) / N ≤
      B * ((A * 16 ^ k) * ((∫ z in Q k, f z ^ parabolicMoserExponent n 2 k ∂μ) / N)) ^ γ := by
    rw [hm (k + 1), hm k]
    have h := normalized_cylinder_exponent_gain (hraw k).2.1
      (mul_nonneg hKnon (pow_nonneg (by norm_num) k)) hN hT (hraw k).2.2
    have hmnon := div_nonneg (hraw k).2.1 hN.le
    have hbase := mul_nonneg (mul_nonneg hT.le (mul_nonneg hKnon
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k))) hmnon
    have hbasele : (T * (K * 16 ^ k)) *
        ((∫ z in Q k, u z.1 z.2 ^ (2 * γ ^ k) ∂μ) / N) ≤
      ((A * 16 ^ k) * ((∫ z in Q k, u z.1 z.2 ^ (2 * γ ^ k) ∂μ) / N)) := by
      calc
        _ = ((T * K) * 16 ^ k) * _ := by
          dsimp only [γ, Q, μ, parabolicMoserGain]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 (T * K))
            (pow_nonneg (by norm_num) k)) hmnon
    exact h.trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hbase hbasele
      (parabolicMoserGain_pos n).le) (Real.rpow_nonneg hbase _)
      (zero_le_one.trans (le_max_left _ _)))
  have hpoint := normalized_nested_moser_bound (f := f) hV n (by norm_num : (0 : ℝ) < 2) hN
    (le_max_left _ _) (le_max_left _ _) hVQ
    (fun z hz => ((hu.continuousOn.mono ((hVQ 0).trans (hQ 0))) z hz).max
      continuousWithinAt_const) hfn hi hstep
  have hpoint' : ∀ t ∈ Ioo c b, ∀ x ∈ riemannianBallOf q o r,
      u t x ≤ Real.exp (∑' k, moserIterationCost (parabolicMoserDecay n)
        ((parabolicMoserDecay n * Real.log B + Real.log A) / 2)
        (Real.log 16 / 2) k) *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2 ^ (2 : ℝ) ∂μ) / N) ^
        (1 / 2 : ℝ) := by
    intro t ht x hx
    have h := hpoint (t, x) ⟨ht, hx⟩
    have he0 := hm 0
    simp only [parabolicMoserExponent_zero, pow_zero, mul_one, Q,
      moserTimeLevel_zero, moserUpperTimeLevel_zero] at he0
    simp only [Q, moserTimeLevel_zero, moserUpperTimeLevel_zero] at h
    rw [he0, hfQ 0 (hVQ 0 ⟨ht, hx⟩)] at h
    exact h
  intro t ht x hx
  have hcont : ContinuousOn (fun s => u s x) (Icc c b) :=
    hu.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨⟨hac.le.trans hs.1, hs.2⟩, mem_univ x⟩)
  exact le_on_closure (fun s hs => hpoint' s hs x hx)
    (by simpa only [closure_Ioo hcb.ne] using hcont) continuousOn_const
    (by simpa only [closure_Ioo hcb.ne] using ht)

/-- **Without `PreconnectedSpace`.** A verbatim copy of
`RicciFlow.Analysis.Parabolic.damped_ball_l1_mean_value`,
whose proof uses connectedness only through the distance cutoff.

The actual positive damped PDE satisfies an L1 mean-value estimate on
the full smaller closed cylinder. Spatial and temporal gaps, metric comparison
and the dimension-safe local smooth-test Sobolev constant remain explicit; no
energy or supremum bound is assumed. -/
theorem damped_ball_l1_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) {a b c C L θ S κ N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hac : a < c) (hcb : c < b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ)
    (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let γ := parabolicMoserGain n
    let A := max 1 (T * ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let H := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    ∀ t ∈ Icc c b, ∀ x ∈ riemannianClosedBallOf q o r,
      u t x ≤ D ^ 2 * H ^ 2 *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2
        ∂volume.prod (riemannianVolumeMeasure I M q)) / N) := by
  dsimp only
  let : NeZero n := ⟨by omega⟩
  let γ := parabolicMoserGain n
  let K₀ := (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
    (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
    Real.sqrt (L ^ Module.finrank ℝ E)
  let A := max 1 (T * K₀)
  let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
  let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
    (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
  let H' := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
  let a' := moserUpperTimeLevel a c
  let R' := moserTimeLevel r R
  let mid := fun k => (R' k + R' (k + 1)) / 2
  let Q := fun k => Icc (a' k) b ×ˢ riemannianClosedBallOf q o (R' k)
  let μ : Measure (ℝ × M) := volume.prod (riemannianVolumeMeasure I M q)
  have htime (k : ℕ) : Icc (a' k) b ⊆ Icc a b := fun _ ht =>
    ⟨(moserUpperTimeLevel_lt hac k).le.trans ht.1, ht.2⟩
  have htimeo (k : ℕ) : Ioo (a' k) b ⊆ Ioo a b := fun _ ht =>
    ⟨(moserUpperTimeLevel_lt hac k).trans ht.1, ht.2⟩
  have htb (k : ℕ) : a' k < b := (moserUpperTimeLevel_le hac k).trans_lt hcb
  have hR (k : ℕ) : r ≤ R' k := moserTimeLevel_le hrR k
  have hRR (k : ℕ) : R' k < R := moserTimeLevel_lt hrR k
  have hmid (k : ℕ) : R' k < mid k ∧ mid k < R' (k + 1) := by
    have h := moserTimeLevel_lt_succ hrR k
    dsimp [mid, R']
    constructor <;> linarith
  have hball (k : ℕ) : riemannianClosedBallOf q o (R' k) ⊆
      riemannianClosedBallOf q o R := fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hRR k).le)
  have hcompact (k : ℕ) : IsCompact (riemannianClosedBallOf q o (R' k)) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (R' k)) (hball k)
  have hQK (k : ℕ) : Q k ⊆ Icc a b ×ˢ riemannianClosedBallOf q o R :=
    prod_mono (htime k) (hball k)
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hB) _)
      (Real.rpow_nonneg (zero_le_one.trans hA) _)) (Real.rpow_nonneg (by norm_num) _)
  have hH : 1 ≤ H' := Real.one_le_rpow (by norm_num) (by positivity)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hstep (k : ℕ) (z : ℝ × M) (hz : z ∈ Q k) :
      u z.1 z.2 ≤
        D * H' ^ k * ((∫ y in Q (k + 1), (u y.1 y.2) ^ 2 ∂μ) / N) ^ (1 / 2 : ℝ) := by
    have hpoint := damped_ball_l2_mean_value q g n hn hN hT
      (moserUpperTimeLevel_succ_lt hac k) (htb k) (hg.mono (htime (k + 1)))
      hC hL hθ hS hκ hU hsob o (hr.trans ((hR k).trans (hmid k).1.le))
      (hmid k).2 (hcompact (k + 1)) ((hball (k + 1)).trans hKU)
      u du (hu.mono (prod_mono (htime (k + 1)) Subset.rfl))
      (hdu.mono (prod_mono (htimeo (k + 1)) Subset.rfl))
      (fun t ht => hd t (htimeo (k + 1) ht)) (fun t ht => hpos t (htime (k + 1) ht))
      (fun t ht x hx => hlower t (htime (k + 1) ht) x (hball (k + 1) hx))
      (fun t ht x hx => hupper t (htime (k + 1) ht) x (hball (k + 1) hx))
      (fun t ht x hx => hheat t (htimeo (k + 1) ht) x (hball (k + 1) hx))
      (fun t ht x hx => hvol t (htimeo (k + 1) ht) x (hball (k + 1) hx)) z.1 hz.1
      (x := z.2) (hz.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (hr.trans_lt ((hR k).trans_lt (hmid k).1))).mpr (hmid k).1))
    let Ak := max 1 (T * ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (4 * C / (R' (k + 1) - mid k) ^ 2 +
        2 * timeCutoffDerivConstant / (a' k - a' (k + 1)))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let Bk := max 1 ((S * (1 / 2 + κ * (b - a' (k + 1)))) * N ^ (γ - 1) / T ^ γ)
    have hBB : Bk ≤ B := by
      apply max_le_max le_rfl
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hT.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN.le _)
      apply mul_le_mul_of_nonneg_left _ hS
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (moserUpperTimeLevel_lt hac (k + 1)).le b) hκ
    have hcost := expanding_cylinder_cutoff_cost (r := r) (R := R) hac hC.le k
    have hAA : Ak ≤ A * 16 ^ k := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))
      have hfac : 0 ≤ Real.sqrt (C ^ Module.finrank ℝ E) * L :=
        mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hL)
      have hc := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hfac)
          (Real.sqrt_nonneg (L ^ Module.finrank ℝ E))) hT.le
      have hfin := mul_le_mul_of_nonneg_right (le_max_right 1 (T * K₀))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k)
      apply le_trans _ hfin
      simp only [inv_pow] at hc
      convert hc using 1 <;> dsimp only [K₀, R', a', mid] <;> ring_nf
    have hmult := l2_moser_cost_geometric_bound n (zero_lt_one.trans_le (le_max_left 1 _))
      (zero_lt_one.trans_le (le_max_left 1 _)) (zero_le_one.trans hB) (zero_le_one.trans hA)
      k hBB hAA
    have hmnon : 0 ≤ (∫ y in Q (k + 1), (u y.1 y.2) ^ 2 ∂μ) / N :=
      div_nonneg (integral_nonneg (fun y => sq_nonneg (u y.1 y.2))) hN.le
    simp only [Real.rpow_two] at hpoint
    exact hpoint.trans (mul_le_mul_of_nonneg_right hmult (Real.rpow_nonneg hmnon _))
  have hfinal := compact_l2_to_l1_absorption (isCompact_Icc.prod hK)
    (hu.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    (fun z hz => (hpos z.1 hz.1 z.2).le)
    (fun k => measurableSet_Icc.prod (hcompact k).measurableSet) hQK hD hH hN hstep
  intro t ht x hx
  apply hfinal (t, x)
  simpa only [Q, a', R', moserTimeLevel_zero, moserUpperTimeLevel_zero, mem_prod] using
    And.intro ht hx

/-- **Without `PreconnectedSpace`.** A verbatim copy of
`RicciFlow.Analysis.Parabolic.nonnegative_ball_l1_mean_value`,
whose proof uses connectedness only through the distance cutoff.

A nonnegative actual subsolution, including its zeros, obeys a closed-
cylinder L1 mean-value estimate. Positive regularization is removed by a
one-sided limit and exponential damping costs only exp((Q+theta)(b-a)).
The geometric smooth-test Sobolev input and exact scale parameters are explicit. -/
theorem nonnegative_ball_l1_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) {a b c C L θ Q S κ N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hac : a < c) (hcb : c < b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let γ := parabolicMoserGain n
    let A := max 1 (T * ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let H := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    ∀ t ∈ Icc c b, ∀ x ∈ riemannianClosedBallOf q o r,
      u t x ≤ Real.exp ((Q + θ) * (b - a)) * D ^ 2 * H ^ 2 *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2
        ∂volume.prod (riemannianVolumeMeasure I M q)) / N) := by
  dsimp only
  let : NeZero n := ⟨by omega⟩
  let γ := parabolicMoserGain n
  let K₀ := (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
    (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
    Real.sqrt (L ^ Module.finrank ℝ E)
  let A := max 1 (T * K₀)
  let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
  let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
    (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
  let H' := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
  let C₀ := D ^ 2 * H' ^ 2
  let K := Icc a b ×ˢ riemannianClosedBallOf q o R
  let μ : Measure (ℝ × M) := volume.prod (riemannianVolumeMeasure I M q)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcompact : IsCompact K := isCompact_Icc.prod hK
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have huK : ContinuousOn (Function.uncurry u) K :=
    hu.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))
  have hJ : 0 ≤ (∫ z in K, u z.1 z.2 ∂μ) / N :=
    div_nonneg (setIntegral_nonneg hcompact.measurableSet (fun z hz => hpos z.1 hz.1 z.2)) hN.le
  have he : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Real.exp (-(Q + θ) * (z.1 - a))) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const))
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  intro t ht x hx
  have hbound : u t x ≤ Real.exp ((Q + θ) * (b - a)) * C₀ *
      ((∫ z in K, u z.1 z.2 ∂μ) / N) := by
    apply remove_regularized_exponential_bound (V := μ.real K / N) ht.2 (add_nonneg hQ hθ)
      hC₀ hJ
    intro ε hε
    let v := fun s y => Real.exp (-(Q + θ) * (s - a)) * (ε + u s y)
    let dv := fun s y => Real.exp (-(Q + θ) * (s - a)) *
      (du s y - (Q + θ) * (ε + u s y))
    have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry v) (Icc a b ×ˢ univ) :=
      he.contMDiffOn.mul (contMDiffOn_const.add hu)
    have hdv : ContinuousOn (Function.uncurry dv) (Ioo a b ×ˢ univ) :=
      he.continuous.continuousOn.mul (hdu.sub (continuousOn_const.mul
        (continuousOn_const.add (hu.continuousOn.mono
          (prod_mono Ioo_subset_Icc_self Subset.rfl)))))
    have hdv' (s : ℝ) (hs : s ∈ Ioo a b) (y : M) :
        HasDerivAt (fun z => v z y) (dv s y) s := by
      have he' := (((hasDerivAt_id s).sub_const a).const_mul (-(Q + θ))).exp
      simp only [id_eq, mul_one] at he'
      have hh := he'.mul ((hd s hs y).const_add ε)
      dsimp only [v, dv]
      convert hh using 1
      ring_nf
    have hvpos (s : ℝ) (hs : s ∈ Icc a b) (y : M) : 0 < v s y :=
      mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg hε (hpos s hs y))
    have hvheat (s : ℝ) (hst : s ∈ Ioo a b) (y : M)
        (hy : y ∈ riemannianClosedBallOf q o R) :
        dv s y ≤ laplacian (LeviCivita (g s)) (g s) (v s) y - θ * v s y :=
      (positive_regularization_damped_subsolution (g s) u (hs s ⟨hst.1.le, hst.2.le⟩)
        (hd s hst y) (hpos s ⟨hst.1.le, hst.2.le⟩ y) hQ hε (hheat s hst y hy)).2.2
    have hp := damped_ball_l1_mean_value q g n hn hN hT hac hcb hg hC hL hθ hS hκ hU hsob
      o hr hrR hK hKU v dv hv hdv hdv' hvpos hlower hupper hvheat hvol t ht x hx
    have hi := compact_damped_regularization_integral_le (μ := μ) hcompact huK
      continuous_fst.continuousOn (add_nonneg hQ hθ) hε.le
      (fun z hz => hpos z.1 hz.1 z.2) (fun _ hz => hz.1.1)
    have hmass := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi.2 hN.le) hC₀
    have h := hp.trans hmass
    simpa only [v, Function.uncurry, add_div, mul_div_assoc] using h
  simpa only [C₀, D, A, B, K₀, H', γ, K, μ, mul_assoc] using hbound

/-- **Without `PreconnectedSpace`.** A verbatim copy of
`RicciFlow.Analysis.Parabolic.local_nonnegative_ball_l1_mean_value`,
whose proof uses connectedness only through the distance cutoff.

The actual cylinder L1 mean-value estimate with regularity, positivity and
time derivatives assumed only on the original local spatial domain. -/
theorem local_nonnegative_ball_l1_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) {a b c C L θ Q S κ N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hac : a < c) (hcb : c < b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ U))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ U))
    (hd : ∀ t ∈ Ioo a b, ∀ x ∈ U, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x ∈ U, 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let γ := parabolicMoserGain n
    let A := max 1 (T * ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let H := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    ∀ t ∈ Icc c b, ∀ x ∈ riemannianClosedBallOf q o r,
      u t x ≤ Real.exp ((Q + θ) * (b - a)) * D ^ 2 * H ^ 2 *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2
        ∂volume.prod (riemannianVolumeMeasure I M q)) / N) := by
  obtain ⟨v, dv, hv, hdv, hvd, hv0, hgerm, hdeq⟩ :=
    exists_nonnegative_local_cylinder_extension hK hU hKU u du hu hdu hd hpos
  have hveq (t : ℝ) (x : M) (hx : x ∈ riemannianClosedBallOf q o R) :
      v t x = u t x := (hgerm t x hx).eq_of_nhds
  have hslice (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u t) U :=
    hu.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x hx => ⟨ht, hx⟩)
  have hvslice (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t) :=
    hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have heqLap (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (hx : x ∈ riemannianClosedBallOf q o R) :
      laplacian (LeviCivita (g t)) (g t) (v t) x =
        laplacian (LeviCivita (g t)) (g t) (u t) x :=
    laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t) (hvslice t ht).contMDiffAt
      ((hslice t ht).contMDiffAt (hU.mem_nhds (hKU hx))) (hgerm t x hx)
  have hvheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      dv t x ≤ laplacian (LeviCivita (g t)) (g t) (v t) x + Q * v t x := by
    intro t ht x hx
    rw [hdeq t x hx, heqLap t ⟨ht.1.le, ht.2.le⟩ x hx, hveq t x hx]
    exact hheat t ht x hx
  have hh := nonnegative_ball_l1_mean_value q g n hn hN hT hac hcb hg hC hL hθ hQ
    hS hκ hU hsob o hr hrR hK hKU v dv hv hdv hvd hv0 hlower hupper hvheat hvol
  have hint : (∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, v z.1 z.2
      ∂volume.prod (riemannianVolumeMeasure I M q)) =
      ∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2
        ∂volume.prod (riemannianVolumeMeasure I M q) :=
    setIntegral_congr_fun (isCompact_Icc.prod hK).measurableSet
      (fun z hz => hveq z.1 z.2 hz.2)
  dsimp only at hh ⊢
  rw [hint] at hh
  intro t ht x hx
  have hxR : x ∈ riemannianClosedBallOf q o R :=
    hx.trans (ENNReal.ofReal_le_ofReal hrR.le)
  simpa only [hveq t x hxR] using hh t ht x hx

/-- **Without `PreconnectedSpace`.** A verbatim copy of
`RicciFlow.Analysis.Parabolic.local_standard_scale_nonnegative_mean_value`,
whose proof uses connectedness only through the distance cutoff.

The actual standard-scale mean-value estimate with all field assumptions
local to the original open ball. The extended nonnegative moving-volume integral
allows infinite mass, so no hidden boundary boundedness or integrability is required.
The sole analytic input is the displayed scale-normalized smooth-test Sobolev inequality. -/
theorem local_standard_scale_nonnegative_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) (o : M) {r b Λ θ Q S H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hg : LocallySmoothOn g (Icc (b - 4 * r ^ 2) b))
    (hK : IsCompact (riemannianClosedBallOf q o (2 * r)))
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 4 * r ^ 2) b ×ˢ riemannianBallOf q o (2 * r)))
    (hdu : ContinuousOn (Function.uncurry du)
      (Ioo (b - 4 * r ^ 2) b ×ˢ riemannianBallOf q o (2 * r)))
    (hd : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      HasDerivAt (fun s => u s x) (du t x) t)
    (hu0 : ∀ t ∈ Icc (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ v : TangentSpace I x, q.inner x v v ≤ Λ * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ v : TangentSpace I x, (g t).inner x v v ≤ Λ * q.inner x v v)
    (hheat : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let A := max 1 ((Real.sqrt (Λ ^ Module.finrank ℝ E) * Λ) *
      (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ Module.finrank ℝ E))
    let B := max 1 ((9 / 2 : ℝ) * S)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    ENNReal.ofReal (u b o) ≤ ENNReal.ofReal ((Real.exp (4 * (Q + θ) * H₀) * D ^ 2 * F ^ 2 *
      Real.sqrt (Λ ^ Module.finrank ℝ E)) /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc (b - 4 * r ^ 2) b, ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (u t x) ∂riemannianVolumeMeasure I M (g t)) := by
  dsimp only
  let V := (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)
  let A := max 1 ((Real.sqrt (Λ ^ Module.finrank ℝ E) * Λ) *
    (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ Module.finrank ℝ E))
  let B := max 1 ((9 / 2 : ℝ) * S)
  let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
    (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
  let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
  have hV : 0 < V := riemannian_ball_volume_pos_of_compact_enclosure q o hr (by linarith) hK
  have hT : 0 < r ^ 2 := sq_pos_of_pos hr
  have hN : 0 < r ^ 2 * V := mul_pos hT hV
  have hab : b - 4 * r ^ 2 ≤ b := by nlinarith [hT]
  have hU : IsOpen (riemannianBallOf q o (2 * r)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q o)
      continuous_const
  have hsmall : riemannianClosedBallOf q o (3 * r / 2) ⊆ riemannianBallOf q o (2 * r) :=
    fun _ hx => hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 * r)).mpr
      (by linarith : 3 * r / 2 < 2 * r))
  have hopenclosed : riemannianBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (2 * r) := by
    intro x hx
    change riemannianEDistOf q o x ≤ ENNReal.ofReal (2 * r)
    exact hx.le
  have hsmallK : IsCompact (riemannianClosedBallOf q o (3 * r / 2)) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (3 * r / 2))
      (hsmall.trans hopenclosed)
  have hp := local_nonnegative_ball_l1_mean_value q g n hn hN hT
    (by nlinarith [hT] : b - 4 * r ^ 2 < b - r ^ 2) (by nlinarith [hT] : b - r ^ 2 < b)
    hg (zero_lt_one.trans_le hΛ) hΛ hθ hQ
    (div_nonneg (mul_nonneg hS hT.le) (Real.rpow_nonneg hV.le _)) (inv_nonneg.mpr hT.le)
    hU hsob o hr.le (by linarith : r < 3 * r / 2) hsmallK hsmall
    u du hu hdu hd hu0
    (fun t ht x hx => hlower t ht x (hsmall hx))
    (fun t ht x hx => hupper t ht x (hsmall hx))
    (fun t ht x hx => hheat t ht x (hsmall hx))
    (fun t ht x hx => hvol t ht x (hsmall hx)) b ⟨by nlinarith [hT], le_rfl⟩ o
    (by
      change riemannianEDistOf q o o ≤ ENNReal.ofReal r
      rw [riemannianEDistOf_self]
      exact bot_le)
  dsimp only [parabolicMoserGain] at hp
  rw [standard_scale_energy_coefficient hr, standard_scale_sobolev_coefficient hr hV] at hp
  let J := ∫ z in Icc (b - 4 * r ^ 2) b ×ˢ riemannianClosedBallOf q o (3 * r / 2),
    u z.1 z.2 ∂volume.prod (riemannianVolumeMeasure I M q)
  let C₀ := Real.exp ((Q + θ) * (b - (b - 4 * r ^ 2))) * D ^ 2 * F ^ 2 / (r ^ 2 * V)
  have hC₀ : 0 ≤ C₀ := div_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)) hN.le
  have hp' : u b o ≤ C₀ * J := by
    convert hp using 1
    dsimp only [C₀, J, D, F]
    ring
  have hm := reference_cylinder_mass_le_moving_lintegral q g hab
    (zero_lt_one.trans_le hΛ) hsmallK hsmall
    (hu.continuousOn.mono (prod_mono_right hsmall)) hu0
    (fun t ht x hx => hlower t ht x (hsmall hx))
  have hs := ENNReal.ofReal_le_ofReal hp'
  rw [ENNReal.ofReal_mul hC₀] at hs
  have htrans := hs.trans (mul_le_mul_right hm (ENNReal.ofReal C₀))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀] at htrans
  have hexp : Real.exp ((Q + θ) * (b - (b - 4 * r ^ 2))) ≤
      Real.exp (4 * (Q + θ) * H₀) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hscale (add_nonneg hQ hθ)]
  have hcoef : C₀ * Real.sqrt (Λ ^ Module.finrank ℝ E) ≤
      (Real.exp (4 * (Q + θ) * H₀) * D ^ 2 * F ^ 2 *
        Real.sqrt (Λ ^ Module.finrank ℝ E)) / (r ^ 2 * V) := by
    dsimp only [C₀]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (sq_nonneg D))
          (sq_nonneg F)) (Real.sqrt_nonneg _)) hN.le
  exact htrans.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _)

end Chain

end RicciFlow.Analysis.Parabolic.CompactBall
