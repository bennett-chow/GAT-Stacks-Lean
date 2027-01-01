/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.OriginalFiberProduct
import RicciFlow.Geometry.Measure.RicciLargeSetDensity
import RicciFlow.Geometry.Metric.FiberProductCoverage

/-! Actual original-coordinate product distortion and nonempty interior strip coverage. -/

noncomputable section

namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian Geometry.Operator Geometry.Connection Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Relative bad volume and actual coordinate-flow motion give coverage
of an interior product strip over retained transverse images. This does
not assert coverage of the entire supplied transverse space. -/
theorem IsHarmonicSplittingOnBall.product_strip_coverage_of_coordinate_flow
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    {q r a η ε β ζ ρ : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 128)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    (hβsmall : 3 * β < 1 / (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ) (hδ : δ ≤ 1) (j : Fin k)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    (hspeed : ∀ z, Real.sqrt (g.inner z (X z) (X z)) ≤ 2)
    {G : Set M}
    (hbad : riemannianVolumeMeasure I M g (riemannianBallOf g o (r / 16) \ G) ≤
      ENNReal.ofReal (3 * β) * riemannianVolumeMeasure I M g (riemannianBallOf g o r))
    (hcoord : let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      let Φ := fun t z => curveAt (fun y => X y) hc z t
      ∀ x ∈ G, ∀ t, |t| ≤ r / 4 →
        ‖coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 j 1‖ ≤ ζ * r)
    (hcross : let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      let Φ := fun t z => curveAt (fun y => X y) hc z t
      ∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 → ∀ s, |s| ≤ r / 4 →
        |dist (Φ t x) (Φ s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
          (t - s) * (u j x - u j y) - (t - s) ^ 2 / 2| ≤ (9 * ε + 19 * η) * r ^ 2)
    {Y : Type*} [MetricSpace Y] (proj : G → Y)
    (hproduct : ∀ x y : G,
      |dist (proj x) (proj y) ^ 2 + (u j x.val - u j y.val) ^ 2 - dist x.val y.val ^ 2| ≤
        (18 * ε + 38 * η + 4 * ζ ^ 2) * r ^ 2) :
    (G ∩ riemannianBallOf g o (r / 128)).Nonempty ∧
      ∀ x : G, x.val ∈ riemannianBallOf g o (r / 128) → ∀ v : ℝ, |v| ≤ r / 128 →
        ∃ z : G, dist (toLp 2 (u j z.val, proj z)) (toLp 2 (u j o + v, proj x)) ≤
          Real.sqrt ((2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ) * r := by
  classical
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun y => X y) hc z t
  let μ := riemannianVolumeMeasure I M g
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (2 / ρ) ^ Module.finrank ℝ E
  have hD : 0 < D := by positivity
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hbadStrict : μ (riemannianBallOf g o (r / 16) \ G) <
      μ (riemannianBallOf g o r) / ENNReal.ofReal D := by
    apply hbad.trans_lt
    have hcoeff : ENNReal.ofReal (3 * β) < ENNReal.ofReal (1 / D) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hβsmall
    have hh := ENNReal.mul_lt_mul_left hmass.1 hmass.2 hcoeff
    rw [ENNReal.ofReal_div_of_pos hD, ENNReal.ofReal_one] at hh
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
  have hedist (x y : M) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I)]
  have hdist {z : M} {R : ℝ} (hz : z ∈ riemannianBallOf g o R) : dist o z < R := by
    change riemannianEDistOf g o z < ENNReal.ofReal R at hz
    rwa [hedist, edist_lt_ofReal] at hz
  have hmem {z : M} {R : ℝ} (hz : dist o z < R) : z ∈ riemannianBallOf g o R := by
    change riemannianEDistOf g o z < ENNReal.ofReal R
    rwa [hedist, edist_lt_ofReal]
  have ho : o ∈ riemannianBallOf g o r := hmem (by simpa using hr)
  have hdense (y : M) (hy : y ∈ riemannianBallOf g o r)
      (hbuf : dist o y + ρ * r ≤ r / 16) :
      ∃ z ∈ G ∩ riemannianBallOf g o (r / 16), dist y z < ρ * r :=
    RicciFlow.Geometry.exists_nearby_mem_of_ricci_bad_mass g hEnorm o hq hr hscale hρ
      (by linarith) hRic hbadStrict hy hbuf
  have huLip : ∀ x ∈ riemannianBallOf g o r, ∀ y ∈ riemannianBallOf g o r,
      |u j x - u j y| ≤ 2 * dist x y := by
    intro x hx y hy
    have hh := h.dist_coordinateValue_le_compatible hEnorm hδ
      (riemannianBallOf_mono g o (by linarith) hx)
      (riemannianBallOf_mono g o (by linarith) hy)
    have hp := PiLp.dist_apply_le (coordinateValue u x) (coordinateValue u y) j
    change dist (u j x) (u j y) ≤ dist (coordinateValue u x) (coordinateValue u y) at hp
    rw [Real.dist_eq] at hp
    exact hp.trans (by simpa only [one_add_one_eq_two] using hh)
  constructor
  · obtain ⟨z, hz, hdz⟩ := hdense o ho (by
      rw [dist_self]
      nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le])
    exact ⟨z, hz.1, hmem (hdz.trans_le (by
      nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le]))⟩
  intro x hx v hv
  have hxR : x.val ∈ riemannianBallOf g o r := riemannianBallOf_mono g o (by linarith) hx
  have hxo := hdist hx
  have hfx : |u j x.val - u j o| ≤ 2 * dist o x.val := by
    simpa only [dist_comm x.val o] using huLip x.val hxR o ho
  let s := u j o + v - u j x.val
  have hs : |s| ≤ 3 * r / 128 := by
    have hf := abs_le.mp hfx
    have hv' := abs_le.mp hv
    apply abs_le.mpr
    dsimp only [s]
    constructor <;> linarith only [hf.1, hf.2, hv'.1, hv'.2, hxo]
  have hsr : |s| ≤ r / 4 := hs.trans (by linarith)
  let y := Φ s x.val
  have hmove : dist y x.val ≤ 2 * |s| := by
    have hh := (lipschitzWith_curveAt g hEnorm X hc
      (by norm_num : (0 : ℝ) ≤ 2) hspeed x.val).dist_le_mul s 0
    simpa only [y, Φ, curveAt_zero, Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 2),
      Real.dist_eq, sub_zero] using hh
  have hyo : dist o y < 7 * r / 128 := by
    have hh := dist_triangle o x.val y
    rw [dist_comm x.val y] at hh
    linarith only [hh, hmove, hs, hxo]
  have hyR : y ∈ riemannianBallOf g o r := hmem (hyo.trans_le (by linarith))
  obtain ⟨z, hz, hnear⟩ := hdense y hyR (by
    nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le])
  let zG : G := ⟨z, hz.1⟩
  have hzR : z ∈ riemannianBallOf g o r := riemannianBallOf_mono g o (by linarith) hz.2
  have hxz : dist x.val z ≤ r / 8 := by
    have hh := dist_triangle x.val o z
    rw [dist_comm x.val o] at hh
    linarith only [hh, hxo, hdist hz.2, hr]
  have hxy : dist x.val y ≤ r / 8 := by
    rw [dist_comm]
    linarith only [hmove, hs, hr]
  have hscalar : |u j y - u j x.val - s| ≤ ζ * r := by
    have hp := PiLp.norm_apply_le
      (coordinateValue u y - coordinateValue u x.val - s • PiLp.single 2 j 1) j
    have hp' : |u j y - u j x.val - s| ≤
        ‖coordinateValue u y - coordinateValue u x.val - s • PiLp.single 2 j 1‖ := by
      simpa [coordinateValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
        Real.norm_eq_abs] using hp
    exact hp'.trans (hcoord x.val x.property s hsr)
  have hself : |dist x.val y ^ 2 - s ^ 2| ≤ (18 * ε + 38 * η) * r ^ 2 := by
    have hh := hcross x.val x.property x.val x.property s hsr 0
      (by simp only [abs_zero]; positivity)
    simp only [curveAt_zero, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_zero, sub_self, mul_zero] at hh
    have hb := abs_le.mp hh
    rw [dist_comm x.val y]
    apply abs_le.mpr
    constructor <;> dsimp only [y, Φ] <;> nlinarith only [hb.1, hb.2]
  have hcover := RicciFlow.Geometry.dist_fiber_product_target_le_of_near_translation
    (u j) x.val y z (proj x) (proj zG) (s := s)
    (mul_nonneg hρ.le hr.le) (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hζ hr.le)
    (by simpa only [dist_comm z y] using hnear.le) hxy hxz (huLip z hzR y hyR)
    hscalar hself (hproduct x zG)
  refine ⟨zG, ?_⟩
  have heq : u j x.val + s = u j o + v := by dsimp only [s]; ring
  rw [heq] at hcover
  apply hcover.trans
  have hsum : |u j x.val - u j z| + |s| ≤ r / 2 := by
    have hh := (huLip x.val hxR z hzR).trans (mul_le_mul_of_nonneg_left hxz (by norm_num))
    linarith only [hh, hs, hr]
  have hrhs : (2 * (ρ * r) + ζ * r) ^ 2 + (18 * ε + 38 * η + 4 * ζ ^ 2) * r ^ 2 +
      (18 * ε + 38 * η) * r ^ 2 + 2 * (r / 8) * (ρ * r) +
        (2 * (ρ * r) + ζ * r) * (|u j x.val - u j z| + |s|) ≤
      ((2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ) * r ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ 2 * (ρ * r) + ζ * r by positivity)
    nlinarith only [hh, mul_nonneg hρ.le (sq_nonneg r), mul_nonneg hζ (sq_nonneg r)]
  apply (Real.sqrt_le_sqrt hrhs).trans_eq
  rw [Real.sqrt_mul (by positivity :
    0 ≤ (2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ),
    Real.sqrt_sq_eq_abs, abs_of_pos hr]
end CheegerJiangNaber

namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian Geometry.Operator Geometry.Connection Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original splitting map produces one compact exact fiber and a
large inner set with product distortion and coverage of an interior strip
over the retained transverse images. The inner retained set is nonempty.
No coverage of the entire fiber or full metric-product ball is asserted. -/
theorem IsHarmonicSplittingOnBall.exists_original_coordinate_product_strip
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ ρ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β)
    (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 8)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 128)
    (hβsmall : 3 * β < 1 / (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E))
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < coordinateCrossTimeGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ)
    (j : Fin k) :
    let Y := riemannianClosedBallOf g o (2 * r) ∩ {z : M | u j z = u j o}
    IsCompact Y ∧ ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∃ hX : HasCompactSupport X,
      tsupport (fun x => X x) ⊆ riemannianBallOf g o (16 * r) ∧
      ((fun x => X x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (12 * r))]
        (fun x => gradFun g (u j) x)) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ 1 + δ) ∧
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      let Φ := fun t z => curveAt (fun y => X y) hc z t
      let μ := riemannianVolumeMeasure I M g
      ∃ G ⊆ riemannianBallOf g o (r / 16), MeasurableSet G ∧
        μ (riemannianBallOf g o (r / 16) \ G) ≤
          ENNReal.ofReal (3 * β) * μ (riemannianBallOf g o r) ∧
        (∀ x ∈ G, ∀ t, |t| ≤ r / 4 →
          ‖coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 j 1‖ ≤ ζ * r) ∧
        (∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 → ∀ s, |s| ≤ r / 4 →
          |dist (Φ t x) (Φ s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
            (t - s) * (u j x - u j y) - (t - s) ^ 2 / 2| ≤
              (9 * ε + 19 * η) * r ^ 2) ∧
        ∃ proj : G → Y, ∃ τ : G → ℝ,
          (∀ x, |τ x| ≤ r / 4 ∧ (proj x).val = Φ (τ x) x.val ∧
            |τ x - (u j o - u j x.val)| ≤ ζ * r ∧
            ‖coordinateValue u (proj x).val - coordinateValue u x.val -
              (u j o - u j x.val) • PiLp.single 2 j 1‖ ≤ 2 * ζ * r ∧
            dist (proj x).val x.val ≤ 2 * (|u j o - u j x.val| + ζ * r)) ∧
          (∀ x y : G,
            |dist (proj x) (proj y) ^ 2 + (u j x.val - u j y.val) ^ 2 - dist x.val y.val ^ 2| ≤
              (18 * ε + 38 * η + 4 * ζ ^ 2) * r ^ 2 ∧
            |dist (toLp 2 (u j x.val, proj x)) (toLp 2 (u j y.val, proj y)) -
              dist x.val y.val| ≤ Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2) * r) ∧
          (G ∩ riemannianBallOf g o (r / 128)).Nonempty ∧
          ∀ x : G, x.val ∈ riemannianBallOf g o (r / 128) → ∀ v : ℝ, |v| ≤ r / 128 →
            ∃ z : G, dist (toLp 2 (u j z.val, proj z)) (toLp 2 (u j o + v, proj x)) ≤
              Real.sqrt ((2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ) * r := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hδ1 : δ ≤ 1 := (lt_min_iff.mp (show δ < min 1 _ from hsmall)).1.le
  obtain ⟨hY, X, hX, hsupp, hXe, hspeed, G, hGS, hG, hbad,
      hcoord, hcross, proj, τ, hτ, hprod⟩ :=
    h.exists_original_coordinate_fiber_product hEnorm hn hq hscale hη hηhalf hε hβ
      hζ hζsmall hRic hsmall j
  have hcover := h.product_strip_coverage_of_coordinate_flow hEnorm hq hr hscale
    hη.le hε.le hζ.le hρ hρsmall hRic hβsmall hδ1 j X hX
    (fun x => (hspeed x).trans (by linarith : 1 + δ ≤ 2)) hbad hcoord hcross proj
    (fun x y => (hprod x y).1)
  exact ⟨hY, X, hX, hsupp, hXe, hspeed, G, hGS, hG, hbad, hcoord, hcross,
    proj, τ, hτ, hprod, hcover.1, hcover.2⟩
end CheegerJiangNaber
