/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.UniformCrossTimeGoodSet
import RicciFlow.Geometry.Flow.FiberProjection

/-! The original coordinate map and compact exact fiber give product distortion. -/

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
/-- Actual hitting times of one original coordinate flow construct a map
into its compact exact coordinate fiber, with two-sided product-distance
control on one large inner set. Product-image coverage is separate. -/
theorem IsHarmonicSplittingOnBall.exists_original_coordinate_fiber_product
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β)
    (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 8)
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
          ∀ x y : G,
            |dist (proj x) (proj y) ^ 2 + (u j x.val - u j y.val) ^ 2 - dist x.val y.val ^ 2| ≤
              (18 * ε + 38 * η + 4 * ζ ^ 2) * r ^ 2 ∧
            |dist (toLp 2 (u j x.val, proj x)) (toLp 2 (u j y.val, proj y)) -
              dist x.val y.val| ≤ Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2) * r := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hδ1 : δ ≤ 1 := (lt_min_iff.mp (show δ < min 1 _ from hsmall)).1.le
  let Y := riemannianClosedBallOf g o (2 * r) ∩ {z : M | u j z = u j o}
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hclosedCompact := hg.closedEBall_isCompact o (2 * r)
  have hclosedSub : riemannianClosedBallOf g o (2 * r) ⊆ riemannianBallOf g o (16 * r) := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have huClosed : ContinuousOn (u j) (riemannianClosedBallOf g o (2 * r)) :=
    (h.smooth j).continuousOn.mono hclosedSub
  have hY : IsCompact Y := hclosedCompact.of_isClosed_subset
    (huClosed.preimage_isClosed_of_isClosed hclosedCompact.isClosed isClosed_singleton)
    inter_subset_left
  obtain ⟨X, hX, hsupp, hXe, hspeed, hbuffer, G₀, hG₀S, hG₀, hbad, hcoord, _hmetric, hcross⟩ :=
    h.exists_uniform_cross_time_coordinateFlow_good_set hEnorm hn hq hscale hη hηhalf
      hε hβ hζ hRic hsmall j
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun y => X y) hc z t
  let G := G₀ ∩ riemannianBallOf g o (r / 16)
  have hG : MeasurableSet G := hG₀.inter
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hGS : G ⊆ riemannianBallOf g o (r / 16) := inter_subset_right
  have hG0 : G ⊆ G₀ := inter_subset_left
  have hlevel : ∀ x ∈ G, |u j o - u j x| ≤ r / 4 - ζ * r := by
    intro x hx
    have hxo : dist o x < r / 16 := by
      have hh := hGS hx
      change riemannianEDistOf g o x < ENNReal.ofReal (r / 16) at hh
      rwa [riemannianEDistOf_eq_riemannianEDist g hEnorm,
        ← IsRiemannianManifold.out (I := I), edist_lt_ofReal] at hh
    have ho : o ∈ riemannianBallOf g o ((16 * r) / 2) := by
      change riemannianEDistOf g o o < ENNReal.ofReal _
      simp only [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hu := h.dist_coordinateValue_le_compatible hEnorm hδ1 ho
      (riemannianBallOf_mono g o (by linarith) (hGS hx))
    have hp := PiLp.dist_apply_le (coordinateValue u o) (coordinateValue u x) j
    change dist (u j o) (u j x) ≤ dist (coordinateValue u o) (coordinateValue u x) at hp
    rw [Real.dist_eq] at hp
    have hscalar : |u j o - u j x| ≤ 2 * dist o x :=
      hp.trans (by simpa only [one_add_one_eq_two] using hu)
    nlinarith [mul_le_mul_of_nonneg_right hζsmall hr.le]
  obtain ⟨proj₀, τ, hproj₀, hprod₀⟩ :=
    RicciFlow.Geometry.exists_fiber_projection_of_cross_time_control
      g hEnorm X hc (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ r / 4)
      (fun x => (hspeed x).trans (by linarith : 1 + δ ≤ 2))
      (coordinateValue u) j (U := riemannianBallOf g o (2 * r)) (K := G)
      ((h.smooth j).continuousOn.mono (riemannianBallOf_mono g o (by linarith)))
      (fun x hx t ht => (hbuffer t (abs_le.mpr ht)).1
        (riemannianBallOf_mono g o (by linarith) (hGS hx))) hlevel
      (fun x hx t ht => hcoord x (hG0 hx) t (abs_le.mpr ht))
      (fun x hx y hy t ht s hs => hcross x (hG0 hx) y (hG0 hy)
        t (abs_le.mpr ht) s (abs_le.mpr hs))
  have hprojY (x : G) : (proj₀ x).val ∈ Y := by
    refine ⟨?_, (proj₀ x).property⟩
    rw [(hproj₀ x).2.1]
    exact (show riemannianEDistOf g o (Φ (τ x) x.val) < ENNReal.ofReal (2 * r) from
      (hbuffer (τ x) (abs_le.mpr (hproj₀ x).1)).1
        (riemannianBallOf_mono g o (by linarith) (hGS x.property))).le
  let proj : G → Y := fun x => ⟨(proj₀ x).val, hprojY x⟩
  refine ⟨hY, X, hX, hsupp, hXe, hspeed, G, hGS, hG, ?_,
    (fun x hx t ht => hcoord x (hG0 hx) t ht),
    (fun x hx y hy t ht s hs => hcross x (hG0 hx) y (hG0 hy) t ht s hs), proj, τ, ?_, ?_⟩
  · apply (measure_mono ?_).trans hbad
    intro x hx
    exact ⟨riemannianBallOf_mono g o (by linarith) hx.1,
      fun hx0 => hx.2 ⟨hx0, hx.1⟩⟩
  · intro x
    exact ⟨abs_le.mpr (hproj₀ x).1, (hproj₀ x).2.1, (hproj₀ x).2.2.1,
      by simpa only [proj, coordinateValue, mul_assoc] using (hproj₀ x).2.2.2.1, (hproj₀ x).2.2.2.2⟩
  · intro x y
    constructor
    · have hh := (hprod₀ x y).1
      convert hh using 1
      · rfl
      · ring
    have hh := (hprod₀ x y).2
    have heq : dist (toLp 2 (u j x.val, proj x)) (toLp 2 (u j y.val, proj y)) =
        dist (toLp 2 (u j x.val, proj₀ x)) (toLp 2 (u j y.val, proj₀ y)) := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      simp only [prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd]
      rfl
    rw [heq]
    apply hh.trans_eq
    rw [show 2 * ((9 * ε + 19 * η) * r ^ 2) + 4 * (ζ * r) ^ 2 =
      (18 * ε + 38 * η + 4 * ζ ^ 2) * r ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 18 * ε + 38 * η + 4 * ζ ^ 2),
      Real.sqrt_sq_eq_abs, abs_of_pos hr]
end CheegerJiangNaber
