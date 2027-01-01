/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.CrossTimeCoordinateFlow
import RicciFlow.Geometry.Measure.RicciCoordinateGoodSet
import RicciFlow.Topology.MetricSpace.IntervalNet

/-! Uniform independent-time control for one actual original-coordinate flow. -/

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
/-- The normalized time resolution is chosen before the geometry. -/
def coordinateCrossTimeResolution (n : ℕ) (a η ε β : ℝ) : ℝ :=
  let V := Real.exp (16 * a * ((n - 1 : ℕ) : ℝ)) * (16 : ℝ) ^ n
  let D := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (8 / η) ^ n
  β * ε / (68 * V ^ 2 * D ^ 2)
/-- A dimensional tolerance includes the cardinality of an actual finite
time net selected solely from the requested parameters. -/
def coordinateCrossTimeGoodSetTolerance (n k : ℕ) (a η ε β ζ : ℝ) : ℝ :=
  let C := (2 : ℝ) ^ (n - 1) * Real.exp (8 * a * ((n - 1 : ℕ) : ℝ))
  let V := Real.exp (16 * a * ((n - 1 : ℕ) : ℝ)) * (16 : ℝ) ^ n
  let Dm := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (4 / η) ^ n
  let Dp := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (8 / η) ^ n
  let b := min β (1 / (4 * Dp))
  let N := Metric.intervalNetCard (-(1 / 4)) (1 / 4)
    (coordinateCrossTimeResolution n a η ε β)
  let Q := ((N : ℝ) + 1) * (8 * C + (k : ℝ)) + (k : ℝ) / 4
  min 1 (min (b * ε / (2 * C * V ^ 2 * Dm ^ 2))
    (min (b * ζ / (((k : ℝ) + 1) * V)) (β * ε / (4 * Q * V ^ 2 * Dp ^ 2))))
theorem coordinateCrossTimeResolution_pos (n : ℕ) (a : ℝ)
    {η ε β : ℝ} (hη : 0 < η) (hε : 0 < ε) (hβ : 0 < β) :
    0 < coordinateCrossTimeResolution n a η ε β := by
  unfold coordinateCrossTimeResolution
  positivity
theorem coordinateCrossTimeGoodSetTolerance_pos (n k : ℕ) (a : ℝ)
    {η ε β ζ : ℝ} (hη : 0 < η) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ) :
    0 < coordinateCrossTimeGoodSetTolerance n k a η ε β ζ := by
  unfold coordinateCrossTimeGoodSetTolerance
  positivity
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A tolerance chosen from dimension, rank, curvature scale and requested
errors produces one actual original-coordinate flow and one measurable set
before both independent endpoint times and all pairs. -/
theorem IsHarmonicSplittingOnBall.exists_uniform_cross_time_coordinateFlow_good_set
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < coordinateCrossTimeGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ)
    (j : Fin k) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∃ hX : HasCompactSupport X,
      tsupport (fun x => X x) ⊆ riemannianBallOf g o (16 * r) ∧
      ((fun x => X x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (12 * r))]
        (fun x => gradFun g (u j) x)) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ 1 + δ) ∧
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      let Φ := fun t z => curveAt (fun y => X y) hc z t
      let μ := riemannianVolumeMeasure I M g
      (∀ t, |t| ≤ r / 4 → MapsTo (Φ t) (riemannianBallOf g o r)
          (riemannianBallOf g o (2 * r)) ∧
        (Measure.map (Φ t) μ).restrict (riemannianBallOf g o (2 * r)) =
          μ.restrict (riemannianBallOf g o (2 * r))) ∧
      ∃ G ⊆ riemannianBallOf g o (r / 4), MeasurableSet G ∧
        μ (riemannianBallOf g o (r / 4) \ G) ≤
          ENNReal.ofReal (3 * β) * μ (riemannianBallOf g o r) ∧
        (∀ x ∈ G, ∀ t, |t| ≤ r / 4 →
          ‖coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 j 1‖ ≤ ζ * r) ∧
        (∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 →
          |dist (Φ t x) (Φ t y) - dist x y| ≤ (3 * η + 2 * ε) * r) ∧
        ∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 → ∀ s, |s| ≤ r / 4 →
          |dist (Φ t x) (Φ s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
            (t - s) * (u j x - u j y) - (t - s) ^ 2 / 2| ≤
              (9 * ε + 19 * η) * r ^ 2 := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let n := Module.finrank ℝ E
  let C := (2 : ℝ) ^ (n - 1) * Real.exp (8 * a * ((n - 1 : ℕ) : ℝ))
  let V := Real.exp (16 * a * ((n - 1 : ℕ) : ℝ)) * (16 : ℝ) ^ n
  let Dm := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (4 / η) ^ n
  let Dp := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (8 / η) ^ n
  let b := min β (1 / (4 * Dp))
  let θ := coordinateCrossTimeResolution n a η ε β
  let N := Metric.intervalNetCard (-(1 / 4)) (1 / 4) θ
  let Q := ((N : ℝ) + 1) * (8 * C + (k : ℝ)) + (k : ℝ) / 4
  have hC : 0 < C := by positivity
  have hV : 0 < V := by positivity
  have hDm : 0 < Dm := by positivity
  have hDp : 0 < Dp := by positivity
  have hb : 0 < b := by positivity
  have hQ : 0 < Q := by positivity
  have hθ : 0 < θ := coordinateCrossTimeResolution_pos n a hη hε hβ
  have hsm : δ < min 1 (min (b * ε / (2 * C * V ^ 2 * Dm ^ 2))
      (min (b * ζ / (((k : ℝ) + 1) * V)) (β * ε / (4 * Q * V ^ 2 * Dp ^ 2)))) := hsmall
  have hδ1 : δ ≤ 1 := (lt_min_iff.mp hsm).1.le
  have hδ0 : 0 ≤ δ := h.tolerance_pos.le
  have hδM : δ * (2 * C * V ^ 2 * Dm ^ 2) < b * ε :=
    (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp (lt_min_iff.mp hsm).2).1
  have hδJ : δ * (((k : ℝ) + 1) * V) < b * ζ :=
    (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hsm).2).2).1
  have hδP : δ * (4 * Q * V ^ 2 * Dp ^ 2) < β * ε :=
    (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hsm).2).2).2
  have hn1 : 1 ≤ n := by omega
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hN0 : 0 ≤ ((n - 1 : ℕ) : ℝ) := by positivity
  have hRicLocal : ricciBoundedBelowOn g (riemannianBallOf g o (12 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro x _ v
    simpa only [Nat.cast_sub (show 1 ≤ Module.finrank ℝ E from hn1),
      Nat.cast_one, mul_neg, neg_mul] using hRic x v
  obtain ⟨X, hX, hsupp, hXe, hspeed, hbuffer, J, hJ, hJpoint, hJavg, hpair, hcross⟩ :=
    h.exists_cross_time_coordinateFlow_control hEnorm hn hq hδ1 hRicLocal j
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun y => X y) hc z t
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o r
  let B := riemannianBallOf g o (2 * r)
  let S := Icc (-(r / 4)) (r / 4)
  have hAB : A ⊆ B := riemannianBallOf_mono g o (by linarith)
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hV16 : μ (riemannianBallOf g o (16 * r)) ≤ ENNReal.ofReal V * μ A := by
    have hm := ball_volume_le_scaledRicci_power g hg hq hRic o hr (show r ≤ 16 * r by linarith)
    have hratio : (16 * r) / r = 16 := by field_simp
    rw [hratio, ← hN] at hm
    apply hm.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hN0]
  have hCq : (2 : ℝ) ^ (n - 1) * Real.exp (q * ((n - 1 : ℕ) : ℝ) * (8 * r)) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hN0]
  have hJbound : (∫⁻ x in A, J x ∂μ) ≤
      ENNReal.ofReal (ζ * r) * (ENNReal.ofReal b * μ A) := by
    have hkc : (k : ℝ) * δ * V ≤ b * ζ := by
      have hprod : 0 ≤ δ * V := mul_nonneg hδ0 hV.le
      nlinarith only [hδJ, hprod]
    apply ((lintegral_mono_set hAB).trans hJavg).trans
    calc
      _ ≤ ENNReal.ofReal ((k : ℝ) * δ * r) * (ENNReal.ofReal V * μ A) :=
        mul_le_mul' le_rfl hV16
      _ = ENNReal.ofReal ((k : ℝ) * δ * r * V) * μ A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        rw [← mul_assoc (ENNReal.ofReal (ζ * r)) (ENNReal.ofReal b) (μ A),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ ζ * r)]
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        nlinarith [mul_le_mul_of_nonneg_right hkc hr.le]
  have hpairBase : (∫⁻ xy in A ×ˢ A, ⨆ t : S,
      ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) ≤
      ENNReal.ofReal (C * δ * r) * μ (riemannianBallOf g o (16 * r)) ^ 2 := by
    calc
      _ ≤ ∫⁻ xy in A ×ˢ A, ⨆ t : Icc (-(r / 2)) (r / 2),
          ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ := by
        apply lintegral_mono
        intro xy
        apply iSup_le
        intro t
        exact le_iSup_of_le ⟨t.val, by
          rcases t.property with ⟨ht₁, ht₂⟩
          constructor <;> linarith⟩ le_rfl
      _ ≤ ∫⁻ xy in B ×ˢ B, ⨆ t : Icc (-(r / 2)) (r / 2),
          ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ :=
        lintegral_mono_set (Set.prod_mono hAB hAB)
      _ ≤ _ := hpair.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by
        nlinarith [mul_le_mul_of_nonneg_right hCq (mul_nonneg hδ0 hr.le)])) le_rfl)
  have hMcoeff : C * δ * r * V ^ 2 < b * ε * r / Dm ^ 2 := by
    calc
      _ = (δ * (2 * C * V ^ 2 * Dm ^ 2)) * (r / (2 * Dm ^ 2)) := by field_simp
      _ < (b * ε) * (r / (2 * Dm ^ 2)) := mul_lt_mul_of_pos_right hδM (by positivity)
      _ ≤ _ := by
        have hp : 0 ≤ b * ε * r / Dm ^ 2 := by positivity
        rw [show (b * ε) * (r / (2 * Dm ^ 2)) = (b * ε * r / Dm ^ 2) / 2 by ring]
        linarith only [hp]
  have hpairSmall : (∫⁻ xy in A ×ˢ A, ⨆ t : S,
      ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) <
      (ENNReal.ofReal (b * ε * r) / ENNReal.ofReal Dm ^ 2) * μ A ^ 2 := by
    calc
      _ ≤ ENNReal.ofReal (C * δ * r) * (ENNReal.ofReal V * μ A) ^ 2 :=
        hpairBase.trans (mul_le_mul' le_rfl (pow_le_pow_left' hV16 2))
      _ = ENNReal.ofReal (C * δ * r * V ^ 2) * μ A ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow hV.le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * δ * r)]
      _ < _ := by
        have he := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hMcoeff
        rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < Dm ^ 2),
          ENNReal.ofReal_pow hDm.le] at he
        exact ENNReal.mul_lt_mul_left (pow_ne_zero 2 hmass.1)
          (by simpa only [pow_two] using ENNReal.mul_ne_top hmass.2 hmass.2) he
  let grid := Metric.intervalNet (-(1 / 4)) (1 / 4) θ
  have hgrid := Metric.intervalNet_spec (a := -(1 / 4)) (b := 1 / 4) hθ
  have hcrossBase := hcross N θ hθ.le grid
    (fun i => abs_le.mpr (hgrid.1 i)) (fun s hs => hgrid.2 s (abs_le.mp hs))
  have hθeq : 17 * θ * V ^ 2 = β * ε / (4 * Dp ^ 2) := by
    dsimp only [θ, coordinateCrossTimeResolution, V, Dp]
    field_simp
    ring
  have hPcoeff : (Q * δ + 17 * θ) * r ^ 2 * V ^ 2 < β * ε * r ^ 2 / (2 * Dp ^ 2) := by
    have hfirst : Q * δ * V ^ 2 < β * ε / (4 * Dp ^ 2) := by
      calc
        _ = (δ * (4 * Q * V ^ 2 * Dp ^ 2)) / (4 * Dp ^ 2) := by field_simp
        _ < _ := (div_lt_div_iff_of_pos_right (by positivity)).mpr hδP
    have hh := mul_lt_mul_of_pos_right hfirst (sq_pos_of_pos hr)
    rw [show (Q * δ + 17 * θ) * r ^ 2 * V ^ 2 =
      Q * δ * V ^ 2 * r ^ 2 + (17 * θ * V ^ 2) * r ^ 2 by ring, hθeq]
    convert add_lt_add_right hh ((β * ε / (4 * Dp ^ 2)) * r ^ 2) using 1 <;> ring
  have hcrossSmall : (∫⁻ xy in A ×ˢ A, ⨆ t : S, ⨆ s : S,
      ‖dist (Φ t.val xy.1) (Φ s.val xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        (t.val - s.val) * (u j xy.1 - u j xy.2) - (t.val - s.val) ^ 2 / 2‖ₑ ∂μ.prod μ) <
      (ENNReal.ofReal (β * ε * r ^ 2) / (2 * ENNReal.ofReal Dp ^ 2)) * μ A ^ 2 := by
    have hcoeff0 : 0 ≤ (Q * δ + 17 * θ) * r ^ 2 := by positivity
    calc
      _ ≤ ENNReal.ofReal ((Q * δ + 17 * θ) * r ^ 2) *
          (ENNReal.ofReal V * μ A) ^ 2 := hcrossBase.trans (mul_le_mul'
            (ENNReal.ofReal_le_ofReal (by
              have hh := mul_le_mul_of_nonneg_left hCq
                (show 0 ≤ ((N : ℝ) + 1) * 8 by positivity)
              apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
              have hcoef : ((N : ℝ) + 1) *
                  (8 * ((2 : ℝ) ^ (n - 1) *
                    Real.exp (q * ((n - 1 : ℕ) : ℝ) * (8 * r))) + (k : ℝ)) + (k : ℝ) / 4 ≤ Q := by
                dsimp only [Q]
                nlinarith only [hh]
              exact add_le_add (mul_le_mul_of_nonneg_right hcoef hδ0) le_rfl))
            (pow_le_pow_left' hV16 2))
      _ = ENNReal.ofReal ((Q * δ + 17 * θ) * r ^ 2 * V ^ 2) * μ A ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow hV.le, ← ENNReal.ofReal_mul hcoeff0]
      _ < _ := by
        have he := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hPcoeff
        rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * Dp ^ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_pow hDp.le] at he
        exact ENNReal.mul_lt_mul_left (pow_ne_zero 2 hmass.1)
          (by simpa only [pow_two] using ENNReal.mul_ne_top hmass.2 hmass.2) he
  have huLip : ∀ x ∈ riemannianBallOf g o (r / 2),
      ∀ y ∈ riemannianBallOf g o (r / 2), |u j x - u j y| ≤ 2 * dist x y := by
    intro x hx y hy
    have hh := h.dist_coordinateValue_le_compatible hEnorm hδ1
      (riemannianBallOf_mono g o (by linarith) hx)
      (riemannianBallOf_mono g o (by linarith) hy)
    have hp := PiLp.dist_apply_le (coordinateValue u x) (coordinateValue u y) j
    change dist (u j x) (u j y) ≤ dist (coordinateValue u x) (coordinateValue u y) at hp
    rw [Real.dist_eq] at hp
    exact hp.trans (by simpa only [one_add_one_eq_two] using hh)
  obtain ⟨G, hGS, hG, hbad, hcoord, hmetric, hcrossGood⟩ :=
    RicciFlow.Geometry.exists_uniform_coordinate_cross_good_set_of_integrals
      g hEnorm o hq hr hscale hη hηhalf hε hβ hζ hb (min_le_left _ _) (min_le_right _ _) hRic
      (F := fun t : S => Φ t.val)
      (fun t => (curveAtDiffeomorph (fun y => X y) X.contMDiff hc t.val).toHomeomorph.continuous)
      (fun x => (contMDiff_curveAt (fun y => X y) X.contMDiff hc).continuous.comp
        (continuous_subtype_val.prodMk continuous_const))
      (time := fun t : S => t.val) continuous_subtype_val (fun t => abs_le.mpr t.property)
      (coordinateValue u) j
      ((h.smooth j).continuousOn.mono (riemannianBallOf_mono g o (by linarith))) huLip
      (fun t _ hx => (hbuffer t.val (abs_le.mpr t.property)).1
        (riemannianBallOf_mono g o (by linarith) hx)) hJ
      (fun x hx t => hJpoint x (hAB hx) t.val (by
        have ht := abs_le.mpr t.property; linarith)) hJbound hpairSmall hcrossSmall
  refine ⟨X, hX, hsupp, hXe, hspeed, hbuffer, G, hGS, hG, hbad, ?_, ?_, ?_⟩
  · intro x hx t ht
    exact hcoord x hx ⟨t, abs_le.mp ht⟩
  · intro x hx y hy t ht
    exact hmetric x hx y hy ⟨t, abs_le.mp ht⟩
  · intro x hx y hy t ht s hs
    exact hcrossGood x hx y hy ⟨t, abs_le.mp ht⟩ ⟨s, abs_le.mp hs⟩
end CheegerJiangNaber
