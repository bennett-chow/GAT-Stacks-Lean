/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.UniformCoordinateFlow
import RicciFlow.Geometry.Measure.RicciMetricGoodSet

/-! An explicit tolerance chosen using only dimension, rank, curvature
scale and error parameters constructs one actual original-coordinate flow
and one measurable good set before all times and endpoint pairs. The
original map is retained. These flow comparisons do not yet give a metric
product or the source neck good-set lower-distance conclusion. -/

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

/-- An explicit dimension-and-curvature-scale tolerance for one original
coordinate flow and one good set, uniform over the full time interval. -/
def coordinateFlowGoodSetTolerance (n k : ℕ) (a η ε β ζ : ℝ) : ℝ :=
  let C := (2 : ℝ) ^ (n - 1) * Real.exp (4 * a * ((n - 1 : ℕ) : ℝ))
  let V := Real.exp (8 * a * ((n - 1 : ℕ) : ℝ)) * (8 : ℝ) ^ n
  let D := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (4 / η) ^ n
  min 1 (min (β * ε / (C * V ^ 2 * D ^ 2)) (2 * β * ζ / (((k : ℝ) + 1) * V)))

theorem coordinateFlowGoodSetTolerance_pos (n k : ℕ) (a : ℝ)
    {η ε β ζ : ℝ} (hη : 0 < η) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ) :
    0 < coordinateFlowGoodSetTolerance n k a η ε β ζ := by
  unfold coordinateFlowGoodSetTolerance
  positivity

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A dimension-and-curvature-scale tolerance constructs one actual original
coordinate flow and one measurable good set before all times and pairs.
The discarded mass and both uniform errors are explicit. This controls
flow translations; it does not assert a product decomposition or a lower
distance estimate for the splitting map itself. -/
theorem IsHarmonicSplittingOnBall.exists_uniform_coordinateFlow_good_set
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (8 * r) δ)
    (hsmall : δ < coordinateFlowGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ)
    (j : Fin k) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∃ hX : HasCompactSupport X,
      tsupport (fun x => X x) ⊆ riemannianBallOf g o (8 * r) ∧
      ((fun x => X x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (6 * r))]
        (fun x => gradFun g (u j) x)) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ 1 + δ) ∧
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      let Φ := fun t z => curveAt (fun y => X y) hc z t
      let μ := riemannianVolumeMeasure I M g
      (∀ t, |t| ≤ r / 4 → MapsTo (Φ t) (riemannianBallOf g o r)
          (riemannianBallOf g o (2 * r)) ∧
        (Measure.map (Φ t) μ).restrict (riemannianBallOf g o (2 * r)) =
          μ.restrict (riemannianBallOf g o (2 * r))) ∧
      ∃ G ⊆ riemannianBallOf g o (r / 2), MeasurableSet G ∧
        μ (riemannianBallOf g o (r / 2) \ G) ≤
          ENNReal.ofReal (2 * β) * μ (riemannianBallOf g o r) ∧
        (∀ x ∈ G, ∀ t, |t| ≤ r / 4 →
          ‖coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 j 1‖ ≤ ζ * r) ∧
        ∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 →
          |dist (Φ t x) (Φ t y) - dist x y| ≤ (3 * η + 2 * ε) * r := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let n := Module.finrank ℝ E
  let C := (2 : ℝ) ^ (n - 1) * Real.exp (4 * a * ((n - 1 : ℕ) : ℝ))
  let V := Real.exp (8 * a * ((n - 1 : ℕ) : ℝ)) * (8 : ℝ) ^ n
  let D := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (4 / η) ^ n
  have hC : 0 < C := by positivity
  have hV : 0 < V := by positivity
  have hD : 0 < D := by positivity
  have hsm : δ < min 1 (min (β * ε / (C * V ^ 2 * D ^ 2))
      (2 * β * ζ / (((k : ℝ) + 1) * V))) := hsmall
  have hδ1 : δ ≤ 1 := (lt_min_iff.mp hsm).1.le
  have hδM : δ * (C * V ^ 2 * D ^ 2) < β * ε :=
    (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp (lt_min_iff.mp hsm).2).1
  have hδJ : δ * (((k : ℝ) + 1) * V) < 2 * β * ζ :=
    (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp (lt_min_iff.mp hsm).2).2
  have hδ0 : 0 ≤ δ := h.tolerance_pos.le
  have hn1 : 1 ≤ n := by omega
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hN0 : 0 ≤ ((n - 1 : ℕ) : ℝ) := by positivity
  have hRicLocal : ricciBoundedBelowOn g (riemannianBallOf g o (6 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro x _ v
    simpa only [Nat.cast_sub (show 1 ≤ Module.finrank ℝ E from hn1),
      Nat.cast_one, mul_neg, neg_mul] using hRic x v
  obtain ⟨X, hX, hsupp, hXe, hspeed, hbuffer, J, hJ, hJpoint, hJavg, hpair⟩ :=
    h.exists_uniform_coordinateFlow_control hEnorm hn hq hδ1 hRicLocal j
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun y => X y) hc z t
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o r
  let S := riemannianBallOf g o (r / 2)
  have hSA : S ⊆ A := riemannianBallOf_mono g o (by linarith)
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hV8 : μ (riemannianBallOf g o (8 * r)) ≤ ENNReal.ofReal V * μ A := by
    have hm := ball_volume_le_scaledRicci_power g hg hq hRic o hr (show r ≤ 8 * r by linarith)
    have hratio : (8 * r) / r = 8 := by field_simp
    rw [hratio, ← hN] at hm
    apply hm.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hN0]
  have hCq : (2 : ℝ) ^ (n - 1) * Real.exp (q * ((n - 1 : ℕ) : ℝ) * (4 * r)) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hN0]
  have hcoeff : C * δ * r / 2 * V ^ 2 < β * ε * r / D ^ 2 := by
    calc
      _ = (δ * (C * V ^ 2 * D ^ 2)) * (r / (2 * D ^ 2)) := by field_simp
      _ < (β * ε) * (r / (2 * D ^ 2)) := mul_lt_mul_of_pos_right hδM (by positivity)
      _ ≤ _ := by
        have he : (β * ε) * (r / (2 * D ^ 2)) = (β * ε * r / D ^ 2) / 2 := by ring
        rw [he]
        have hp : 0 ≤ β * ε * r / D ^ 2 := by positivity
        linarith
  have hcostMeas : Measurable (fun xy : M × M =>
      ⨆ t : Icc (-(r / 4)) (r / 4),
        ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ) :=
    RicciFlow.Geometry.measurable_iSup_metric_distortion (fun t =>
      (curveAtDiffeomorph (fun y => X y) X.contMDiff hc t.val).toHomeomorph.continuous)
  have hpairSmall : (∫⁻ xy in A ×ˢ A, ⨆ t : Icc (-(r / 4)) (r / 4),
      ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) <
      (ENNReal.ofReal (β * ε * r) / (ENNReal.ofReal D) ^ 2) * μ A ^ 2 := by
    have hcoeff0 : 0 ≤ C * δ * r / 2 := by positivity
    calc
      _ ≤ ENNReal.ofReal (C * δ * r / 2) * (ENNReal.ofReal V * μ A) ^ 2 :=
        hpair.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_le_mul_of_nonneg_right hCq (mul_nonneg hδ0 hr.le)]))
          (pow_le_pow_left' hV8 2))
      _ = ENNReal.ofReal (C * δ * r / 2 * V ^ 2) * μ A ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow hV.le, ← ENNReal.ofReal_mul hcoeff0]
      _ < _ := by
        have he' : ENNReal.ofReal (C * δ * r / 2 * V ^ 2) <
            ENNReal.ofReal (β * ε * r / D ^ 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hcoeff
        rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < D ^ 2),
          ENNReal.ofReal_pow hD.le] at he'
        have hm0 : μ A ^ 2 ≠ 0 := pow_ne_zero 2 hmass.1
        have hmtop : μ A ^ 2 ≠ (∞ : ℝ≥0∞) := by
          simpa only [pow_two] using ENNReal.mul_ne_top hmass.2 hmass.2
        exact ENNReal.mul_lt_mul_left hm0 hmtop he'
  obtain ⟨Gm, hGmS, hGm, hGmbad, hGmMetric⟩ :=
    RicciFlow.Geometry.exists_uniform_metric_good_set_of_ricci_family_integral
      g hEnorm o hq hr hscale hη hηhalf hε hβ.le hRic hcostMeas hpairSmall
  have hkc : (k : ℝ) * δ * V ≤ 2 * β * ζ := by
    have hinc : (k : ℝ) * δ * V ≤ δ * (((k : ℝ) + 1) * V) := by
      nlinarith [mul_nonneg hδ0 hV.le]
    exact hinc.trans hδJ.le
  have hζr : 0 < ζ * r := mul_pos hζ hr
  have hJbound : (∫⁻ x in A, J x ∂μ) ≤ ENNReal.ofReal (ζ * r) * (ENNReal.ofReal β * μ A) := by
    apply hJavg.trans
    calc
      _ ≤ ENNReal.ofReal ((k : ℝ) * δ * r / 2) * (ENNReal.ofReal V * μ A) :=
        mul_le_mul' le_rfl hV8
      _ = ENNReal.ofReal ((k : ℝ) * δ * r / 2 * V) * μ A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        rw [← mul_assoc (ENNReal.ofReal (ζ * r)) (ENNReal.ofReal β) (μ A),
          ← ENNReal.ofReal_mul hζr.le]
        apply mul_le_mul' _ le_rfl
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_right hkc hr.le]
  let B := {x | ENNReal.ofReal (ζ * r) ≤ J x}
  have hB : MeasurableSet B := measurableSet_le measurable_const hJ
  have hbadJ : (μ.restrict A) B ≤ ENNReal.ofReal β * μ A := by
    apply (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hζr))
      ENNReal.ofReal_ne_top).mp
    exact (mul_meas_ge_le_lintegral (μ := μ.restrict A) hJ (ENNReal.ofReal (ζ * r))).trans hJbound
  let G := Gm \ B
  have hGS : G ⊆ S := fun _ hx => hGmS hx.1
  refine ⟨X, hX, hsupp, hXe, hspeed, hbuffer, G, hGS, hGm.diff hB, ?_, ?_, ?_⟩
  · have hsub : S \ G ⊆ (S \ Gm) ∪ (B ∩ A) := by
      intro x hx
      by_cases hxGm : x ∈ Gm
      · exact Or.inr ⟨by by_contra hh; exact hx.2 ⟨hxGm, hh⟩, hSA hx.1⟩
      · exact Or.inl ⟨hx.1, hxGm⟩
    have hbadB : μ (B ∩ A) ≤ ENNReal.ofReal β * μ A := by
      rwa [← Measure.restrict_apply hB]
    calc
      _ ≤ μ ((S \ Gm) ∪ (B ∩ A)) := measure_mono hsub
      _ ≤ μ (S \ Gm) + μ (B ∩ A) := measure_union_le _ _
      _ ≤ ENNReal.ofReal β * μ A + ENNReal.ofReal β * μ A := add_le_add hGmbad hbadB
      _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add hβ.le hβ.le]; congr 2; ring
  · intro x hx t ht
    have hh : ‖coordinateValue u (Φ t x) - coordinateValue u x -
        t • PiLp.single 2 j 1‖ₑ < ENNReal.ofReal (ζ * r) :=
      (hJpoint x (hSA (hGS hx)) t ht).trans_lt (lt_of_not_ge hx.2)
    rw [← ofReal_norm] at hh
    exact ((ENNReal.ofReal_lt_ofReal_iff hζr).mp hh).le
  · intro x hx y hy t ht
    exact hGmMetric ⟨t, by simpa only [mem_Icc] using abs_le.mp ht⟩ x hx.1 y hy.1
end CheegerJiangNaber
