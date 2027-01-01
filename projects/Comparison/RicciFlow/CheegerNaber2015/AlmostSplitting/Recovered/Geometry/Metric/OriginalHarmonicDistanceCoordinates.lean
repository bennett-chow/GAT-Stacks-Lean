/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientDefectTransportBound
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import Mathlib.Tactic
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HarmonicRemotePoles
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.BoundedGradientGramIntegrability
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.SmallTriangleExcess
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.CalibratedPoles

/-! Choosing finite scales and a positive original harmonic tolerance. -/
noncomputable section
open Filter
open scoped Topology
namespace DifferentialGeometry
open Geometry.Riemannian.VolumeComparison

private theorem harmonic_pole_parameters (n : ℕ) {r ε τ F : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hτ : 0 < τ) (hF : 0 < F) (hrF : r ≤ F) :
    ∃ ρ > 0, ∃ L > 0, ∃ S > 0, ∃ δ > 0,
      let C := 1 + δ
      let E := 2 * L * δ *
        (hyperbolicRadialVolume 1 (n - 1) S / hyperbolicRadialVolume 1 (n - 1) ρ)
      δ ≤ 1 ∧ δ * r ^ 2 ≤ τ ∧ r ≤ ρ + C * L ∧ 2 * F ≤ S ∧
        3 * (ρ + C * L) < S ∧ C * F ≤ L - E - C * ρ ∧
        E + (C + 1) * ρ + (C - 1) * C * L ≤ ε / 3 ∧
        (C - 1) * (ρ + C * L + r) ≤ ε / 3 ∧
        2 * C * ρ + 2 * (C ^ 2 - 1) * L + 2 * E ≤ τ * r := by
  let ρ := min (1 / 4 : ℝ) (min (ε / 24) (τ * r / 16))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 4 := min_le_left _ _
  have hρε : ρ ≤ ε / 24 := (min_le_right _ _).trans (min_le_left _ _)
  have hρτ : ρ ≤ τ * r / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let L := 2 * F + 2
  have hL : 0 < L := by dsimp [L]; positivity
  let S := 3 * (ρ + 2 * L) + 2 * F + 1
  have hS : 0 < S := by dsimp [S]; positivity
  let D := hyperbolicRadialVolume 1 (n - 1) S / hyperbolicRadialVolume 1 (n - 1) ρ
  have he1 : ∀ᶠ d : ℝ in 𝓝 0, d < 1 := gt_mem_nhds (by norm_num : (0 : ℝ) < 1)
  have he2 : ∀ᶠ d : ℝ in 𝓝 0, d * r ^ 2 < τ :=
    (show ContinuousAt (fun d : ℝ => d * r ^ 2) 0 from by fun_prop).eventually_lt
      continuousAt_const (by simpa using hτ)
  have he3 : ∀ᶠ d : ℝ in 𝓝 0,
      (1 + d) * F < L - 2 * L * d * D - (1 + d) * ρ :=
    (show ContinuousAt (fun d : ℝ => (1 + d) * F) 0 from by fun_prop).eventually_lt
      (by fun_prop) (by dsimp [L]; nlinarith)
  have he4 : ∀ᶠ d : ℝ in 𝓝 0,
      2 * L * d * D + (2 + d) * ρ + d * (1 + d) * L < ε / 3 :=
    (show ContinuousAt (fun d : ℝ =>
      2 * L * d * D + (2 + d) * ρ + d * (1 + d) * L) 0 from by fun_prop).eventually_lt
      continuousAt_const (by nlinarith)
  have he5 : ∀ᶠ d : ℝ in 𝓝 0, d * (ρ + (1 + d) * L + r) < ε / 3 :=
    (show ContinuousAt (fun d : ℝ => d * (ρ + (1 + d) * L + r)) 0
      from by fun_prop).eventually_lt continuousAt_const (by nlinarith)
  have he6 : ∀ᶠ d : ℝ in 𝓝 0,
      2 * (1 + d) * ρ + 2 * ((1 + d) ^ 2 - 1) * L + 2 * (2 * L * d * D) < τ * r :=
    (show ContinuousAt (fun d : ℝ =>
      2 * (1 + d) * ρ + 2 * ((1 + d) ^ 2 - 1) * L + 2 * (2 * L * d * D)) 0
      from by fun_prop).eventually_lt continuousAt_const
        (by nlinarith [mul_pos hτ hr])
  obtain ⟨b, hb, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (he1.and (he2.and (he3.and (he4.and (he5.and he6)))))
  let δ := b / 2
  have hδ : 0 < δ := half_pos hb
  have hd : dist δ 0 < b := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    dsimp [δ]
    linarith
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hsmall hd
  refine ⟨ρ, hρ, L, hL, S, hS, δ, hδ, hd1.le, hd2.le, ?_, ?_, ?_, hd3.le, ?_, ?_, ?_⟩
  · have hmult : L ≤ (1 + δ) * L := by nlinarith
    dsimp only [L] at hmult
    linarith
  · dsimp only [S]
    nlinarith
  · have hmult : (1 + δ) * L ≤ 2 * L := by nlinarith
    dsimp only [S]
    linarith
  · convert hd4.le using 1; ring
  · simpa only [add_sub_cancel_left] using hd5.le
  · exact hd6.le
end DifferentialGeometry


/-! Original harmonic functions acquire opposite remote-distance coordinates. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
universe uE uH uM

/-- On a sufficiently large but finite ball, the original scalar splitting
data produce both normalized remote-distance coordinates on a prescribed ball.
All scales and tolerances are chosen before the manifold and original function. -/
theorem exists_original_harmonic_distance_coordinate_constants
    (n : ℕ) {r ε A : ℝ} (hr : 0 < r) (hε : 0 < ε) (hA : 0 < A) :
    ∃ S > r, ∃ δ > 0,
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (o : M) (f : M → ℝ),
        ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g o S) →
        (∀ x ∈ riemannianBallOf g o S, laplacian (LeviCivita g) g f x = 0) →
        (∀ x ∈ riemannianBallOf g o S,
          Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ 1 + δ) →
        ricciBoundedBelowOn g (riemannianBallOf g o S) (((n - 1 : ℕ) : ℝ) * (-δ)) →
        letI : MeasurableSpace M := borel M
        (∫ x in riemannianBallOf g o S,
          (g.inner x (gradFun g f x) (gradFun g f x) - 1) ^ 2
            ∂riemannianVolumeMeasure I M g) ≤
          δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o S) →
        ∃ qMinus qPlus : M,
          A ≤ (riemannianEDistOf g o qMinus).toReal ∧
          A ≤ (riemannianEDistOf g o qPlus).toReal ∧
          ∀ x ∈ riemannianClosedBallOf g o r,
            |f x - f o - ((riemannianEDistOf g qMinus x).toReal -
              (riemannianEDistOf g qMinus o).toReal)| ≤ ε ∧
            |-(f x - f o) - ((riemannianEDistOf g qPlus x).toReal -
              (riemannianEDistOf g qPlus o).toReal)| ≤ ε := by
  obtain ⟨τ, hτ, B, hB, hexcess⟩ :=
    exists_triangle_excess_constants_of_local_ricci.{uE, uH, uM} n
      (ε := ε / (3 * r)) (by positivity)
  let F := max A (max (B * r) r)
  have hAF : A ≤ F := le_max_left _ _
  have hBF : B * r ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hrF : r ≤ F := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ρ, hρ, L, hL, S, hS, δ, hδ, hd1, hdτ, hrp, hFS, hbuffer,
    hfar, hcal, hcoord, hbase⟩ := harmonic_pole_parameters n hr hε hτ (hA.trans_le hAF) hrF
  have hrS : r < S := by linarith
  refine ⟨S, hrS, δ, hδ, ?_⟩
  intro E _ _ _ _ hn H _ I _ M _ _ _ _ _ _ _ g hg o f hf hΔ hgrad hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  intro hG
  let C := 1 + δ
  let R := ρ + C * L
  let η := 2 * L * δ *
    (hyperbolicRadialVolume 1 (n - 1) S / hyperbolicRadialVolume 1 (n - 1) ρ)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hR : 0 < R := add_pos_of_pos_of_nonneg hρ (mul_nonneg hC0 hL.le)
  have hρS : ρ ≤ S := by
    have hCL : 0 ≤ C * L := mul_nonneg hC0 hL.le
    linarith
  have hη : 0 ≤ η := by
    dsimp only [η]
    have hnum := hyperbolicRadialVolume_pos (d := n - 1) (by norm_num : (0 : ℝ) ≤ 1) hS
    have hden := hyperbolicRadialVolume_pos (d := n - 1) (by norm_num : (0 : ℝ) ≤ 1) hρ
    positivity
  have hU : IsOpen (riemannianBallOf g o S) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hvol := riemannianBall_volume_ne_zero_ne_top g hg o hS
  have hGi := integrableOn_gradient_inner_sub_sq_of_bounded g hU
    (lt_top_iff_ne_top.mpr hvol.2) hf hf hC0 hgrad hgrad (1 : ℝ)
  have hRic1 : ricciBoundedBelowOn g (riemannianBallOf g o S)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    rw [hn]
    intro x hx v
    apply le_trans _ (hRic x hx v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x v)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    norm_num only [one_pow]
    exact neg_le_neg hd1
  have htransport := gradient_defect_transport_bound_of_local_ricci g hg o hρ hρS
    (by norm_num : (0 : ℝ) ≤ 1) hL.le hδ.le hRic1 hf hGi hG
  rw [hn] at htransport
  obtain ⟨qm, qp, hqm, hqp, hcm, hcp, hfm, hfp, heb⟩ :=
    exists_calibrated_remote_poles_of_harmonic_gradient_defect g hg o hρ hL.le hC
      hbuffer hη hf hΔ hgrad htransport
  have hfarM : F ≤ dist qm o := by
    have hh := hfar.trans hfm
    change C * F ≤ C * dist qm o at hh
    exact le_of_mul_le_mul_left hh (zero_lt_one.trans_le hC)
  have hfarP : F ≤ dist qp o := by
    have hh := hfar.trans hfp
    change C * F ≤ C * dist qp o at hh
    exact le_of_mul_le_mul_left hh (zero_lt_one.trans_le hC)
  have hRicB : ricciBoundedBelowOn g (riemannianBallOf g o (2 * B * r))
      ((((n - 1 : ℕ) : ℝ) * (-τ)) / r ^ 2) := by
    intro x hx v
    have hxS := riemannianBallOf_mono g o (show 2 * B * r ≤ S by nlinarith) hx
    apply le_trans _ (hRic x hxS v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x v)
    have hδτ : δ ≤ τ / r ^ 2 := (le_div_iff₀ (sq_pos_of_pos hr)).mpr hdτ
    have hm : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_left (neg_le_neg hδτ) hm
    convert hh using 1; ring
  have he := hexcess E hn H I M g hg o qm qp r hr hRicB
    (by change B * r ≤ dist o qm; rw [dist_comm]; exact hBF.trans hfarM)
    (by change B * r ≤ dist o qp; rw [dist_comm]; exact hBF.trans hfarP)
    (heb.trans hbase)
  have hlip {x y : M} (hx : x ∈ riemannianClosedBallOf g o R)
      (hy : y ∈ riemannianClosedBallOf g o R) : |f y - f x| ≤ C * dist x y := by
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound g hg o hR.le hbuffer
      (hf.of_le (by simp)) (K := ⟨C, hC0⟩) hgrad hx hy
    have hh' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (riemannianEDistOf_ne_top g x y) ENNReal.coe_ne_top) hh
    simp only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hh'
    change |f y - f x| ≤ dist x y * C at hh'
    simpa only [mul_comm] using hh'
  refine ⟨qm, qp, ?_, ?_, ?_⟩
  · change A ≤ dist o qm
    rw [dist_comm]
    exact hAF.trans hfarM
  · change A ≤ dist o qp
    rw [dist_comm]
    exact hAF.trans hfarP
  · intro x hx
    have hxR : x ∈ riemannianClosedBallOf g o R :=
      hx.trans (ENNReal.ofReal_le_ofReal hrp)
    have hdist {p : M} (hp : p ∈ riemannianClosedBallOf g o R) :
        dist p x ≤ R + r := by
      have hp' : dist o p ≤ R := ENNReal.toReal_le_of_le_ofReal hR.le hp
      have hx' : dist o x ≤ r := ENNReal.toReal_le_of_le_ofReal hr.le hx
      have ht := dist_triangle p o x
      rw [dist_comm p o] at ht
      linarith
    have hminus : f x - f qm ≤ dist qm x + (C - 1) * (R + r) := by
      have hh := (le_abs_self _).trans (hlip hqm hxR)
      have hb := mul_le_mul_of_nonneg_left (hdist hqm) (sub_nonneg.mpr hC)
      nlinarith
    have hplus : f qp - f x ≤ dist qp x + (C - 1) * (R + r) := by
      have hh := (le_abs_self _).trans (hlip hxR hqp)
      rw [dist_comm x qp] at hh
      have hb := mul_le_mul_of_nonneg_left (hdist hqp) (sub_nonneg.mpr hC)
      nlinarith
    have hex : dist qm x + dist qp x - dist qm qp ≤ ε / 3 := by
      have hh := he x hx
      change dist qm x + dist qp x - dist qm qp ≤ ε / (3 * r) * r at hh
      convert hh using 1; field_simp [hr.ne']
    obtain ⟨hm, hp⟩ := Metric.abs_sub_normalized_dist_le_of_calibrated_poles f o qm qp x
      hcm hcp hminus hplus hex
    exact ⟨hm.trans (by linarith), hp.trans (by linarith)⟩
end DifferentialGeometry
