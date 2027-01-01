/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.CoordinateFlow
import RicciFlow.CheegerJiangNaber.Splitting.AffineSegments
import RicciFlow.Geometry.Flow.AveragedDistanceDistortion
import RicciFlow.Geometry.Metric.CompletenessCompatibility

/-! One actual flow of an original splitting coordinate has both
integrated coordinate-translation and metric-distortion control. The map is
unchanged; the metric estimate has no target-rank factor. The construction
uses a B8r splitting, equality to its gradient near the closed B6r, and times
up to r/4. Uniform good-set and product conclusions are separate. -/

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
/-- The same actual flow of an original splitting coordinate has both
integrated translation control and integrated metric-distortion control.
The latter follows from its Hessian budget and a local Ricci lower bound. -/
theorem IsHarmonicSplittingOnBall.exists_coordinateFlow_with_distance_control
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q : ℝ} (hq : 0 ≤ q)
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (8 * r) δ) (hδ : δ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (6 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (a : Fin k) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∃ hX : HasCompactSupport X,
      tsupport (fun x => X x) ⊆ riemannianBallOf g o (8 * r) ∧
      ((fun x => X x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (6 * r))]
        (fun x => gradFun g (u a) x)) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ 1 + δ) ∧
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      ∀ t, |t| ≤ r / 4 →
        MapsTo (fun x => curveAt (fun y => X y) hc x t)
          (riemannianBallOf g o r) (riemannianBallOf g o (2 * r)) ∧
        (Measure.map (fun x => curveAt (fun y => X y) hc x t)
          (riemannianVolumeMeasure I M g)).restrict (riemannianBallOf g o (2 * r)) =
          (riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o (2 * r)) ∧
        (∫⁻ x in riemannianBallOf g o r,
          ‖coordinateValue u (curveAt (fun y => X y) hc x t) - coordinateValue u x -
            t • PiLp.single 2 a 1‖ₑ ∂riemannianVolumeMeasure I M g) ≤
          ENNReal.ofReal ((k : ℝ) * δ * |t|) *
            riemannianVolumeMeasure I M g (riemannianBallOf g o (8 * r)) ∧
        (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
          ‖dist (curveAt (fun y => X y) hc xy.1 t) (curveAt (fun y => X y) hc xy.2 t) -
            dist xy.1 xy.2‖ₑ ∂(riemannianVolumeMeasure I M g).prod
              (riemannianVolumeMeasure I M g)) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
            Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r))) * δ * |t|) *
            (riemannianVolumeMeasure I M g (riemannianBallOf g o (8 * r))) ^ 2 := by
  classical
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hr : 0 < r := by linarith [h.radius_pos]
  have hL : 0 ≤ 1 + δ := by linarith [h.tolerance_pos]
  have hT : 0 < r / 2 := by positivity
  have hbuffer : (1 + δ) * (r / 2) ≤ r := by nlinarith
  have hU : IsOpen (riemannianBallOf g o (8 * r)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKU : riemannianClosedBallOf g o (6 * r) ⊆ riemannianBallOf g o (8 * r) := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨X, hX, hsupp, hXe, hspeed, hdiv⟩ :=
    RicciFlow.Geometry.Operator.exists_compactly_supported_gradient_field g
      (hg.closedEBall_isCompact o (6 * r)) hU hKU (h.smooth a) hL (h.gradient a)
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t x => curveAt (fun y => X y) hc x t
  let μ := riemannianVolumeMeasure I M g
  have hgrad6 (x : M) (hx : x ∈ riemannianBallOf g o (6 * r)) :
      X x = gradFun g (u a) x := hXe.self_of_nhdsSet
        (show riemannianEDistOf g o x ≤ ENNReal.ofReal (6 * r) from le_of_lt hx)
  have hdiv0 (x : M) (hx : x ∈ riemannianBallOf g o (3 * r)) : divergenceG g X x = 0 := by
    have hx6 : x ∈ riemannianClosedBallOf g o (6 * r) :=
      (le_of_lt hx).trans (ENNReal.ofReal_le_ofReal (by linarith))
    exact (hdiv x hx6).trans (h.harmonic a x (hKU hx6))
  have hgrad (x : M) (hx : x ∈ riemannianBallOf g o (2 * r)) : X x = gradFun g (u a) x :=
    hgrad6 x (riemannianBallOf_mono g o (by linarith) hx)
  have hmove {s t : ℝ} (hst : s ≤ t) (hs : |s| < r / 2) (ht : |t| < r / 2) :
      (∫⁻ x in riemannianBallOf g o r,
        ‖coordinateValue u (Φ t x) - coordinateValue u (Φ s x) -
          (t - s) • PiLp.single 2 a 1‖ₑ ∂μ) ≤
        ENNReal.ofReal ((k : ℝ) * δ * (t - s)) * μ (riemannianBallOf g o (8 * r)) := by
    have hm := RicciFlow.Geometry.lintegral_tuple_comp_compactFlow_sub_linear_le g X hX o
      (r := r) (R := 2 * r) (D := 3 * r) (S := 8 * r) (L := 1 + δ) (T := r / 2)
      (by linarith) hL hT (by linarith) (by linarith) hspeed hdiv0
      h.smooth (h.smooth a) hgrad (PiLp.single 2 a 1) hst hs ht
    apply hm.trans
    calc
      _ ≤ ENNReal.ofReal (t - s) * ∫⁻ x in riemannianBallOf g o (8 * r),
          ‖toLp 2 (fun j => g.inner x (gradFun g (u j) x) (gradFun g (u a) x)) -
            PiLp.single 2 a 1‖ₑ ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono_set (riemannianBallOf_mono g o (by linarith)))
      _ ≤ ENNReal.ofReal (t - s) *
          (ENNReal.ofReal ((k : ℝ) * δ) * μ (riemannianBallOf g o (8 * r))) :=
        mul_le_mul' le_rfl (h.lintegral_gramRow_defect_le a)
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hst)]
        congr 2
        ring
  let C : ℝ := (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r))
  have hC : 0 ≤ C := by positivity
  have hH : (∫⁻ x in riemannianBallOf g o (6 * r),
      ENNReal.ofReal (Real.sqrt (Tensor0SBundle.normSq0S g x 2 (hessTensorAt g (u a) x))) ∂μ) ≤
        ENNReal.ofReal (δ / (8 * r)) * μ (riemannianBallOf g o (8 * r)) := by
    apply le_trans (lintegral_mono_set
      (riemannianBallOf_mono g o (show 6 * r ≤ 8 * r by linarith)))
    apply le_trans ?_ h.lintegral_sqrt_total_hessian_le
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum
      (f := fun j : Fin k => Tensor0SBundle.normSq0S g x 2 (hessTensorAt g (u j) x))
      (fun j _ => Tensor0SBundle.normSq0S_nonneg g x 2 _) (Finset.mem_univ a)
  have hmass : μ (riemannianBallOf g o (2 * r)) + μ (riemannianBallOf g o (2 * r)) ≤
      ENNReal.ofReal 2 * μ (riemannianBallOf g o (8 * r)) := by
    simpa only [ENNReal.ofReal_ofNat, two_mul] using
      add_le_add (measure_mono (riemannianBallOf_mono g o (by linarith)))
        (measure_mono (riemannianBallOf_mono g o (by linarith)))
  have hdist {s t : ℝ} (hst : s ≤ t) (hs : |s| < r / 2) (ht : |t| < r / 2) :
      (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
        ‖dist (Φ t xy.1) (Φ t xy.2) - dist (Φ s xy.1) (Φ s xy.2)‖ₑ ∂μ.prod μ) ≤
        ENNReal.ofReal (C * δ * (t - s)) * μ (riemannianBallOf g o (8 * r)) ^ 2 := by
    have h3R : 3 * (2 * r) = 6 * r := by ring
    have hm := RicciFlow.Geometry.lintegral_pair_dist_compactFlow_sub_le_hessian
      g hEnorm X hX hn o hq (R := 2 * r) (D := 3 * r) (r := r)
      (L := 1 + δ) (T := r / 2) (by positivity) hL hT (by linarith) (by linarith)
      hspeed hdiv0 (by simpa only [h3R] using hRic)
      (f := u a) (by
        rw [h3R]
        exact (h.smooth a).mono (riemannianBallOf_mono g o (by linarith)))
      (by simpa only [h3R] using hgrad6) hst hs ht
    rw [h3R, show 2 * (2 * r) = 4 * r by ring] at hm
    apply hm.trans
    have hb := mul_le_mul' (mul_le_mul'
      (le_rfl : ENNReal.ofReal C * ENNReal.ofReal (4 * r) ≤
        ENNReal.ofReal C * ENNReal.ofReal (4 * r)) hmass) hH
    apply (mul_le_mul' le_rfl hb).trans_eq
    calc
      _ = (ENNReal.ofReal (t - s) * ENNReal.ofReal C *
          ENNReal.ofReal (4 * r) * ENNReal.ofReal 2 *
          ENNReal.ofReal (δ / (8 * r))) * μ (riemannianBallOf g o (8 * r)) ^ 2 := by ring
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hst),
          ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hst) hC),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp [hr.ne']
        ring
  refine ⟨X, hX, hsupp, hXe, hspeed, ?_⟩
  dsimp only
  intro t ht
  have htT : |t| < r / 2 := ht.trans_lt (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact curveAt_mem_riemannianBallOf g X hc hL hspeed hx
      ((mul_le_mul_of_nonneg_left htT.le hL).trans (by linarith))
  · exact RicciFlow.Geometry.map_compactFlow_restrict_ball_of_divergence_eq_zero_on_ball
      g X hX o hL hT (by linarith) hspeed hdiv0 htT
  · rcases le_total 0 t with ht0 | ht0
    · simpa only [Φ, curveAt_zero, sub_zero, abs_of_nonneg ht0] using
        hmove ht0 (by simpa only [abs_zero] using hT) htT
    · have hh := hmove ht0 htT (by simpa only [abs_zero] using hT)
      have heq (x : M) : coordinateValue u (Φ 0 x) - coordinateValue u (Φ t x) -
          (0 - t) • PiLp.single 2 a 1 =
          -(coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 a 1) := by
        simp only [Φ, curveAt_zero]
        module
      simp_rw [heq, enorm_neg] at hh
      simpa only [Φ, zero_sub, abs_of_nonpos ht0] using hh
  · rcases le_total 0 t with ht0 | ht0
    · simpa only [Φ, curveAt_zero, sub_zero, abs_of_nonneg ht0] using
        hdist ht0 (by simpa only [abs_zero] using hT) htT
    · have hh := hdist ht0 htT (by simpa only [abs_zero] using hT)
      have heq (xy : M × M) :
          ‖dist (Φ 0 xy.1) (Φ 0 xy.2) - dist (Φ t xy.1) (Φ t xy.2)‖ₑ =
          ‖dist (Φ t xy.1) (Φ t xy.2) - dist xy.1 xy.2‖ₑ := by
        simp only [Φ, curveAt_zero, enorm_sub_rev]
      simp_rw [heq] at hh
      simpa only [Φ, zero_sub, abs_of_nonpos ht0] using hh
end CheegerJiangNaber
