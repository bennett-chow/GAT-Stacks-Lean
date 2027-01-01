/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.LocalGradientField
import RicciFlow.Geometry.Flow.AveragedCoordinateMotion
import RicciFlow.CheegerJiangNaber.Splitting.GramRow
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! An original harmonic splitting constructs an actual coordinate flow.
The same flow has bounded speed, buffered volume conservation and a quantitative
integrated translation error for the original map at positive and negative times.
Metric distortion and product structure remain separate conclusions. -/

noncomputable section
namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open Geometry.Riemannian Geometry.Operator Geometry.Connection Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An original splitting on `B(4r)` constructs an actual coordinate flow.
For both positive and negative times up to `r/4`, it stays in `B(2r)`,
preserves volume there, and moves the original coordinate tuple approximately
in the chosen coordinate direction with its actual Gram error budget. -/
theorem IsHarmonicSplittingOnBall.exists_coordinateFlow
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (4 * r) δ) (hδ : δ ≤ 1) (a : Fin k) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∃ hX : HasCompactSupport X,
      tsupport (fun x => X x) ⊆ riemannianBallOf g o (4 * r) ∧
      ((fun x => X x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (3 * r))]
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
            riemannianVolumeMeasure I M g (riemannianBallOf g o (4 * r)) := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hL : 0 ≤ 1 + δ := by linarith [h.tolerance_pos]
  have hT : 0 < r / 2 := by positivity
  have hbuffer : (1 + δ) * (r / 2) ≤ r := by nlinarith
  have hU : IsOpen (riemannianBallOf g o (4 * r)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKU : riemannianClosedBallOf g o (3 * r) ⊆ riemannianBallOf g o (4 * r) := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨X, hX, hsupp, hXe, hspeed, hdiv⟩ :=
    RicciFlow.Geometry.Operator.exists_compactly_supported_gradient_field g
      (hg.closedEBall_isCompact o (3 * r)) hU hKU (h.smooth a) hL (h.gradient a)
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t x => curveAt (fun y => X y) hc x t
  let μ := riemannianVolumeMeasure I M g
  have hdiv0 (x : M) (hx : x ∈ riemannianBallOf g o (3 * r)) : divergenceG g X x = 0 :=
    (hdiv x (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 * r) from le_of_lt hx)).trans
      (h.harmonic a x (hKU (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 * r)
        from le_of_lt hx)))
  have hgrad (x : M) (hx : x ∈ riemannianBallOf g o (2 * r)) : X x = gradFun g (u a) x :=
    hXe.self_of_nhdsSet (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 * r) from
      (le_of_lt hx).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hmove {s t : ℝ} (hst : s ≤ t) (hs : |s| < r / 2) (ht : |t| < r / 2) :
      (∫⁻ x in riemannianBallOf g o r,
        ‖coordinateValue u (Φ t x) - coordinateValue u (Φ s x) -
          (t - s) • PiLp.single 2 a 1‖ₑ ∂μ) ≤
        ENNReal.ofReal ((k : ℝ) * δ * (t - s)) * μ (riemannianBallOf g o (4 * r)) := by
    have hm := RicciFlow.Geometry.lintegral_tuple_comp_compactFlow_sub_linear_le g X hX o
      (r := r) (R := 2 * r) (D := 3 * r) (S := 4 * r) (L := 1 + δ) (T := r / 2)
      (by linarith) hL hT (by linarith) (by linarith) hspeed hdiv0
      h.smooth (h.smooth a) hgrad (PiLp.single 2 a 1) hst hs ht
    apply hm.trans
    calc
      _ ≤ ENNReal.ofReal (t - s) * ∫⁻ x in riemannianBallOf g o (4 * r),
          ‖toLp 2 (fun j => g.inner x (gradFun g (u j) x) (gradFun g (u a) x)) -
            PiLp.single 2 a 1‖ₑ ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono_set (riemannianBallOf_mono g o (by linarith)))
      _ ≤ ENNReal.ofReal (t - s) *
          (ENNReal.ofReal ((k : ℝ) * δ) * μ (riemannianBallOf g o (4 * r))) :=
        mul_le_mul' le_rfl (h.lintegral_gramRow_defect_le a)
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hst)]
        congr 2
        ring
  refine ⟨X, hX, hsupp, hXe, hspeed, ?_⟩
  dsimp only
  intro t ht
  have htT : |t| < r / 2 := ht.trans_lt (by linarith)
  refine ⟨?_, ?_, ?_⟩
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
end CheegerJiangNaber
