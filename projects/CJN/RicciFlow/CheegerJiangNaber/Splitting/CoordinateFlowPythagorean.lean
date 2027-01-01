/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.UniformCoordinateFlow
import RicciFlow.Geometry.Flow.AveragedPythagorean

/-! One flow of the actual original splitting coordinate retains its
uniform coordinate and same-time metric bounds and gains a time-uniform
averaged Pythagorean identity for moving and fixed endpoints. This is
a quantitative mixed-distance input, not a product-space construction. -/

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
/-- The same actual coordinate flow satisfies a time-uniform averaged
Pythagorean identity for its moving and fixed endpoints. -/
theorem IsHarmonicSplittingOnBall.exists_coordinateFlow_pythagorean_control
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
      let Φ := fun t z => curveAt (fun y => X y) hc z t
      let μ := riemannianVolumeMeasure I M g
      (∀ t, |t| ≤ r / 4 → MapsTo (Φ t) (riemannianBallOf g o r)
          (riemannianBallOf g o (2 * r)) ∧
        (Measure.map (Φ t) μ).restrict (riemannianBallOf g o (2 * r)) =
          μ.restrict (riemannianBallOf g o (2 * r))) ∧
      (∃ J : M → ℝ≥0∞, Measurable J ∧
        (∀ x ∈ riemannianBallOf g o r, ∀ t, |t| ≤ r / 4 →
          ‖coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 a 1‖ₑ ≤ J x) ∧
        (∫⁻ x in riemannianBallOf g o r, J x ∂μ) ≤
          ENNReal.ofReal ((k : ℝ) * δ * r / 2) * μ (riemannianBallOf g o (8 * r))) ∧
      ((∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
        ⨆ t : Icc (-(r / 4)) (r / 4),
          ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r))) * δ * r / 2) *
          μ (riemannianBallOf g o (8 * r)) ^ 2) ∧
      (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
        ⨆ t : Icc (-(r / 4)) (r / 4),
          ‖dist (Φ t.val xy.1) xy.2 ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
            t.val * (u a xy.1 - u a xy.2) - t.val ^ 2 / 2‖ₑ ∂μ.prod μ) ≤
        ENNReal.ofReal ((2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r))) + (k : ℝ) / 4) *
          δ * r ^ 2) * μ (riemannianBallOf g o (8 * r)) ^ 2 := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hδ0 : 0 < δ := h.tolerance_pos
  have hL : 0 ≤ 1 + δ := by linarith [h.tolerance_pos]
  have hT : 0 < r / 2 := by positivity
  have hbuffer : (1 + δ) * (r / 2) ≤ r := by nlinarith
  obtain ⟨X, hX, hsupp, hXe, hspeed, hflow, J, hJ, hJpoint, hJavg, hmetric⟩ :=
    h.exists_uniform_coordinateFlow_control hEnorm hn hq hδ hRic a
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun y => X y) hc z t
  let μ := riemannianVolumeMeasure I M g
  have hU : IsOpen (riemannianBallOf g o (8 * r)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hgrad6 (x : M) (hx : x ∈ riemannianBallOf g o (6 * r)) :
      X x = gradFun g (u a) x := hXe.self_of_nhdsSet
        (show riemannianEDistOf g o x ≤ ENNReal.ofReal (6 * r) from le_of_lt hx)
  have hdiv0 (x : M) (hx : x ∈ riemannianBallOf g o (3 * r)) : divergenceG g X x = 0 := by
    have hxK : x ∈ riemannianClosedBallOf g o (6 * r) :=
      (le_of_lt hx).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hxU := riemannianBallOf_mono g o (show 3 * r ≤ 8 * r by linarith) hx
    exact (RicciFlow.Geometry.Operator.divergenceG_eq_laplacian_of_gradient_germ g X hU
      (h.smooth a) hxU (hXe.filter_mono (nhds_le_nhdsSet hxK))).trans (h.harmonic a x hxU)
  have haT : |-(r / 4)| < r / 2 := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
  have hbT : |r / 4| < r / 2 := by rw [abs_of_pos (by positivity)]; linarith
  have hscalar (x : M) (hx : x ∈ riemannianBallOf g o r)
      (t : ℝ) (ht : t ∈ Icc (-(r / 4)) (r / 4)) :
      ‖u a (Φ t x) - u a x - t‖ₑ ≤ J x := by
    have hv := PiLp.enorm_apply_le
      (coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 a 1) a
    have hv' : ‖u a (Φ t x) - u a x - t‖ₑ ≤
        ‖coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 a 1‖ₑ := by
      simpa [coordinateValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply] using hv
    exact hv'.trans (hJpoint x hx t (abs_le.mpr ht))
  refine ⟨X, hX, hsupp, hXe, hspeed, hflow, ⟨J, hJ, hJpoint, hJavg⟩, hmetric, ?_⟩
  let C : ℝ := (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r))
  have hC : 0 ≤ C := by positivity
  have hlen : 0 ≤ r / 4 - -(r / 4) := by linarith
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
  have h3R : 3 * (2 * r) = 6 * r := by ring
  have hm := RicciFlow.Geometry.lintegral_pair_iSup_pythagorean_defect_le
    g hEnorm X hX hn o hq (R := 2 * r) (D := 3 * r) (r := r)
    (L := 1 + δ) (T := r / 2) (by positivity) hL hT (by linarith) (by linarith)
    hspeed hdiv0 (by simpa only [h3R] using hRic)
    (f := u a) (by
      rw [h3R]
      exact (h.smooth a).mono (riemannianBallOf_mono g o (by linarith)))
    (by simpa only [h3R] using hgrad6) (by linarith) (by positivity) haT hbT hJ hscalar
  rw [h3R, show 2 * (2 * r) = 4 * r by ring] at hm
  apply hm.trans
  have hb := mul_le_mul' (mul_le_mul'
    (le_rfl : ENNReal.ofReal C * ENNReal.ofReal (4 * r) ≤
      ENNReal.ofReal C * ENNReal.ofReal (4 * r)) hmass) hH
  have hmass1 : μ (riemannianBallOf g o r) ≤ μ (riemannianBallOf g o (8 * r)) :=
    measure_mono (riemannianBallOf_mono g o (by linarith))
  apply (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hb)
    (mul_le_mul' hmass1 hJavg))).trans_eq
  calc
    _ = ((ENNReal.ofReal (r / 4 - -(r / 4)) * ENNReal.ofReal (4 * r) *
        ENNReal.ofReal C * ENNReal.ofReal (4 * r) * ENNReal.ofReal 2 *
        ENNReal.ofReal (δ / (8 * r))) + ENNReal.ofReal (r / 4 - -(r / 4)) *
        ENNReal.ofReal ((k : ℝ) * δ * r / 2)) * μ (riemannianBallOf g o (8 * r)) ^ 2 := by ring
    _ = _ := by
      rw [← ENNReal.ofReal_mul hlen,
        ← ENNReal.ofReal_mul (mul_nonneg hlen (by positivity)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hlen (by positivity)) hC),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hlen (by positivity)) hC)
          (by positivity)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg hlen (by positivity)) hC) (by positivity)) (by norm_num)),
        ← ENNReal.ofReal_mul hlen,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      change (r / 4 - -(r / 4)) * (4 * r) * C * (4 * r) * 2 * (δ / (8 * r)) +
        (r / 4 - -(r / 4)) * ((k : ℝ) * δ * r / 2) = (2 * C + (k : ℝ) / 4) * δ * r ^ 2
      field_simp [hr.ne']
      ring
end CheegerJiangNaber
