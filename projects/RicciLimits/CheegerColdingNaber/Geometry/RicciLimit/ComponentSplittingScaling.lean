/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.ComponentSplitting
import CheegerColdingNaber.Analysis.Elliptic.HarmonicCentering
import CheegerColdingNaber.MeasureTheory.NormalizedProduct
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Operator.HessianAlgebra
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Centering and simultaneous metric-coordinate scaling of actual splitting data. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Arbitrary coordinate constants can be subtracted without changing the
actual local splitting tolerance, ball, Gram errors or Hessian energy. -/
theorem IsComponentSplittingOnBall.sub_const
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε) (b : Fin k → ℝ) :
    IsComponentSplittingOnBall g (fun a x => u a x - b a) o r ε := by
  have hU : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hgrad (a : Fin k) (x : M) (hx : x ∈ riemannianBallOf g o r) :
      gradFun g (fun y => u a y - b a) x = gradFun g (u a) x := by
    rw [Geometry.Connection.gradFun_sub g
      (((h.smooth a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := b a)), Geometry.Connection.gradFun_const, sub_zero]
  have hess (a : Fin k) (x : M) (hx : x ∈ riemannianBallOf g o r) :
      hessTensorAt g (fun y => u a y - b a) x = hessTensorAt g (u a) x := by
    have heq : (fun y => u a y - b a) = fun y => -b a + u a y := by
      funext y
      ring
    rw [heq]
    ext v
    change hessFun g (fun y => -b a + u a y) x (v 0) (v 1) =
      hessFun g (u a) x (v 0) (v 1)
    rw [Geometry.Connection.hessFun_add_const g (-b a) hU (h.smooth a) hx]
  refine ⟨h.radius_pos, h.tolerance_pos, h.mass_ne_zero, h.mass_ne_top,
    fun a => (h.smooth a).sub contMDiffOn_const, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    rw [((contMDiffOn_centered_energy_laplacian g hU (h.smooth a) (b a)).2 x hx).2]
    exact h.harmonic a x hx
  · intro a x hx
    rw [hgrad a x hx]
    exact h.gradient a x hx
  · intro a c
    refine lt_of_eq_of_lt ?_ (h.gram a c)
    apply lintegral_congr_ae
    filter_upwards [ProbabilityTheory.ae_cond_mem hU.measurableSet] with x hx
    rw [hgrad a x hx, hgrad c x hx]
  · intro a
    refine lt_of_eq_of_lt ?_ (h.hessian a)
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ProbabilityTheory.ae_cond_mem hU.measurableSet] with x hx
    rw [hess a x hx]

omit [I.Boundaryless] in
/-- Multiplying the original metric by c, the coordinates by sqrt(c), and the
radius by sqrt(c) preserves the full explicit splitting data. Actual volume
normalization cancels the common factor and the Hessian radius factor cancels
its inverse metric factor. -/
theorem IsComponentSplittingOnBall.scaleMetric
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε c : ℝ} (h : IsComponentSplittingOnBall g u o r ε) (hc : 0 < c) :
    IsComponentSplittingOnBall (DifferentialGeometry.scaleMetric c hc g)
      (fun a => Real.sqrt c • u a)
      o (Real.sqrt c * r) ε := by
  let g' := DifferentialGeometry.scaleMetric c hc g
  let μ := riemannianVolumeMeasure I M g
  let μ' := riemannianVolumeMeasure I M g'
  let U := riemannianBallOf g o r
  let d := ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E
  have hd0 : d ≠ 0 := by dsimp only [d]; positivity
  have hdfin : d ≠ ⊤ := by dsimp only [d]; finiteness
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hball : riemannianBallOf g' o (Real.sqrt c * r) = U :=
    riemannianBallOf_scaleMetric c hc g o r
  have hvol : μ' = d • μ := volume_scaleMetric c hc g
  have hmass : μ' (riemannianBallOf g' o (Real.sqrt c * r)) = d * μ U := by
    rw [hvol, hball, Measure.smul_apply, smul_eq_mul]
  have hcond : μ'[|riemannianBallOf g' o (Real.sqrt c * r)] = μ[|U] := by
    rw [hball]
    apply ProbabilityTheory.cond_eq_of_restrict_eq_smul μ' μ U hd0 hdfin
    rw [hvol, Measure.restrict_smul]
  have hreg (a : Fin k) {x : M} (hx : x ∈ U) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (u a) x := (h.smooth a).contMDiffAt (hU.mem_nhds hx)
  have hgrad (a : Fin k) {x : M} (hx : x ∈ U) :
      gradFun g' (Real.sqrt c • u a) x = c⁻¹ • (Real.sqrt c • gradFun g (u a) x) := by
    rw [show gradFun g' (Real.sqrt c • u a) x =
      c⁻¹ • gradFun g (Real.sqrt c • u a) x from
        gradientFun_scale c hc g (Real.sqrt c • u a) x,
      Geometry.Operator.gradFun_const_smul g (Real.sqrt c)
        ((hreg a hx).mdifferentiableAt (by simp))]
  have hinner (a b : Fin k) {x : M} (hx : x ∈ U) :
      g'.inner x (gradFun g' (Real.sqrt c • u a) x)
        (gradFun g' (Real.sqrt c • u b) x) =
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x) := by
    rw [hgrad a hx, hgrad b hx]
    change (DifferentialGeometry.scaleMetric c hc g).inner x _ _ = _
    rw [scaleMetric_inner]
    simp only [map_smul, smul_apply, smul_eq_mul]
    calc
      _ = (c⁻¹ * (Real.sqrt c) ^ 2) *
          g.inner x (gradFun g (u a) x) (gradFun g (u b) x) := by field_simp
      _ = _ := by rw [Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne', one_mul]
  have hess (a : Fin k) (x : M) :
      hessTensorAt g' (Real.sqrt c • u a) x = Real.sqrt c • hessTensorAt g (u a) x := by
    ext v
    change hessFun g' (Real.sqrt c • u a) x (v 0) (v 1) =
      Real.sqrt c * hessFun g (u a) x (v 0) (v 1)
    rw [show hessFun g' (Real.sqrt c • u a) x = hessFun g (Real.sqrt c • u a) x from
      hessFun_scaleMetric c hc g _ x, hessFun_smul]
    rfl
  have henergy (a : Fin k) (x : M) :
      normSq0S g' x 2 (hessTensorAt g' (Real.sqrt c • u a) x) =
        c⁻¹ * normSq0S g x 2 (hessTensorAt g (u a) x) := by
    rw [hess]
    change normSq0S (DifferentialGeometry.scaleMetric c hc g) x 2 _ = _
    rw [normSq0S_scale, normSq0S_smul, Real.sq_sqrt hc.le]
    field_simp
  refine ⟨mul_pos (Real.sqrt_pos.mpr hc) h.radius_pos, h.tolerance_pos, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · change μ' (riemannianBallOf g' o (Real.sqrt c * r)) ≠ 0
    rw [hmass]
    exact mul_ne_zero hd0 h.mass_ne_zero
  · change μ' (riemannianBallOf g' o (Real.sqrt c * r)) ≠ ⊤
    rw [hmass]
    exact ENNReal.mul_ne_top hdfin h.mass_ne_top
  · intro a
    rw [hball]
    change ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt c * u a x) U
    exact contMDiffOn_const.mul (h.smooth a)
  · intro a x hx
    rw [hball] at hx
    have hconn : LeviCivita g' = LeviCivita g := lcConn_scaleMetric c hc g
    have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hreg a hy).mdifferentiableAt (by simp)
    have hscaled : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (Real.sqrt c • u a) x := by
      change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Real.sqrt c * u a y) x
      exact contMDiffAt_const.mul (hreg a hx)
    rw [hconn, laplacian_scaleMetric c hc (LeviCivita g) g
      ((gradientFun_contMDiffAt g hscaled).mdifferentiableAt (by simp)),
      laplacian_smul_at (LeviCivita g) g (Real.sqrt c) hnear
        ((gradientFun_contMDiffAt g (hreg a hx)).mdifferentiableAt (by simp)),
      h.harmonic a x hx, mul_zero, mul_zero]
  · intro a x hx
    rw [hball] at hx
    rw [hinner a a hx]
    exact h.gradient a x hx
  · intro a b
    change (∫⁻ x, _ ∂μ'[|riemannianBallOf g' o (Real.sqrt c * r)]) < _
    rw [hcond]
    refine lt_of_eq_of_lt ?_ (h.gram a b)
    apply lintegral_congr_ae
    filter_upwards [ProbabilityTheory.ae_cond_mem hU.measurableSet] with x hx
    rw [hinner a b hx]
  · intro a
    change ENNReal.ofReal ((Real.sqrt c * r) ^ 2) *
      (∫⁻ x, ENNReal.ofReal (normSq0S g' x 2 (hessTensorAt g' (Real.sqrt c • u a) x))
        ∂μ'[|riemannianBallOf g' o (Real.sqrt c * r)]) < _
    rw [hcond]
    simp_rw [henergy, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hrad : (Real.sqrt c * r) ^ 2 * c⁻¹ = r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      field_simp
    rw [hrad]
    exact h.hessian a
end DifferentialGeometry
