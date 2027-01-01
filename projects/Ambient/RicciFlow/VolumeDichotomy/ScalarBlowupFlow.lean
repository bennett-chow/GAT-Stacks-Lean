/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.RescaledNeighborhood
import RicciFlow.VolumeDichotomy.ScalarScaleDerivatives
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # Scalar rescaling on a common interval and spatial noncollapse -/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- The scalar-curvature version of spatial noncollapse. The same constant
works at every center and radius. Li–Wang II, Theorem 1.2 and Corollary 3.22
supply this for all slices of a fixed canonical shrinker, uniformly in time. -/
def ScalarBallNoncollapse (g : SmoothRiemannianMetric I M) (κ : ℝ) : Prop :=
  ∀ (x : M) (r : ℝ), 0 < r →
    (∀ y ∈ riemannianBallOf g x r, metricScalarAt g y ≤ (r⁻¹)^2) →
    ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g x r)

/-- Homothety preserves the constant in spatial noncollapse. -/
theorem ScalarBallNoncollapse.scaleMetric {g : SmoothRiemannianMetric I M} {κ : ℝ}
    (h : ScalarBallNoncollapse g κ) (Q : ℝ) (hQ : 0 < Q) :
    ScalarBallNoncollapse (DifferentialGeometry.scaleMetric Q hQ g) κ := by
  intro x r hr hscalar
  let a := r / Real.sqrt Q
  have hs := Real.sqrt_pos.mpr hQ
  have ha : 0 < a := div_pos hr hs
  have hr' : Real.sqrt Q * a = r := by dsimp [a]; field_simp
  have hb : riemannianBallOf (DifferentialGeometry.scaleMetric Q hQ g) x r =
      riemannianBallOf g x a := by
    rw [← hr', riemannianBallOf_scaleMetric]
  have hv := h x a ha (by
    intro y hy
    have hy' := hscalar y (hb.symm ▸ hy)
    rw [metricScalarAt_scaleMetric] at hy'
    have hi : metricScalarAt g y ≤ Q * (r⁻¹)^2 := by
      calc
        _ = Q * (Q⁻¹ * metricScalarAt g y) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hy' hQ.le
    convert hi using 1
    simp [a, div_eq_mul_inv, mul_pow, Real.sq_sqrt hQ.le])
  rw [hb, volume_scale_apply]
  calc
    ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) =
        ENNReal.ofReal (Real.sqrt Q) ^ Module.finrank ℝ E *
          ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) := by
      rw [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (pow_nonneg hs.le _), ← hr', mul_pow]
      ring_nf
    _ ≤ _ := mul_le_mul_right hv _

section Canonical
variable [I.Boundaryless] [T2Space (TangentBundle I M)] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- For any positive scalar scale the canonical rescaling is a genuine Ricci flow
through every common interval contained in its natural domain. -/
theorem scalarBlowupMetric_isSolutionOn (hn : normalizedGradientRicciSoliton g f)
    {Q : ℝ} (hQ : 0 < Q) (D : RealTimeInterval) (ht : ∀ s ∈ D.carrier, s < Q) :
    IsSolutionOn
      ({ base.metric := scalarBlowupMetric hn hQ } : SolutionOn (I := I) (M := M) D) := by
  have h0 : (0 : ℝ) ∈ scalarScaleTimeInterval.carrier := by
    change (0 : ℝ) < 1
    norm_num
  have hp := parabolicSolution_isSolutionOn
    (scalarScaleSolution hn) (scalarScaleSolution_isSolution hn) 0 Q hQ h0
  have hd (s : ℝ) (hs : s ∈ D.carrier) : parabolicTime 0 Q s < 1 := by
    simpa [parabolicTime] using (div_lt_one hQ).mpr (ht s hs)
  have hsol := isSolutionOn_timeRestrict (D' := D) hp
    (fun s hs => hd s hs) (fun s hs => hd s (D.regular_subset hs))
  let G := fun s : ℝ => scaleMetric Q hQ (scalarCanonicalMetric hn (0 + s / Q))
  change IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := M) D) at hsol
  have heq : G = scalarBlowupMetric hn hQ := by
    funext s
    simp only [G, scalarBlowupMetric, zero_add]
  rwa [heq] at hsol

theorem scalarBlowupMetric_complete (hn : normalizedGradientRicciSoliton g f)
    {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) : RiemannianMetricComplete (scalarBlowupMetric hn hQ s) :=
  RiemannianMetricComplete.scaleMetric (canonicalMetricFamily_complete g f 1 hn.1 hn.2.1
    (mem_canonicalTimeDomain_iff.mpr (by linarith [(div_lt_one hQ).mpr hs]))) Q hQ

theorem scalarBlowupMetric_noncollapse (hn : normalizedGradientRicciSoliton g f) {κ Q s : ℝ}
    (hκ : ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) κ)
    (hQ : 0 < Q) (hs : s < Q) : ScalarBallNoncollapse (scalarBlowupMetric hn hQ s) κ :=
  (hκ (s / Q) ((div_lt_one hQ).mpr hs)).scaleMetric Q hQ

end Canonical
end RicciFlow.VolumeDichotomy
