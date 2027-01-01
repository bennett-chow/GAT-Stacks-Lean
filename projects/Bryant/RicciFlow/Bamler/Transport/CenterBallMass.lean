/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricFirstMoment
import RicciFlow.Geometry.Metric.DiracMoment
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Bamler.Transport.Neighborhoods

/-!
# Source-ball mass from one actual center and transport distance

One Hn-center of a reference pole controls the first moment of every other
pole at the same source slice. The resulting ball-mass estimate has no
second-center budget, including when either pole is at the source time.
These are same-kernel transport dependencies for Bamler I Section 9;
no source slice-volume or covering headline is claimed here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The first moment of any second pole about one actual Hn-center is bounded
by the reference pole's root budget and their actual transport distance.
Both poles may lie at the common source time. -/
theorem firstMoment_le_of_isHnCenter
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (p q : SlabPoint M a b)
    (has : a ≤ s) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1)
    {z : M} (hz : IsHnCenter g K p.1 p.2.1 s z) :
    (∫ y, (riemannianEDistOf (g s) z y).toReal
      ∂conjugateKernelMeasure g K q.2.1 q.1 s) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (p.2.1 - s)) +
        distanceAt g K hK p q has hsp hsq := by
  let μ := conjugateKernelProbability g K hK has hsp p.2.2.2 p.1
  let ν := conjugateKernelProbability g K hK has hsq q.2.2.2 q.1
  have ht := riemannianWassersteinOne_toReal_triangle (g s)
    (Measure.dirac z).toProbabilityMeasure μ ν
  have hc := hz.wassersteinOne_dirac_le hK has p.2.2.2
  have h := ht.trans (add_le_add hc le_rfl)
  rw [riemannianWassersteinOne_dirac_toReal_eq_integral] at h
  exact h

/-- A positive-radius source ball about one actual center captures the
Markov lower mass bound of every second pole, using only its transport
separation from the reference pole. The actual Dirac endpoints are retained. -/
theorem one_sub_div_le_ball_of_isHnCenter
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s R : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (p q : SlabPoint M a b)
    (has : a ≤ s) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1)
    {z : M} (hz : IsHnCenter g K p.1 p.2.1 s z) (hR : 0 < R) :
    1 - (Real.sqrt (Hn (Module.finrank ℝ E) * (p.2.1 - s)) +
      distanceAt g K hK p q has hsp hsq) / R ≤
        (conjugateKernelMeasure g K q.2.1 q.1 s).real
          (riemannianBallOf (g s) z R) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  have he : riemannianBallOf (g s) z R = Metric.ball z R := by
    ext y
    change edist z y < ENNReal.ofReal R ↔ dist y z < R
    rw [edist_lt_ofReal, dist_comm]
  rw [he]
  have hm := one_sub_firstMoment_div_le_real_measure_ball
    (conjugateKernelProbability g K hK has hsq q.2.2.2 q.1) z hR
  have hf := firstMoment_le_of_isHnCenter hK p q has hsp hsq hz
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hf hR.le) 1).trans hm

end RicciFlow.Bamler.Transport
