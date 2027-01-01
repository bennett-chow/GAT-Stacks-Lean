/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Volumes in a compact metric limit and the round three-sphere -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.RoundLimitVolume

open MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform upper bound between two metric quadratic forms bounds the
Riemannian volume of the same set in the two metrics. -/
theorem volume_le_of_metric_bound (g h : SmoothRiemannianMetric I M) {q : ℝ} (hq : 0 < q)
    (hbound : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ q * g.inner x v v)
    (B : Set M) :
    (riemannianVolumeMeasure I M h).real B ≤
      Real.sqrt (q ^ Module.finrank ℝ E) * (riemannianVolumeMeasure I M g).real B := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have h := volumeMeasure_le g h hq hbound B
  rw [Measure.smul_apply, smul_eq_mul] at h
  have htop : ENNReal.ofReal (Real.sqrt (q ^ Module.finrank ℝ E)) * μ B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)
  have hr := ENNReal.toReal_mono htop h
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hr
-- End of volume_le_of_metric_bound

/-- Uniform upper and lower metric comparisons approaching equality imply
convergence of actual Riemannian volumes on any fixed set of a compact manifold. -/
theorem volume_tendsto_of_metric_bounds {P : Type*} {l : Filter P}
    (g : SmoothRiemannianMetric I M) (h : P → SmoothRiemannianMetric I M)
    (q : P → ℝ) (hq : Tendsto q l (𝓝 1)) (hqpos : ∀ᶠ i in l, 0 < q i)
    (hbounds : ∀ᶠ i in l, ∀ (x : M) (v : TangentSpace I x),
      (h i).inner x v v ≤ q i * g.inner x v v ∧
      g.inner x v v ≤ q i * (h i).inner x v v) (B : Set M) :
    Tendsto (fun i => (riemannianVolumeMeasure I M (h i)).real B) l
      (𝓝 ((riemannianVolumeMeasure I M g).real B)) := by
  let V := (riemannianVolumeMeasure I M g).real B
  let c := fun i => Real.sqrt (q i ^ Module.finrank ℝ E)
  have hc : Tendsto c l (𝓝 1) := by
    simpa only [one_pow, Real.sqrt_one, c] using (hq.pow (Module.finrank ℝ E)).sqrt
  have hupper : Tendsto (fun i => c i * V) l (𝓝 V) := by
    simpa only [one_mul] using hc.mul_const V
  have hlower : Tendsto (fun i => V / c i) l (𝓝 V) := by
    have h : Tendsto (fun i => V / c i) l (𝓝 (V / 1)) :=
      Tendsto.div tendsto_const_nhds hc one_ne_zero
    simpa only [div_one] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [hqpos, hbounds] with i hi hb
    apply (div_le_iff₀ (Real.sqrt_pos.2 (pow_pos hi _))).2
    rw [mul_comm]
    exact volume_le_of_metric_bound (h i) g hi (fun x v => (hb x v).2) B
  · filter_upwards [hqpos, hbounds] with i hi hb
    exact volume_le_of_metric_bound g (h i) hi (fun x v => (hb x v).1) B
-- End of volume_tendsto_of_metric_bounds

/-- In dimension three, scaling the metric by a positive number multiplies real
Riemannian volume by the cube of its square root. -/
theorem real_volume_scale_three (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) (B : Set M) :
    (riemannianVolumeMeasure I M (scaleMetric c hc g)).real B =
      (Real.sqrt c) ^ 3 * (riemannianVolumeMeasure I M g).real B := by
  simp only [Measure.real, volume_scale_apply c hc g, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
-- End of real_volume_scale_three

section ComparisonMaps

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [I.Boundaryless]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Once the comparison maps are diffeomorphisms, uniform convergence as
quadratic forms identifies the rescaled total volumes on the original
three-manifold with the total Riemannian volume of the limit. -/
theorem rescaled_total_volume_of_comparison_maps {P : Type*} {l : Filter P}
    (hdim : Module.finrank ℝ E = 3) (g : P → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (Q : P → ℝ) (hQ : ∀ i, 0 < Q i)
    (Φ : P → N ≃ₘ⟮I, I⟯ M) (q : P → ℝ) (hq : Tendsto q l (𝓝 1))
    (hqpos : ∀ᶠ i in l, 0 < q i)
    (hbounds : ∀ᶠ i in l, ∀ (x : N) (v : TangentSpace I x),
      let k := Diffeomorph.pullbackMetric (scaleMetric (Q i) (hQ i) (g i)) (Φ i)
      k.inner x v v ≤ q i * h.inner x v v ∧ h.inner x v v ≤ q i * k.inner x v v) :
    Tendsto (fun i => Real.sqrt (Q i) ^ 3 * (riemannianVolumeMeasure I M (g i)).real univ) l
      (𝓝 ((riemannianVolumeMeasure I N h).real univ)) := by
  let k := fun i => Diffeomorph.pullbackMetric (scaleMetric (Q i) (hQ i) (g i)) (Φ i)
  have hlimit := volume_tendsto_of_metric_bounds h k q hq hqpos hbounds univ
  apply hlimit.congr fun i => ?_
  change (riemannianVolumeMeasure I N (Diffeomorph.pullbackMetric _ (Φ i))).real univ = _
  rw [← real_volume_scale_three hdim (g i) (hQ i) univ]
  simp only [Measure.real, riemannianVolumeMeasure_pullback,
    Measure.map_apply (Φ i).symm.continuous.measurable MeasurableSet.univ, preimage_univ]
-- End of rescaled_total_volume_of_comparison_maps

end ComparisonMaps

/-- The radial integral arising from the area of concentric two-spheres on
the round three-sphere in colatitude coordinates. -/
theorem round_three_radial_integral (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, (4 * Real.pi * a ^ 3) * Real.sin θ ^ 2) =
      2 * Real.pi ^ 2 * a ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi]
  ring
-- End of round_three_radial_integral

end RicciFlow.RoundLimitVolume
