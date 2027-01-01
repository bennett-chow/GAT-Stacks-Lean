/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalRebaseAtPole
import RicciFlow.VolumeDichotomy.RescaledKernelHeatBounds
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

/-! # Transporting weighted estimates back from the recentered pole -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In the original spatial coordinates, the based measure is the
inverse-pole-diffeomorphism pushforward of the recanonicalized row. -/
def transportedPoleMeasure (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) (Q h : ℝ) (x : M) (s : ℝ) : Measure M :=
  let φ := canonicalPoleDiffeomorph hn (h / Q)
  (μ (φ x) ((s - h) / (Q - h))).map φ.symm

theorem transportedPoleMeasure_probability (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t)) (Q h : ℝ)
    (x : M) (s : ℝ) : IsProbabilityMeasure (transportedPoleMeasure hn μ Q h x s) := by
  let φ := canonicalPoleDiffeomorph hn (h / Q)
  let : IsProbabilityMeasure (μ (φ x) ((s - h) / (Q - h))) := hprob _ _
  exact (Measure.isProbabilityMeasure_map_iff φ.symm.continuous.measurable.aemeasurable).2
    (hprob _ _)

private theorem gradient_rebase_algebra {Q h s F Z : ℝ} (hQ : Q ≠ 0) (hh : Q - h ≠ 0)
    (hF : F ≠ 0) (hZ : Z ≠ 0) (P R : ℝ) :
    (1 - h / Q) * P / F - (Q - s)^2 * R / (Q * F) =
      ((1 - h / Q) * Z / F) *
        (P / Z - (Q - h - (s - h))^2 * R / ((Q - h) * Z)) := by
  field_simp
  ring

/-- The exact squared-gradient transfer includes the change in potential
normalization. The metric is identified by the very same spatial map. -/
theorem centered_gradient_rebase_at_pole (hn : normalizedGradientRicciSoliton g f)
    {Q h s : ℝ} (hQ : 0 < Q) (hh : h < Q) (hs : s < Q) (x y : M)
    (hf : 0 < f x) (hF : 0 < scalarCanonicalPotential hn (h / Q) x) :
    let φ := canonicalPoleDiffeomorph hn (h / Q)
    normGradSqFun (localSignScaledMetric hn Q hQ s) (localSignCenteredPotential hn Q (f x) s) y =
      (scalarCanonicalPotential hn (h / Q) x / f x) *
        normGradSqFun (localSignScaledMetric hn (Q - h) (sub_pos.mpr hh) (s - h))
          (localSignCenteredPotential hn (Q - h) (f (φ x)) (s - h)) (φ y) := by
  intro φ
  have ha := (div_lt_one hQ).mpr hh
  have hb : (s-h)/(Q-h) < 1 := (div_lt_one (sub_pos.mpr hh)).mpr (by linarith)
  have ht : h/Q + (1-h/Q)*((s-h)/(Q-h)) = s/Q := by
    field_simp [hQ.ne', (sub_pos.mpr hh).ne']
    ring
  have htr := scalarCanonicalPotential_rebase hn ha hb y
  rw [ht] at htr
  have hz : scalarCanonicalPotential hn (h/Q) x = (1-h/Q) * f (φ x) := rfl
  have hpos : 0 < f (φ x) := pos_of_mul_pos_right (hz ▸ hF) (sub_pos.mpr ha).le
  have he : metricScalarAt (localSignScaledMetric hn Q hQ s) y = metricScalarAt
      (localSignScaledMetric hn (Q-h) (sub_pos.mpr hh) (s-h)) (φ y) := by
    rw [scalarBlowupMetric_rebase_at_pole hn hQ hh hs, metricScalarAt_pullback]
  rw [localSign_centered_gradient_sq hn hQ hs hf,
    localSign_centered_gradient_sq hn (sub_pos.mpr hh) (by linarith) hpos,
    hz, he, htr]
  exact gradient_rebase_algebra hQ.ne' (sub_pos.mpr hh).ne' hf.ne' hpos.ne' _ _

/-- The old centered value is the old pole value plus a normalized new coordinate. -/
theorem centered_value_from_rebased (hn : normalizedGradientRicciSoliton g f)
    {Q h s : ℝ} (hQ : 0 < Q) (hh : h < Q) (hs : s < Q) (x y : M)
    (hf : 0 < f x) (hF : 0 < scalarCanonicalPotential hn (h / Q) x) :
    let φ := canonicalPoleDiffeomorph hn (h / Q)
    localSignCenteredPotential hn Q (f x) s y =
      Real.sqrt (scalarCanonicalPotential hn (h / Q) x / f x) *
        localSignCenteredPotential hn (Q - h) (f (φ x)) (s - h) (φ y) +
        localSignCenteredPotential hn Q (f x) h x := by
  intro φ
  rw [centeredPotential_rebase_at_pole hn hQ hh hs x y hf, ← mul_assoc,
    ← Real.sqrt_mul (div_pos hF hf).le]
  rw [show scalarCanonicalPotential hn (h / Q) x / f x *
      (f x / scalarCanonicalPotential hn (h / Q) x) = 1 by field_simp]
  ring_nf

end RicciFlow.VolumeDichotomy
