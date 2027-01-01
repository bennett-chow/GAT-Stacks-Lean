/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.AVR
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChowLuYang

/-! Concrete geometric contracts for Li–Wang II, arXiv:2301.08430v1,
Definitions 5.14, 6.16, 6.18, Proposition 6.20 and proof of Corollary 6.25.
The published inputs below are explicit hypotheses, not proved library theorems.
The supplied measures must be the chosen minimal conjugate heat kernel measures;
the fixed-model regularity statement records their application to those measures.
-/
noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def scalarCanonicalMetric {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (t : ℝ) : SmoothRiemannianMetric I M :=
  canonicalMetricFamily g f 1 hn.1 hn.2.1 t

def scalarCanonicalPotential {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (t : ℝ) (x : M) : ℝ :=
  (1-t) * canonicalPotential g f 1 hn.1 hn.2.1 t x

def scalarCanonicalScalar {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (t : ℝ) (x : M) : ℝ :=
  metricScalarAt (scalarCanonicalMetric hn t) x

def scalarCanonicalRicciSq {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (t : ℝ) (x : M) : ℝ :=
  Tensor0SBundle.normSq0S (scalarCanonicalMetric hn t) x 2
    (metricRicciAt (scalarCanonicalMetric hn t) x)

/-- Two-sided radius test with the forward interval truncated at the extinction
time 1. Spatial balls use the pole-time metric, as in Li–Wang Definition 5.14. -/
def AdmissibleCurvatureCylinder {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (x : M) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ t : ℝ, -ρ^2 ≤ t → t ≤ ρ^2 → t < 1 →
    ∀ y ∈ riemannianBallOf g x ρ,
      Real.sqrt (Tensor0SBundle.normSq0S (scalarCanonicalMetric hn t) y 4
        (metricRm04 (scalarCanonicalMetric hn t) y)) ≤ (ρ⁻¹)^2

/-- Exact one-coordinate tests, including integrability so Bochner integral
totalization cannot supply a spurious splitting or staticity witness. -/
structure SingleHeatCoordinateTest {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (μ : ℝ → Measure M) (ε r : ℝ) (Y : ℝ → M → ℝ) : Prop where
  epsilon_pos : 0 < ε
  epsilon_lt_one : ε < 1
  radius_pos : 0 < r
  probability : ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2), IsProbabilityMeasure (μ t)
  spatial_smooth : ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2),
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (Y t)
  heat : ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2), ∀ y,
    HasDerivAt (fun s => Y s y)
      (laplacian (LeviCivita (scalarCanonicalMetric hn t))
        (scalarCanonicalMetric hn t) (Y t) y) t
  coordinate_integrable : ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2), Integrable (Y t) (μ t)
  centered : ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2), ∫ y, Y t y ∂μ t = 0
  defect_integrable : ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2),
    Integrable (fun y => |normGradSqFun (scalarCanonicalMetric hn t) (Y t) y - 1|) (μ t)
  defect_time_integrable : IntegrableOn
    (fun t => ∫ y, |normGradSqFun (scalarCanonicalMetric hn t) (Y t) y - 1| ∂μ t)
    (Icc (-ε⁻¹*r^2) (-ε*r^2))
  defect : (r⁻¹)^2 * (∫ t in Icc (-ε⁻¹*r^2) (-ε*r^2),
    ∫ y, |normGradSqFun (scalarCanonicalMetric hn t) (Y t) y - 1| ∂μ t) ≤ ε
  ricci_integrable : ∀ᵐ t ∂(volume.restrict (Icc (-ε⁻¹*r^2) (-ε*r^2))),
    Integrable (scalarCanonicalRicciSq hn t) (μ t)
  ricci_time_integrable : IntegrableOn
    (fun t => ∫ y, scalarCanonicalRicciSq hn t y ∂μ t)
    (Icc (-ε⁻¹*r^2) (-ε*r^2))
  static_ricci : r^2 * (∫ t in Icc (-ε⁻¹*r^2) (-ε*r^2),
    ∫ y, scalarCanonicalRicciSq hn t y ∂μ t) ≤ ε
  scalar_integrable : ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2),
    Integrable (scalarCanonicalScalar hn t) (μ t)
  static_scalar : ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2),
    r^2 * (∫ y, scalarCanonicalScalar hn t y ∂μ t) ≤ ε

/-- Fixed-model application of Proposition 6.20: an admissible radius strictly
below εr follows from rRm ≥ εr, without introducing a fake radius function. -/
def LiWangRegularityStatement {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) (ε : ℝ) : Prop :=
  ∀ (x : M) (r : ℝ) (Y : ℝ → M → ℝ),
    SingleHeatCoordinateTest hn (μ x) ε r Y →
    ∀ ρ : ℝ, 0 < ρ → ρ < ε*r → AdmissibleCurvatureCylinder hn x ρ

/-- Fixed-radius consequence of the proof of Li–Wang Corollary 6.25.
An admissible radius 5/2 would force rRm ≥ 5/2, contradicting rRm < 2. -/
def ZeroAVRCylinderExclusionStatement {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hn : normalizedGradientRicciSoliton g f) : Prop :=
  (∀ o, BallVolumeRatioLimit g o 0) →
    ∀ x, ¬ AdmissibleCurvatureCylinder hn x (5/2)

theorem no_singleHeatCoordinateTest_of_zero_avr
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {μ : M → ℝ → Measure M} {ε r : ℝ}
    (hreg : LiWangRegularityStatement hn μ ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hzero : ∀ o, BallVolumeRatioLimit g o 0) (hscale : 3 ≤ ε * r)
    (x : M) (Y : ℝ → M → ℝ) : ¬ SingleHeatCoordinateTest hn (μ x) ε r Y := by
  intro htest
  exact hexclude hzero x (hreg x r Y htest (5/2) (by norm_num) (by linarith))

theorem admissibleCurvatureCylinder_of_flat
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (hflat : ∀ y, metricRm04At g y = 0) (x : M) (ρ : ℝ) (hρ : 0 < ρ) :
    AdmissibleCurvatureCylinder hn x ρ := by
  refine ⟨hρ, ?_⟩
  intro t _ _ ht y _
  have htd : t ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]
    linarith
  have hzero : metricRm04 (scalarCanonicalMetric hn t) y = 0 := by
    ext slots
    change metricRm04 (canonicalMetricFamily g f 1 hn.1 hn.2.1 t) y slots = 0
    rw [canonicalMetricFamily_metricRm04 g f 1 hn.1 hn.2.1 htd]
    have hz := hflat (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
      (canonicalFlowParameter 1 t) y)
    change metricRm04 g _ = 0 at hz
    rw [hz]
    simp
  rw [hzero, (Tensor0SBundle.normSq0S_eq_zero_iff _ y 4 0).2 rfl, Real.sqrt_zero]
  positivity

theorem scalar_pos_of_zero_avr_cylinder_exclusion [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hzero : ∀ o, BallVolumeRatioLimit g o 0) (x : M) :
    0 < metricScalarAt g x := by
  have hnonneg := normalizedGradientRicciSoliton_scalar_nonneg hn x
  by_contra hnot
  have hz : metricScalarAt g x = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  have hGaussian : isGaussianGradientRicciSoliton (E := E) g f 1 :=
    normalizedGradientRicciSoliton_isGaussian_of_scalar_eq_zero (I := I) hn hz
  have hflat : ∀ y : M, metricRm04At g y = 0 :=
    (normalizedGradientRicciSoliton_isGaussian_iff_metricRm04At_eq_zero (I := I) hn).mp hGaussian
  exact hexclude hzero x (admissibleCurvatureCylinder_of_flat hn hflat x (5/2) (by norm_num))

end RicciFlow.VolumeDichotomy
