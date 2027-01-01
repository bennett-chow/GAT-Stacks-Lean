/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicEuclideanSheetMeasure

/-! # Exponential sheet bounds against normalized Riemannian volume

The source metric volumes are eliminated by the actual quadratic metric
comparison. The remaining constants are ordinary Euclidean ball volumes
and the dimension, independent of the volume of the collapsed manifold.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
open DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual nested exponential balls dominate and are dominated by normalized
base volume with constants depending only on the original Euclidean model,
the dimension and the diameter bound. No lower base volume is assumed. -/
theorem intrinsicFramedExp_pushforward_normalized_bounds
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p : M) {L R : ℝ}
    (hL : 0 < L) (hsR : 5 * L ≤ R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2) :
    let μ := riemannianVolumeMeasure I M g
    let μ₁ := (μ univ)⁻¹ • μ
    let c := ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E)
    let F := intrinsicFramedExp g hEnorm p
    (c⁻¹ * volume (Metric.ball (0 : E) L)) • μ₁ ≤
      Measure.map F (volume.restrict (Metric.ball (0 : E) (2 * L))) ∧
    Measure.map F (volume.restrict (Metric.ball (0 : E) (4 * L))) ≤
      (c * volume (Metric.ball (0 : E) (5 * L))) • μ₁ := by
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) E G
  let m := μ univ
  let j := ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ Module.finrank ℝ E))
  let c := ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E)
  let F := intrinsicFramedExp g hEnorm p
  let ρ (s : ℝ) := Measure.map F (volume.restrict (Metric.ball (0 : E) s))
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hm0 : m ≠ 0 := isOpen_univ.measure_ne_zero μ ⟨p, mem_univ p⟩
  have hmfin : m ≠ ⊤ := measure_ne_top μ univ
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hcfin : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hjj : j * j = c := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]
  have hpush (s : ℝ) (hs : s + L ≤ R) :
      ν (Metric.ball (0 : E) (s - L)) • μ ≤ (m * j) • ρ s ∧
      m • ρ s ≤ (j * ν (Metric.ball (0 : E) (s + L))) • μ := by
    exact intrinsicFramedExp_pushforward_euclidean_bounds g hEnorm G p hL.le hs
      (by norm_num) hdiam hloc hmetric (fun x hx v => by
        obtain ⟨hl, hu⟩ := hcomp x (Metric.ball_subset_ball (by linarith : s ≤ R) hx) v
        exact ⟨by linarith, hu⟩)
  have hvol (s : ℝ) (hs : s ≤ R) :
      volume (Metric.ball (0 : E) s) ≤ j * ν (Metric.ball (0 : E) s) ∧
      ν (Metric.ball (0 : E) s) ≤ j * volume (Metric.ball (0 : E) s) := by
    have hl := Measure.le_iff.mp (volumeMeasure_restrict_le G euclideanMetric
      (by norm_num : (0 : ℝ) < 2) measurableSet_ball (fun x hx v => by
        change inner ℝ (show E from v) (show E from v) ≤ 2 * G.inner x v v
        rw [real_inner_self_eq_norm_sq]
        have hh := (hcomp x (Metric.ball_subset_ball hs hx) v).1
        linarith)) univ MeasurableSet.univ
    have hu := Measure.le_iff.mp (volumeMeasure_restrict_le euclideanMetric G
      (by norm_num : (0 : ℝ) < 2) measurableSet_ball (fun x hx v => by
        change G.inner x v v ≤ 2 * inner ℝ (show E from v) (show E from v)
        rw [real_inner_self_eq_norm_sq]
        exact (hcomp x (Metric.ball_subset_ball hs hx) v).2)) univ MeasurableSet.univ
    simpa only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
      riemannianVolumeMeasure_euclideanMetric] using And.intro hl hu
  have hlo : volume (Metric.ball (0 : E) L) • μ ≤ (m * c) • ρ (2 * L) := by
    have hp := (hpush (2 * L) (by linarith)).1
    rw [show 2 * L - L = L by ring] at hp
    calc
      _ ≤ (j * ν (Metric.ball (0 : E) L)) • μ := by
        gcongr
        exact (hvol L (by linarith)).1
      _ = j • (ν (Metric.ball (0 : E) L) • μ) := mul_smul ..
      _ ≤ j • ((m * j) • ρ (2 * L)) := by gcongr
      _ = _ := by rw [← mul_smul, mul_left_comm, hjj]
  have hhi : m • ρ (4 * L) ≤ (c * volume (Metric.ball (0 : E) (5 * L))) • μ := by
    have hp := (hpush (4 * L) (by linarith)).2
    rw [show 4 * L + L = 5 * L by ring] at hp
    calc
      _ ≤ (j * ν (Metric.ball (0 : E) (5 * L))) • μ := hp
      _ ≤ (j * (j * volume (Metric.ball (0 : E) (5 * L)))) • μ := by
        gcongr
        exact (hvol (5 * L) hsR).2
      _ = _ := by rw [← mul_assoc, hjj]
  change (c⁻¹ * volume (Metric.ball (0 : E) L)) • (m⁻¹ • μ) ≤ ρ (2 * L) ∧
    ρ (4 * L) ≤ (c * volume (Metric.ball (0 : E) (5 * L))) • (m⁻¹ • μ)
  constructor
  · calc
      _ = c⁻¹ • (m⁻¹ • (volume (Metric.ball (0 : E) L) • μ)) := by
        simp only [← mul_smul]
        congr 1
        ring
      _ ≤ c⁻¹ • (m⁻¹ • ((m * c) • ρ (2 * L))) := by gcongr
      _ = _ := by
        rw [mul_smul, ← mul_smul m⁻¹ m, ENNReal.inv_mul_cancel hm0 hmfin, one_smul,
          ← mul_smul, ENNReal.inv_mul_cancel hc0 hcfin, one_smul]
  · calc
      _ = m⁻¹ • (m • ρ (4 * L)) := by
        rw [← mul_smul, ENNReal.inv_mul_cancel hm0 hmfin, one_smul]
      _ ≤ m⁻¹ • ((c * volume (Metric.ball (0 : E) (5 * L))) • μ) := by gcongr
      _ = _ := smul_comm ..

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
