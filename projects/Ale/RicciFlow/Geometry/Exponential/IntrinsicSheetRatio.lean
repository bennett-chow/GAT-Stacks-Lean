/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicSheetVolume
import RicciFlow.Geometry.Integration.EuclideanBallComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Collapse-independent ratio of actual intrinsic exponential sheet counts

The same base volume cancels between the two sheet-volume bounds. Local metric
comparison with Euclidean balls leaves a constant depending only on dimension.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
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

/-- The counts at radius rho and rho/2 satisfy the dimension-only bound
`N(rho) ≤ 10^n N(rho/2)` when rho is at least four diameter margins.
The actual source metric and the actual base volume are used throughout. -/
theorem intrinsicFramedExp_sheet_count_le_ten_pow_mul [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p q : M) {ρ L R : ℝ}
    (hL : 0 ≤ L) (hscale : 4 * L ≤ ρ) (hρR : ρ + L < R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖^2) :
    {z : E | z ∈ Metric.ball (0 : E) ρ ∧
      intrinsicFramedExp g hEnorm p z = q}.encard.toENNReal ≤
      ENNReal.ofReal ((10 : ℝ) ^ Module.finrank ℝ E) *
        {z : E | z ∈ Metric.ball (0 : E) (ρ / 2) ∧
          intrinsicFramedExp g hEnorm p z = q}.encard.toENNReal := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hμ0 : μ univ ≠ 0 := isOpen_univ.measure_ne_zero μ ⟨q, mem_univ q⟩
  have hμfin : μ univ ≠ ⊤ := measure_ne_top μ univ
  have houter := (intrinsicFramedExp_sheet_count_volume_bounds g hEnorm G p q
    hL hρR.le hdiam hloc hmetric).2
  have hinner := (intrinsicFramedExp_sheet_count_volume_bounds g hEnorm G p q
    (s := ρ / 2) hL (by linarith) hdiam hloc hmetric).1
  have hvol := volume_ball_le_mul_volume_ball_of_metric_bounds G
    (s := ρ / 2 - L) (t := ρ + L) (Q := 2) (c := 5) (by norm_num) (by norm_num)
    (by linarith) (fun x hx v => (hcomp x
      (Metric.ball_subset_ball hρR.le hx) v).2)
    (fun x hx v => by
      have h := (hcomp x (Metric.ball_subset_ball (by linarith : ρ / 2 - L ≤ R) hx) v).1
      linarith)
  norm_num only [show (2 : ℝ) * 5 = 10 by norm_num] at hvol
  apply (ENNReal.mul_le_mul_iff_left hμ0 hμfin).mp
  calc
    _ ≤ _ := houter
    _ ≤ _ := hvol
    _ ≤ ENNReal.ofReal ((10 : ℝ) ^ Module.finrank ℝ E) *
        (_ * μ univ) := mul_le_mul_right hinner _
    _ = _ := (mul_assoc _ _ _).symm

/-- The smaller actual fiber is nonempty, and the real ratio of the two finite
sheet counts is bounded solely by dimension. -/
theorem intrinsicFramedExp_sheet_count_ratio_le [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p q : M) {ρ L R : ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ) (hscale : 4 * L ≤ ρ) (hρR : ρ + L < R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖^2) :
    let N := fun r => {z : E | z ∈ Metric.ball (0 : E) r ∧
      intrinsicFramedExp g hEnorm p z = q}.ncard
    0 < N (ρ / 2) ∧ (N ρ : ℝ) / (N (ρ / 2) : ℝ) ≤ (10 : ℝ) ^ Module.finrank ℝ E := by
  let S := fun r => {z : E | z ∈ Metric.ball (0 : E) r ∧
    intrinsicFramedExp g hEnorm p z = q}
  have hfin (r : ℝ) (hr : r < R) : (S r).Finite :=
    finite_intrinsicFramedExp_fiber_ball g hEnorm p q hr hloc
  have hfh := hfin (ρ / 2) (by linarith)
  have hfr := hfin ρ (by linarith)
  have hne : (S (ρ / 2)).Nonempty := by
    have hzero : {z : E | z ∈ Metric.ball (0 : E) (ρ / 2 - L) ∧
        intrinsicFramedExp g hEnorm p z = p}.Nonempty := by
      refine ⟨0, ?_, intrinsicFrame_zero g hEnorm p⟩
      simp only [Metric.mem_ball, dist_self]
      linarith
    have hcount := encard_intrinsicFramedExp_fiber_ball_le_of_riemannianEDist_le
      g hEnorm p p q (s := ρ / 2 - L) hL (hdiam p q) (by linarith) hloc
    simp only [sub_add_cancel] at hcount
    exact Set.encard_pos.mp (hzero.encard_pos.trans_le hcount)
  have hpos : 0 < (S (ρ / 2)).ncard := hne.ncard_pos hfh
  have hbound := intrinsicFramedExp_sheet_count_le_ten_pow_mul
    g hEnorm G p q hL hscale hρR hdiam hloc hmetric hcomp
  change (S ρ).encard.toENNReal ≤ _ * (S (ρ / 2)).encard.toENNReal at hbound
  rw [← hfr.cast_ncard_eq, ← hfh.cast_ncard_eq] at hbound
  simp only [ENat.toENNReal_coe] at hbound
  have hr := (ENNReal.toReal_le_toReal (by simp) (by finiteness)).mpr hbound
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) _)] at hr
  refine ⟨hpos, (div_le_iff₀ (by exact_mod_cast hpos)).mpr hr⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
