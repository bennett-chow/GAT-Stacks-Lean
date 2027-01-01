/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

/-!
# Local volume bounds from scalar noncollapse

A scalar bound on a buffered ball yields the same volume constant at every
center in an inner closed ball. For a sequence with a locally uniform curvature
bound, one positive small radius works for all such centers and all sufficiently
late terms. The radius can also satisfy the local injectivity scale constraint.

The scalar noncollapse hypothesis is the one in Chow et al., *The Ricci Flow:
Techniques and Applications*, Part IV, Chapter 28, Theorems 28.6 and 28.9
(`MSM206/tex/chapters/chapter28.tex`, labels `notes_and_commentary:lbl266` and
`notes_and_commentary:lbl277`). This module proves the local consequence; it
does not assume or claim to prove Perelman's no-local-collapsing theorem.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Integral.Measure Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M

/-- A scalar bound on a buffered ball gives the same noncollapse constant at
all centers in its inner closed ball. -/
theorem volume_ball_lower_bound_of_local_scalar_le
    (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (hnoncollapse : ∀ p a, 0 < a →
      (∀ y ∈ riemannianBallOf g p a, metricScalarAt g y ≤ (a ^ 2)⁻¹) →
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g p a))
    (p : M) {r R a S : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hra : r + a ≤ R)
    (hsmall : a ^ 2 * S ≤ 1)
    (hscalar : ∀ y ∈ riemannianBallOf g p R, metricScalarAt g y ≤ S)
    {x : M} (hx : x ∈ riemannianClosedBallOf g p r) :
    ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g x a) := by
  apply hnoncollapse x a ha
  intro y hy
  have hxy : y ∈ riemannianBallOf g p R := by
    calc
      riemannianEDistOf g p y ≤ riemannianEDistOf g p x + riemannianEDistOf g x y :=
        riemannianEDistOf_triangle g p x y
      _ ≤ ENNReal.ofReal r + riemannianEDistOf g x y := add_le_add hx le_rfl
      _ < ENNReal.ofReal r + ENNReal.ofReal a :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hy
      _ = ENNReal.ofReal (r + a) := (ENNReal.ofReal_add hr ha.le).symm
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hra
  exact (hscalar y hxy).trans (by
    rw [← one_div]
    exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by nlinarith))

private theorem exists_small_radius {r R : ℝ} (hrR : r < R) (S C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ r + a ≤ R ∧ a ^ 2 * S ≤ 1 ∧ a ^ 4 * C ^ 2 ≤ 1 := by
  let B := |S| + |C| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let a := min (R - r) (min 1 B⁻¹)
  have ha : 0 < a := lt_min (sub_pos.mpr hrR) (lt_min zero_lt_one (inv_pos.mpr hB))
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haB : a * B ≤ 1 := (le_div_iff₀ hB).mp (by
    simpa only [one_div] using
      (show a ≤ B⁻¹ from (min_le_right _ _).trans (min_le_right _ _)))
  have haS : a * |S| ≤ 1 := by
    have hh : |S| ≤ B := by dsimp [B]; linarith [abs_nonneg C]
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans haB
  have haC : a * |C| ≤ 1 := by
    have hh : |C| ≤ B := by dsimp [B]; linarith [abs_nonneg S]
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans haB
  have haa : a ^ 2 ≤ a := by nlinarith
  have hSa : a ^ 2 * S ≤ 1 := calc
    a ^ 2 * S ≤ a ^ 2 * |S| := mul_le_mul_of_nonneg_left (le_abs_self S) (sq_nonneg a)
    _ ≤ a * |S| := mul_le_mul_of_nonneg_right haa (abs_nonneg S)
    _ ≤ 1 := haS
  have hCa : a ^ 2 * |C| ≤ 1 :=
    (mul_le_mul_of_nonneg_right haa (abs_nonneg C)).trans haC
  refine ⟨a, ha, ?_, hSa, ?_⟩
  · have hh : a ≤ R - r := min_le_left _ _
    linarith
  · have hh := sq_le_sq₀ (mul_nonneg (sq_nonneg a) (abs_nonneg C)) zero_le_one |>.mpr hCa
    simpa only [mul_pow, sq_abs, one_pow, ← pow_mul] using hh

namespace CheegerGromovCompactness
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

/-- Locally uniform scalar upper bounds and scalar noncollapse give a single
positive volume scale for all centers in a fixed ball, eventually in the sequence.
The additional scale constraint is the one used by local injectivity estimates. -/
theorem PointedRiemannianSeq.exists_volume_scale_of_scalar_noncollapse
    (X : PointedRiemannianSeq I) (κ : ℝ)
    (hnoncollapse : ∀ i (p : (X.obj i).M) a, 0 < a →
      (∀ y ∈ riemannianBallOf (X.obj i).metric p a,
        metricScalarAt (X.obj i).metric y ≤ (a ^ 2)⁻¹) →
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
          (riemannianBallOf (X.obj i).metric p a))
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (S : ℝ)
    (hscalar : ∀ᶠ i in atTop, ∀ y ∈
      riemannianBallOf (X.obj i).metric (X.obj i).basepoint R,
        metricScalarAt (X.obj i).metric y ≤ S) (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ i in atTop, ∀ x ∈
        riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
            (riemannianBallOf (X.obj i).metric x a) := by
  obtain ⟨a, ha, hra, hSa, hCa⟩ := exists_small_radius hrR S C
  refine ⟨a, ha, hra, hCa, ?_⟩
  filter_upwards [hscalar] with i hi x hx
  exact volume_ball_lower_bound_of_local_scalar_le (X.obj i).metric κ
    (hnoncollapse i) (X.obj i).basepoint hr ha hra hSa hi hx

/-- A locally uniform full-curvature bound supplies the scalar upper bound needed
for the all-center small-ball volume estimate, in every finite dimension. -/
theorem PointedRiemannianSeq.exists_volume_scale_of_curvature_bound
    (X : PointedRiemannianSeq I) (κ : ℝ)
    (hnoncollapse : ∀ i (p : (X.obj i).M) a, 0 < a →
      (∀ y ∈ riemannianBallOf (X.obj i).metric p a,
        metricScalarAt (X.obj i).metric y ≤ (a ^ 2)⁻¹) →
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
          (riemannianBallOf (X.obj i).metric p a))
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (K : ℝ)
    (hcurv : ∀ᶠ i in atTop, ∀ y ∈
      riemannianBallOf (X.obj i).metric (X.obj i).basepoint R,
        Real.sqrt (normSq0S (X.obj i).metric y 4 (metricRm04At (X.obj i).metric y)) ≤ K)
    (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ i in atTop, ∀ x ∈
        riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
            (riemannianBallOf (X.obj i).metric x a) := by
  apply X.exists_volume_scale_of_scalar_noncollapse κ hnoncollapse hr hrR
    ((Module.finrank ℝ E : ℝ) ^ 2 * K) ?_ C
  filter_upwards [hcurv] with i hi y hy
  exact (le_abs_self _).trans ((scalar_abs_le_rm (X.obj i).metric y).trans
    (mul_le_mul_of_nonneg_left (hi y hy) (sq_nonneg _)))

end CheegerGromovCompactness
end DifferentialGeometry
