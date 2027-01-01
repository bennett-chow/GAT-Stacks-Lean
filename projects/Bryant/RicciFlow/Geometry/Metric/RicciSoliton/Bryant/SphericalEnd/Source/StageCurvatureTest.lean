/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicStageComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSourceIntervals
import RicciFlow.Bamler.Regularity.CurvatureRadiusCylinder

/-! # Curvature control on a physical stage independent of its limiting tangent -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩




open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

open DifferentialGeometry.PDE.RicciFlow
namespace AnchoredBlowdownStage
section Single
variable {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {x : M} {b : P.times} {q : P.flow.Slice b} {d : ℝ≥0} {hd : 0 < (d : ℝ)}
    {u T ε : ℝ} {order : ℕ} (A : AnchoredBlowdownStage (g := g) hdom t p l x b q d hd u T ε order)

/-- Physical closed metric and clock after the two successive parabolic dilations. -/
abbrev metricAtSecondTime (r : ℝ) := scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd)
  (A.slab.metric A.stage ((b : ℝ) + r/(d : ℝ)^2))

abbrev markedClock : ℝ := (d : ℝ)^2 * ((A.slice : ℝ)-(b : ℝ))

/-- Every point of the marked terminal ball has a common admissible two-sided radius
on the original closed flow, including the full time interval around the moving clock. -/
def HasBallCurvatureRadius (D₀ a : ℝ) : Prop :=
  let s := A.markedClock hdom
  let G := A.metricAtSecondTime hdom
  ∀ z ∈ riemannianClosedBallOf (G s) A.mark D₀, ∀ r : ℝ, |r-s| ≤ a^2 →
    ∀ y, riemannianEDistOf (G s) z y < ENNReal.ofReal a → curvDerivNorm 0 (G r) y ≤ a⁻¹^2

/-- Decreasing a positive test radius preserves every bound on the original ball. -/
theorem HasBallCurvatureRadius.mono {D₀ a c : ℝ} (h : A.HasBallCurvatureRadius hdom D₀ a)
    (hc : 0 < c) (hca : c ≤ a) : A.HasBallCurvatureRadius hdom D₀ c := by
  intro z hz r hr y hy
  exact (h z hz r (hr.trans (pow_le_pow_left₀ hc.le hca 2)) y
    (hy.trans_le (ENNReal.ofReal_le_ofReal hca))).trans
    (pow_le_pow_left₀ (inv_nonneg.mpr (hc.le.trans hca)) (inv_anti₀ hc hca) 2)

end Single

variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (htan : P.IsTangentFlowAlong b q Q d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

local notation "R" => physicalSequence A htan hT hε hzero


/-- The stage test bounds the actual curvature radius in every realization on the
original closed source slabs. -/
theorem radius_ge_of_stage_test (B : PhysicalSourceSlabs (R)) (n : ℕ) {D₀ a : ℝ} (ha : 0 < a)
    (h : (A (B.index n)).HasBallCurvatureRadius hdom D₀ a) :
    let i := B.index n
    ∀ z ∈ riemannianClosedBallOf ((R).physicalMetricFamily i (sliceTime A i)) (A i).mark D₀,
      ENNReal.ofReal a ≤ curvatureRadius (B.originalSolution n) z (sliceTime A i) := by
  intro i z hz
  let s := sliceTime A i
  have he (r : ℝ) : (R).physicalMetricFamily i r = (A i).metricAtSecondTime hdom r :=
    physicalMetric_eq_stage A htan hT hε hzero i r
  have hbad : IsCurvatureRadius (B.originalSolution n) z s a := by
    refine ⟨ha,fun r _ hr y hy => ?_⟩
    change curvDerivNorm 0 ((R).physicalMetricFamily i r) y ≤ a⁻¹^2
    change riemannianEDistOf ((R).physicalMetricFamily i s) z y < _ at hy
    rw [he] at hy hz ⊢
    exact h z hz r hr y hy
  exact hbad.le_radius

/-- Conversely, a radius test on a physical realization is independent of its chosen
slab once the entire indicated time buffer belongs to that slab. -/
theorem stage_test_of_radius (B : PhysicalSourceSlabs (R)) (n : ℕ) {D₀ a : ℝ} (ha : 0 < a)
    (htime : ∀ r : ℝ, |r-sliceTime A (B.index n)| ≤ a^2 → r ∈ physicalWindow n)
    (h : ∀ z ∈ riemannianClosedBallOf
      ((R).physicalMetricFamily (B.index n) (sliceTime A (B.index n))) (A (B.index n)).mark D₀,
      ENNReal.ofReal a < curvatureRadius (B.originalSolution n) z (sliceTime A (B.index n))) :
    (A (B.index n)).HasBallCurvatureRadius hdom D₀ a := by
  let i := B.index n
  let s := sliceTime A i
  have he (r : ℝ) : (R).physicalMetricFamily i r = (A i).metricAtSecondTime hdom r :=
    physicalMetric_eq_stage A htan hT hε hzero i r
  intro z hz r hr y hy
  have hball : z ∈ riemannianClosedBallOf ((R).physicalMetricFamily i s) (A i).mark D₀ := by
    rwa [he]
  have hrad := isCurvatureRadius_of_lt (B.originalSolution n) ha (h z hball)
  have hh := hrad.2 r (htime r hr) hr y (by
    change riemannianEDistOf ((R).physicalMetricFamily i s) z y < _
    rwa [he])
  change curvDerivNorm 0 ((R).physicalMetricFamily i r) y ≤ a⁻¹^2 at hh
  rwa [he] at hh

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
