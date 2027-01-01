/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicStageComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSourceIntervals
import RicciFlow.Bamler.Regularity.CurvatureRadiusCylinder

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageCurvatureTest
import RicciFlow.Bamler.Regularity.BufferedCurvatureJets
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling

/-! # Two-sided Shi estimates on the original marked closed ball -/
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

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))

omit [∀ n, NeZero (d n)] in
/-- One finite radius test gives a positive two-sided time buffer and uniform bounds
at every order on the same fixed spatial labels of the original closed flows. -/
theorem closed_jets_of_ball_radius {a R : ℝ} (ha : 0 < a) (hu : u < 0)
    (hT : Tendsto T atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, (A n).HasBallCurvatureRadius hdom R a) :
    ∃ δ > (0:ℝ), δ ≤ 1/2 ∧ δ ≤ -u/4 ∧ ∃ C : ℕ → ℝ, ∀ᶠ n in atTop,
      ∀ z ∈ riemannianClosedBallOf ((A n).metricAtSecondTime hdom (sliceTime A n)) (A n).mark R,
      ∀ v : ℝ, |v-sliceTime A n| ≤ δ → ∀ j,
        curvDerivNorm j ((A n).metricAtSecondTime hdom v) z ≤ C j := by
  obtain ⟨δ, hδ, hδ₁, C, H⟩ := RicciFlow.Bamler.Regularity.exists_two_sided_curvature_jets_of_radius
    (M := S.Space) (half_pos ha)
  let η := min δ (-u/4)
  have hη : 0 < η := lt_min hδ (by linarith)
  refine ⟨η, hη, (min_le_left ..).trans hδ₁, min_le_right .., C, ?_⟩
  have hclock := tendsto_sliceTime A hε
  filter_upwards [hr, hT.eventually_gt_atTop (2-u), hclock.eventually_const_lt
    (show u-1 < u by linarith)] with n hn hTn hsn
  intro z hz v hv j
  let c := (d n : ℝ)^2
  have hc : 0 < c := sq_pos_of_pos (hd n)
  let s := sliceTime A n
  let G := (A n).metricAtSecondTime hdom
  have hT₀ : 0 < T n := by linarith
  let I := RealTimeInterval.openClosed (-(T n)) 0 0 ⟨by linarith,le_rfl⟩
  let flow : SolutionOn (I := I₄) (M := S.Space) I := ⟨⟨G⟩⟩
  have hf : RicciFlow.Geometry.Flow.IsRicciFlowOn G (Ioc (-(T n)) 0) := by
    apply (((A n).slab.ricci (A n).stage).parabolic c hc (b : ℝ)).mono
    intro w hw
    change (b : ℝ)+w/c ∈ Ioc (A n).lower (b : ℝ)
    refine ⟨(A n).window.trans ?_, add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      hw.2 hc.le)⟩
    rw [sub_eq_add_neg, ← neg_div]
    exact add_lt_add_right (div_lt_div_of_pos_right hw.1 hc) _
  have hslow : -(T n) + 1 < s := by dsimp only [s]; linarith
  have hsup : s < u := (A n).slice_time.2
  have hv₁ := (abs_le.mp hv).1
  have hv₂ := (abs_le.mp hv).2
  have hstime : s ∈ Ioc (-(T n)) 0 := ⟨by linarith, (hsup.trans hu).le⟩
  have hvtime : v ∈ Ioc (-(T n)) 0 := by
    change -η ≤ v-s at hv₁
    change v-s ≤ η at hv₂
    have he₁ : η ≤ 1/2 := (min_le_left ..).trans hδ₁
    have he₂ : η ≤ -u/4 := min_le_right ..
    exact ⟨by linarith, by linarith⟩
  have hrad : IsCurvatureRadius flow z s a :=
    ⟨ha, fun w _ hw y hy => hn z hz w hw y hy⟩
  exact H (-(T n)) 0 (by linarith) flow hf ⟨s,hstime⟩ hslow ⟨v,hvtime⟩
    (hv.trans (min_le_left ..)) z
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos ha).le).mpr (half_lt_self ha)).trans_le
      hrad.le_radius) j

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
