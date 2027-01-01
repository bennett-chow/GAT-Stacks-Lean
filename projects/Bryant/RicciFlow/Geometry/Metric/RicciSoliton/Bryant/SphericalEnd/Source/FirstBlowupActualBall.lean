/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupBallRadius

/-! # Uniform metric approximation and curvature radius on the actual steady atlas -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric
open Metric DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

include H hB he in
/-- Every point of the actual first-limit interior time slice lifts to one member
of the native original smooth-convergence atlas, with its actual time coordinate. -/
theorem firstBlowup_slice_chart_cover
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    (s : Ioc a b) (hs₀ : a + 1 < (s : ℝ)) (hs : (s : ℝ) < b) (x : (Q).flow.Slice s) :
    ∃ i, ∃ h : (s : ℝ) ∈ (D.2.2.chart i).lim.times,
      ∃ z, (D.2.2.chart i).lim.slice ⟨s,h⟩ z = x := by
  obtain ⟨_,i,⟨z,r⟩,heq⟩ := H.firstBlowup_mem_chart_of_steady hB hdom e he hb q hW hT D
    ⟨s,x⟩ hs₀ hs
  have ht : (r : ℝ) = s := congrArg (fun w : (Q).flow.SpaceTime => (w.time : ℝ)) heq
  have hs' : (s : ℝ) ∈ (D.2.2.chart i).lim.times := ht ▸ r.2
  exact ⟨i,hs',z,((D.2.2.chart i).lim.eq_slice_of_toSpaceTime_eq (t := ⟨s,hs'⟩) heq).2⟩

include H hB he in
/-- The finite original sequence itself has positive radius on every whole bounded
ball around a converging mark. In the same ambient slice the balls remain
uniformly close to a fixed compact part of the actual steady metric slice. -/
theorem firstBlowup_actual_ball_control
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (s : Ioc a b)
    (hs₀ : a + 1 < (s : ℝ)) (hs : (s : ℝ) < b)
    (htw : MetricFlowPair.ConvergesWithinOnCompacts
      (fun o => B.nativePairs B.rescaled ν D.1 (o.map ns))
      (D.2.2.terminalCorrespondence.reindex (Option.map ns)) ({b} ∪ {(s : ℝ)}))
    (hc : ∀ n, (s : ℝ) ∈ D.2.2.terminalCorrespondence.commonTimes (some (ns n)) none)
    (m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
      (B.measure B.rescaled (D.1 (ns n)))).flow.Slice s) (m₀ : (Q).flow.Slice s)
    (hm : Tendsto (fun n => D.2.2.terminalCorrespondence.embedding (some (ns n))
      ⟨s, (hc n).1⟩ (m n)) atTop
      (𝓝 (D.2.2.terminalCorrespondence.embedding none ⟨s, (hc 0).2⟩ m₀)))
    {R : ℝ} (hR : 0 ≤ R) :
    let C := D.2.2.terminalCorrespondence
    (∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
      ENNReal.ofReal r < curvatureRadius (B.solution (D.1 (ns n))) ξ.val s) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R, ∃ z ∈ closedBall m₀ (R + 2),
      dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ) (C.embedding none ⟨s,(hc 0).2⟩ z) < ε := by
  intro C
  have cover := H.firstBlowup_slice_chart_cover hB hdom e he hb q hW hT D s hs₀ hs
  constructor
  · apply H.firstBlowup_ball_curvatureRadius_lower hB hdom e he hb q hW hT D.2.2.chart
      D.2.2.timewise hns s hs cover D.2.2.radius _ _ htw hc m m₀ hm hR
    · exact fun x => (H.firstBlowup_mem_chart_of_steady hB hdom e he hb q hW hT D ⟨s,x⟩ hs₀ hs).1
    · intro x xs hx
      have hiff := D.2.2.point_iff id
      rw [Option.map_id] at hiff
      exact D.2.2.point_limits ⟨s,x⟩ hs xs ((hiff _ _).mp hx)
  · obtain ⟨T,h⟩ := H.firstBlowup_finite_chart_cover hB hdom e he hb q hW hT
      D.2.2.chart D.2.2.timewise hns s hs cover htw hc m m₀ hm hR
    intro ε hε
    exact (h ε hε).mono fun n hn ξ hξ => (hn ξ hξ).2

end BryantBlueprint.SmoothCylindricalModel
