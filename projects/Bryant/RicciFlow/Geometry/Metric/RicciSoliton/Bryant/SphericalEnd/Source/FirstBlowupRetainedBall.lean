/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupActualBall
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RetainedMarkedBallLower

/-! # Retained spatial sequences on an arbitrary prescribed negative time window -/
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
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- The marked point of a chart admits a sequence at the same retained time,
converging in precisely the ambient slice used by the correspondence. -/
theorem ConvergenceChart.exists_realizing_marks_of_timewise (K : ConvergenceChart P C J)
    (hK : TimewiseTendsto K) {ns : ℕ → ℕ} (hns : StrictMono ns) (s : K.lim.times)
    (htw : MetricFlowPair.ConvergesWithinOnCompacts (fun o => P (o.map ns))
      (C.reindex (Option.map ns)) (J ∪ {(s : ℝ)}))
    (hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none)
    (hbefore : ∀ b, IsGreatest (I none) b → (s : ℝ) < b) (y : K.lim.Carrier) :
    ∃ m : ∀ n, (P (some (ns n))).flow.Slice ⟨s,C.subset_domain _ (hc n).1⟩,
      Tendsto (fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩ (m n)) atTop
        (𝓝 (C.embedding none ⟨s,(hc 0).2⟩ (K.lim.slice s y))) := by
  classical
  let m (n : ℕ) : (P (some (ns n))).flow.Slice ⟨s,C.subset_domain _ (hc n).1⟩ :=
    if ht : (s : ℝ) ∈ (K.chart (ns n)).times then
      (K.chart (ns n)).slice ⟨s,ht⟩ (K.toCarrier (ns n) y)
    else Classical.choice ((P (some (ns n))).nonempty_slice _)
  refine ⟨m,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hK ns hns s s.2 htw hbefore {y} isCompact_singleton ε hε] with n hn
  obtain ⟨ht,_,h⟩ := hn y (mem_singleton _)
  rw [show m n = (K.chart (ns n)).slice ⟨s,ht⟩ (K.toCarrier (ns n) y) by
    simp only [m,dite_eq_left ht]]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp (by
    simpa only [← edist_dist] using h)

end Bamler.MetricFlow.SmoothConvergence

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

set_option maxHeartbeats 550000 in
-- The retained subsequence changes all slice, support, and correspondence indices simultaneously.
include H hB he in
/-- Inside any buffered negative time interval there is a retained physical slice
and a common subsequence on which all bounded balls about any prescribed limit mark
satisfy the curvature-radius lower bound and compact metric capture. The mass bound on each
specified limit ball survives on the doubled original ball with an additive unit buffer. -/
theorem exists_retained_firstBlowup_setting_control_and_mass
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {lo hi : ℝ} (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) :
    let C := D.2.2.terminalCorrespondence
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ s : Ioc a b, (s : ℝ) ∈ Ioo lo hi ∧
      ∃ hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none,
        MetricFlowPair.ConvergesWithinOnCompacts
          (fun o => B.nativePairs B.rescaled ν D.1 (o.map ns)) (C.reindex (Option.map ns))
          ({b} ∪ {(s : ℝ)}) ∧
        ∀ m₀ : (Q).flow.Slice s, ∃ m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
          (B.measure B.rescaled (D.1 (ns n)))).flow.Slice s,
          Tendsto (fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩ (m n)) atTop
            (𝓝 (C.embedding none ⟨s,(hc 0).2⟩ m₀)) ∧
          (∀ r > (0 : ℝ), ∀ θ : ℝ≥0∞,
            θ < ((Q).conjugate.probability s : Measure _) (ball m₀ r) →
            ∀ᶠ n in atTop, θ < ((MetricFlowPair.ofConjugateHeatFlowSupport
              (B.measure B.rescaled (D.1 (ns n)))).conjugate.probability s : Measure _)
                (ball (m n) (2 * r + 1))) ∧
          (∀ θ : ℝ≥0∞, θ < 1 → ∃ T > 0, ∀ᶠ n in atTop, θ <
            ((MetricFlowPair.ofConjugateHeatFlowSupport
              (B.measure B.rescaled (D.1 (ns n)))).conjugate.probability s : Measure _)
                (ball (m n) T)) ∧ ∀ R : ℝ, 0 ≤ R →
          (∃ r > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
            ENNReal.ofReal r < curvatureRadius (B.solution (D.1 (ns n))) ξ.val s) ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R, ∃ z ∈ closedBall m₀ (R + 2),
            dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ)
              (C.embedding none ⟨s,(hc 0).2⟩ z) < ε := by
  intro C
  have hsdom : Ioo lo hi ⊆ Ioc a b := fun s h =>
    ⟨(lt_add_one a).trans (hlo.trans_lt h.1),h.2.le.trans hhi⟩
  obtain ⟨ns,hns,s,hs,_,hw',hall,_⟩ := exists_retained_subsequence_in_past_window D.2.2.setting
    (t := fun _ => b) tendsto_const_nhds hw (d := 0) (by simpa only [add_zero] using hhi)
    hsdom (Good := fun _ => True) (Eventually.of_forall (fun _ => True.intro)) id strictMono_id
  have hc (n : ℕ) : s ∈ C.commonTimes (some (ns n)) none := ⟨hall (some n),hall none⟩
  let s₀ : Ioc a b := ⟨s,hsdom hs⟩
  have hs₀ : a + 1 < s := hlo.trans_lt hs.1
  have hsb : s < b := hs.2.trans_le hhi
  refine ⟨ns,hns,s₀,hs,hc,hw'.converges,?_⟩
  intro m₀
  obtain ⟨i,ht,y,hy⟩ := H.firstBlowup_slice_chart_cover hB hdom e he hb q hW hT D s₀ hs₀ hsb m₀
  obtain ⟨m,hm⟩ := (D.2.2.chart i).exists_realizing_marks_of_timewise (D.2.2.timewise i)
    hns ⟨s,ht⟩ hw'.converges hc (fun d hd => (hd.unique B.greatest).symm ▸ hsb) y
  rw [hy] at hm
  let z (o : Option ℕ) : ((B.nativePairs B.rescaled ν D.1) (o.map ns)).flow.Slice
      ⟨s,(C.reindex (Option.map ns)).subset_domain o (hall o)⟩ :=
    match o with
    | none => m₀
    | some n => m n
  have hmass (θ : ℝ≥0∞) (hθ : θ < 1) :=
    hw'.converges.exists_eventually_large_marked_ball s₀ (hsdom hs)
      (mem_union_right _ rfl) hall z hm hθ
  have hspecified (r : ℝ) (hr : 0 < r) (θ : ℝ≥0∞)
      (hlim : θ < ((Q).conjugate.probability s₀ : Measure _) (ball m₀ r)) :=
    hw'.converges.eventually_large_marked_ball_of_limit s₀ (hsdom hs)
      (mem_union_right _ rfl) hall z hm hr hlim
  exact ⟨m,hm,hspecified,hmass,fun R hR => H.firstBlowup_actual_ball_control
    hB hdom e he hb q hW hT D hns s₀ hs₀ hsb hw'.converges hc m m₀ hm hR⟩

set_option maxHeartbeats 550000 in
-- The retained subsequence changes all slice, support, and correspondence indices simultaneously.
include H hB he in
/-- Inside any buffered negative time interval there is a retained physical slice
and a common subsequence on which all bounded balls about any prescribed limit mark
satisfy the curvature-radius lower bound and compact metric capture. The mass bound on each
specified limit ball survives on the doubled original ball with an additive unit buffer. -/
theorem exists_retained_firstBlowup_control_and_mass_at_radii
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {lo hi : ℝ} (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) :
    let C := D.2.2.terminalCorrespondence
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ s : Ioc a b, (s : ℝ) ∈ Ioo lo hi ∧
      ∃ hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none,
        ∀ m₀ : (Q).flow.Slice s, ∃ m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
          (B.measure B.rescaled (D.1 (ns n)))).flow.Slice s,
          Tendsto (fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩ (m n)) atTop
            (𝓝 (C.embedding none ⟨s,(hc 0).2⟩ m₀)) ∧
          (∀ r > (0 : ℝ), ∀ θ : ℝ≥0∞,
            θ < ((Q).conjugate.probability s : Measure _) (ball m₀ r) →
            ∀ᶠ n in atTop, θ < ((MetricFlowPair.ofConjugateHeatFlowSupport
              (B.measure B.rescaled (D.1 (ns n)))).conjugate.probability s : Measure _)
                (ball (m n) (2 * r + 1))) ∧
          (∀ θ : ℝ≥0∞, θ < 1 → ∃ T > 0, ∀ᶠ n in atTop, θ <
            ((MetricFlowPair.ofConjugateHeatFlowSupport
              (B.measure B.rescaled (D.1 (ns n)))).conjugate.probability s : Measure _)
                (ball (m n) T)) ∧ ∀ R : ℝ, 0 ≤ R →
          (∃ r > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
            ENNReal.ofReal r < curvatureRadius (B.solution (D.1 (ns n))) ξ.val s) ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R, ∃ z ∈ closedBall m₀ (R + 2),
            dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ)
              (C.embedding none ⟨s,(hc 0).2⟩ z) < ε := by
  obtain ⟨ns, hns, s, hs, hc, _, hm⟩ := H.exists_retained_firstBlowup_setting_control_and_mass
    hB hdom e he hb q hW hT D hlo hw hhi
  exact ⟨ns, hns, s, hs, hc, hm⟩

set_option maxHeartbeats 550000 in
-- The retained subsequence changes all slice, support, and correspondence indices simultaneously.
include H hB he in
/-- Inside any buffered negative time interval there is a retained physical slice
and a common subsequence on which all bounded balls about any prescribed limit mark
satisfy the curvature-radius lower bound and compact metric capture. One such
ball also contains a strict majority of the actual distinguished probability. -/
theorem exists_retained_firstBlowup_ball_control_and_mass
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {lo hi : ℝ} (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) :
    let C := D.2.2.terminalCorrespondence
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ s : Ioc a b, (s : ℝ) ∈ Ioo lo hi ∧
      ∃ hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none,
        ∀ m₀ : (Q).flow.Slice s, ∃ m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
          (B.measure B.rescaled (D.1 (ns n)))).flow.Slice s,
          Tendsto (fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩ (m n)) atTop
            (𝓝 (C.embedding none ⟨s,(hc 0).2⟩ m₀)) ∧
          (∀ θ : ℝ≥0∞, θ < 1 → ∃ T > 0, ∀ᶠ n in atTop, θ <
            ((MetricFlowPair.ofConjugateHeatFlowSupport
              (B.measure B.rescaled (D.1 (ns n)))).conjugate.probability s : Measure _)
                (ball (m n) T)) ∧ ∀ R : ℝ, 0 ≤ R →
          (∃ r > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
            ENNReal.ofReal r < curvatureRadius (B.solution (D.1 (ns n))) ξ.val s) ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R, ∃ z ∈ closedBall m₀ (R + 2),
            dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ)
              (C.embedding none ⟨s,(hc 0).2⟩ z) < ε := by
  obtain ⟨ns,hns,s,hs,hc,hm⟩ := H.exists_retained_firstBlowup_control_and_mass_at_radii
    hB hdom e he hb q hW hT D hlo hw hhi
  refine ⟨ns,hns,s,hs,hc,fun y => ?_⟩
  obtain ⟨m,hm',_,hmass,hcontrol⟩ := hm y
  exact ⟨m,hm',hmass,hcontrol⟩

set_option maxHeartbeats 550000 in
-- The retained subsequence changes all slice, support, and correspondence indices simultaneously.
include H hB he in
/-- Inside any buffered negative time interval there is a retained physical slice
and a common subsequence on which all bounded balls about any prescribed limit mark
satisfy both the curvature-radius lower bound and compact metric capture. -/
theorem exists_retained_firstBlowup_ball_control
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {lo hi : ℝ} (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) :
    let C := D.2.2.terminalCorrespondence
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ s : Ioc a b, (s : ℝ) ∈ Ioo lo hi ∧
      ∃ hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none,
        ∀ m₀ : (Q).flow.Slice s, ∃ m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
          (B.measure B.rescaled (D.1 (ns n)))).flow.Slice s,
          Tendsto (fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩ (m n)) atTop
            (𝓝 (C.embedding none ⟨s,(hc 0).2⟩ m₀)) ∧ ∀ R : ℝ, 0 ≤ R →
          (∃ r > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
            ENNReal.ofReal r < curvatureRadius (B.solution (D.1 (ns n))) ξ.val s) ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R, ∃ z ∈ closedBall m₀ (R + 2),
            dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ)
              (C.embedding none ⟨s,(hc 0).2⟩ z) < ε := by
  obtain ⟨ns,hns,s,hs,hc,hm⟩ :=
    H.exists_retained_firstBlowup_ball_control_and_mass hB hdom e he hb q hW hT D hlo hw hhi
  refine ⟨ns,hns,s,hs,hc,fun x => ?_⟩
  obtain ⟨m,hmark,_,hball⟩ := hm x
  exact ⟨m,hmark,hball⟩

end BryantBlueprint.SmoothCylindricalModel
