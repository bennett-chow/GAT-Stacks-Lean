/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupLimitAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupPhysicalEmbeddings

/-! # Marked spatial approximation with conjugate mass and measured convergence -/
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
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

set_option maxHeartbeats 850000 in
-- The same three nested subsequences index the kernel, tensors, and ambient comparisons.
include H hB he in
/-- The coherent spatial inverse comparisons can be selected on the same sequence
as the recentered measured approximation, with a ball of uniformly bounded first-scale
radius around the marked closed point carrying strictly more than half the terminal row.
Each specified limit ball also gives an explicit physical radius with the same strict mass bound. -/
theorem exists_firstBlowup_anchored_mass_and_approximation
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : P.times) (q : P.flow.Slice b) {a lo hi : ℝ}
    (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) (x₀ : M) :
    ∃ B : FirstBlowupSlab S t p l a b,
      let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (s : Ioc a (b : ℝ)) (hs : (s : ℝ) ∈ Ioo lo hi),
        ∃ (x : ℕ → S.Space) (Φ : ℕ → PartialDiffeomorph I₄ I₄ S.Space M ∞),
          (∀ n, Φ n (x n) = x₀) ∧
          Tendsto (fun n => fDistance (B.pair (κ n))
            (P.closedPointedPast b q hW B.greatest) ∅) atTop (𝓝 0) ∧
          (∀ r > (0 : ℝ), ∀ θ : ℝ≥0∞,
            θ < ((P.closedPointedPast b q hW B.greatest).conjugate.probability s : Measure _)
              (ball (strictPastSliceEquiv hdom e b.2 q hW B.greatest s (hs.2.trans_le hhi) x₀) r) →
            ∀ᶠ n in atTop, θ < ((B.measure B.rescaled (κ n)).probability s).toMeasure
              (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s) (x n) (2 * r + 1))) ∧
          (∀ θ : ℝ≥0∞, θ < 1 → ∃ T > 0, ∀ᶠ n in atTop, θ <
            ((B.measure B.rescaled (κ n)).probability s).toMeasure
              (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s) (x n) T)) ∧
          ∀ c : ℝ, ∀ hc : 0 < c, ∀ R ≥ 0, ∀ order : ℕ, ∀ ε ∈ Ioo (0 : ℝ) 1,
            ∀ᶠ n in atTop,
              let gk := scaleMetric c hc (B.metric (κ n) s)
              let A := riemannianClosedBallOf gk (x n) R
              A ⊆ (Φ n).source ∧ Nonempty (MapMetricApproximationOn A ε order
                (Φ n) gk (scaleMetric c hc g)) := by
  obtain ⟨B,hF,_,y,⟨D⟩⟩ := H.exists_firstBlowup_radius_atlas_with_distances
    hB hdom e he t p l hc b q (show a < (b : ℝ) by linarith)
  refine ⟨B,?_⟩
  intro hW
  obtain ⟨ns,hns,s,hs,ht,hball⟩ :=
    H.exists_retained_firstBlowup_control_and_mass_at_radii hB hdom e he b.2 q hW
      B.greatest D hlo hw hhi
  have hsb : (s : ℝ) < b := hs.2.trans_le hhi
  let E := strictPastSliceEquiv hdom e b.2 q hW B.greatest s hsb
  obtain ⟨m,hm,hfixed,hmass₀,hR⟩ := hball (E x₀)
  let C := D.2.2.terminalCorrespondence
  let ρ := D.1 ∘ ns
  obtain ⟨L⟩ := H.nonempty_markedSpatialLimit_of_ball_control
    hdom e he b.2 q hW B.greatest ρ s hsb x₀
    (C.embedding none ⟨s,(ht 0).2⟩) (C.isometry_embedding _ _)
    (fun n => C.embedding (some (ns n)) ⟨s,(ht n).1⟩) (fun _ => C.isometry_embedding _ _)
    m hm hR
  let κ := ρ ∘ L.limit.subseq
  have hκ : StrictMono κ := (D.2.1.comp hns).comp L.limit.strictMono
  have hclosed (r : ℝ) (hr : 0 ≤ r) (θ : ℝ≥0∞)
      (hh : ∀ᶠ n in atTop, θ < ((ofConjugateHeatFlowSupport
        (B.measure B.rescaled (D.1 (ns n)))).conjugate.probability s).toMeasure (ball (m n) r)) :
      ∀ᶠ n in atTop, θ < ((B.measure B.rescaled (κ n)).probability s).toMeasure
        (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s)
          (m (L.limit.subseq n)).val r) := by
    filter_upwards [L.limit.strictMono.tendsto_atTop.eventually hh] with n hn
    let μ := B.measure B.rescaled (κ n)
    let m' := m (L.limit.subseq n)
    let A := riemannianClosedBallOf (B.metric (κ n) s) m'.val r
    have hA : MeasurableSet A :=
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
        (B.metric (κ n) s) m'.val r).measurableSet
    change θ < (μ.probability s).toMeasure A
    rw [← ofConjugateHeatFlowSupport_map_probability μ s]
    erw [Measure.map_apply measurable_subtype_coe hA]
    apply hn.trans_le
    apply measure_mono
    intro z hz
    apply (B.stageSlicePoint_mem_closedBall hsb m' hr z.val).mp
    have heq : B.stageSlicePoint (κ n) s hsb z.val = z := Subtype.ext rfl
    exact (congrArg (fun y => y ∈ closedBall m' r) heq).mpr (ball_subset_closedBall hz)
  refine ⟨κ,hκ,s,hs,fun n => (m (L.limit.subseq n)).val,L.closedToSteady,
    L.closedToSteady_marked,hF.comp hκ.tendsto_atTop,?_,?_,fun c h R hr p ε hε =>
      L.eventually_scaled_closedBall_inverse_approximation c h R hr p hε.1 hε.2⟩
  · intro r hr θ hθ
    exact hclosed (2*r+1) (by linarith) θ (hfixed r hr θ hθ)
  · intro θ hθ
    obtain ⟨T,hT,hmass⟩ := hmass₀ θ hθ
    exact ⟨T,hT,hclosed T hT.le θ hmass⟩

set_option maxHeartbeats 850000 in
-- The same three nested subsequences index the kernel, tensors, and ambient comparisons.
include H hB he in
/-- The coherent spatial inverse comparisons can be selected on the same sequence
as the recentered measured approximation, with a ball of uniformly bounded first-scale
radius around the marked closed point carrying strictly more than half the terminal row.
The comparison errors can be prescribed after a second metric dilation. -/
theorem exists_firstBlowup_anchored_spatial_approximation
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : P.times) (q : P.flow.Slice b) {a lo hi : ℝ}
    (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) (x₀ : M) :
    ∃ B : FirstBlowupSlab S t p l a b,
      let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ s : Ioc a (b : ℝ), (s : ℝ) ∈ Ioo lo hi ∧
        ∃ (x : ℕ → S.Space) (Φ : ℕ → PartialDiffeomorph I₄ I₄ S.Space M ∞),
          (∀ n, Φ n (x n) = x₀) ∧
          Tendsto (fun n => fDistance (B.pair (κ n))
            (P.closedPointedPast b q hW B.greatest) ∅) atTop (𝓝 0) ∧
          (∀ θ : ℝ≥0∞, θ < 1 → ∃ T > 0, ∀ᶠ n in atTop, θ <
            ((B.measure B.rescaled (κ n)).probability s).toMeasure
              (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s) (x n) T)) ∧
          ∀ c : ℝ, ∀ hc : 0 < c, ∀ R ≥ 0, ∀ order : ℕ, ∀ ε ∈ Ioo (0 : ℝ) 1,
            ∀ᶠ n in atTop,
              let gk := scaleMetric c hc (B.metric (κ n) s)
              let A := riemannianClosedBallOf gk (x n) R
              A ⊆ (Φ n).source ∧ Nonempty (MapMetricApproximationOn A ε order
                (Φ n) gk (scaleMetric c hc g)) := by
  obtain ⟨B,h⟩ := H.exists_firstBlowup_anchored_mass_and_approximation hB hdom e he t p l hc
    b q hlo hw hhi x₀
  obtain ⟨κ,hκ,s,hs,x,Φ,hx,hF,_,hmass,hΦ⟩ := h
  exact ⟨B,κ,hκ,s,hs,x,Φ,hx,hF,hmass,hΦ⟩

end BryantBlueprint.SmoothCylindricalModel
