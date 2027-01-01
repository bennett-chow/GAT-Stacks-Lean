/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupWorldlineTracking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupTrackedLabels
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCanonicalWorldline
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSliceCoordinates

/-! # A genuine first-convergence chart around a moving canonical-worldline time -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness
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
/-- A single member of the genuine first atlas represents the specified
canonical steady worldline on a two-sided time neighborhood of each instant. -/
theorem firstBlowup_exists_canonical_chart_window
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    (s : Ioo a b) (hs : a + 1 < (s : ℝ)) (x : M) :
    ∃ (i : D.2.2.chartIndex) (y : (D.2.2.chart i).lim.Carrier) (c d : ℝ)
      (hK : Icc c d ⊆ interior (D.2.2.chart i).lim.times) (hd : d < b),
      (s : ℝ) ∈ Icc c d ∧ Icc c d ∈ 𝓝 (s : ℝ) ∧
        ∀ v : Icc c d, (D.2.2.chart i).lim.toSpaceTime (y, ⟨v, interior_subset (hK v.2)⟩) =
          H.strictPastCanonicalPoint hdom e hb q hW hT
            ⟨v, ((D.2.2.chart i).lim.times_subset (interior_subset (hK v.2))).1,
              v.2.2.trans_lt hd⟩ x := by
  let z := H.strictPastCanonicalPoint hdom e hb q hW hT s x
  obtain ⟨_, i, ⟨⟨y, τ⟩, hy⟩⟩ := H.firstBlowup_mem_chart_of_steady hB hdom e he hb q hW hT D z
    hs s.2.2
  let K := D.2.2.chart i
  have ht : (τ : ℝ) = (s : ℝ) := congrArg (fun z : (Q).flow.SpaceTime => (z.time : ℝ)) hy
  have hi : (s : ℝ) ∈ interior K.lim.times :=
    ht ▸ K.mem_interior_times D.2.2.setting y τ.2 B.greatest.1 (ht ▸ s.2.2)
  obtain ⟨c, d, hwin, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((isOpen_interior.inter isOpen_Iio).mem_nhds (x := (s : ℝ)) ⟨hi, s.2.2⟩)
  have hK : Icc c d ⊆ interior K.lim.times := hsub.trans inter_subset_left
  have hd : d < b := (hsub ⟨hwin.1.trans hwin.2, le_rfl⟩).2
  have hτ : τ = ⟨s, interior_subset (hK hwin)⟩ := Subtype.ext ht
  refine ⟨i, y, c, d, hK, hd, hwin, hn, fun v => ?_⟩
  exact H.eq_strictPastCanonicalPoint_on_chart hB hdom e he hb q hW hT K.lim hK hd y ⟨s, hwin⟩ v
    (hτ ▸ hy)

include H hB he in
/-- The propagation of original physical labels holds at moving evaluation
times. The labels are stationary in the original source coordinates and the
comparison point follows the original steady soliton's canonical action. -/
theorem firstBlowup_tracks_at_moving_times
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {c d : ℝ} (hc : a + 1 < c) (hd : d < b)
    (x : M) (xs : ℕ → S.Space) (r s : Icc c d) {ss : ℕ → Ioo a b}
    (hs : Tendsto (fun n => (ss n : ℝ)) atTop (𝓝 (s : ℝ))) :
    let v (w : Icc c d) : Ioo a b :=
      ⟨w, (lt_add_one a).trans (hc.trans_le w.2.1), w.2.2.trans_lt hd⟩
    let z (w : Icc c d) := H.strictPastCanonicalPoint hdom e hb q hW hT (v w) x
    B.SpatialLabelsConverge (C := D.2.2.terminalCorrespondence) (J := {b}) κ xs
      (fun _ => v r) (z r) →
    B.SpatialLabelsConverge (C := D.2.2.terminalCorrespondence) (J := {b}) κ xs ss (z s) := by
  intro v z hstart
  have h := (H.firstBlowup_tracks_canonical_worldline hB hdom e he hb q hW hT D hκ hc hd x xs
    r s).mp hstart
  obtain ⟨i, y, a', b', hK, hb', hsw, hnh, hrep⟩ :=
    H.firstBlowup_exists_canonical_chart_window hB hdom e he hb q hW hT D (v s)
      (hc.trans_le s.2.1) x
  let w : Icc a' b' := ⟨s, hsw⟩
  have heq : (D.2.2.chart i).lim.toSpaceTime (y, ⟨w, interior_subset (hK w.2)⟩) = z s := hrep w
  rw [← heq]
  apply B.spatialLabelsConverge_on_chart (D.2.2.chart i) hκ hK hb' y (r := w) (s := w)
      (rs := fun _ => v s) (Eventually.of_forall fun _ => hsw) (hs.eventually hnh) hs
  exact heq.symm ▸ h

end BryantBlueprint.SmoothCylindricalModel
