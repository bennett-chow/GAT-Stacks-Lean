/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupLimitAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupMarkedLimit

/-! # Pointed spatial approximation of the actual steady metric by original closed metrics -/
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

set_option maxHeartbeats 750000 in
-- The chosen atlas and retained time reindex the measured slices before compactness.
include H hB he in
/-- Every prescribed buffered negative-time window admits a retained spatial slice
on which the actual closed rescalings have the marked smooth steady manifold as a
pointed smooth limit at every prescribed physical basepoint. -/
theorem exists_firstBlowup_physical_spatial_limit
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : P.times) (q : P.flow.Slice b) {a lo hi : ℝ}
    (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) :
    ∃ B : FirstBlowupSlab S t p l a b,
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ s : Ioc a (b : ℝ), (s : ℝ) ∈ Ioo lo hi ∧
        ∀ x₀ : M, ∃ m : ℕ → S.Space, Nonempty (B.MarkedSpatialLimit ρ s m g x₀) := by
  obtain ⟨B,y,D,_⟩ := H.exists_firstBlowup_smooth_atlas_on_band hB hdom e he t p l hc b q
    (show a < (b : ℝ) by linarith)
  let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
  obtain ⟨ns,hns,s,hs,ht,hball⟩ :=
    H.exists_retained_firstBlowup_ball_control hB hdom e he b.2 q hW B.greatest D hlo hw hhi
  refine ⟨B,D.1 ∘ ns,D.2.1.comp hns,s,hs,?_⟩
  intro x₀
  have hsb : (s : ℝ) < b := hs.2.trans_le hhi
  let E := strictPastSliceEquiv hdom e b.2 q hW B.greatest s hsb
  obtain ⟨m,hm,hR⟩ := hball (E x₀)
  let C := D.2.2.terminalCorrespondence
  exact ⟨fun n => (m n).val, H.nonempty_markedSpatialLimit_of_ball_control
    hdom e he b.2 q hW B.greatest (D.1 ∘ ns) s hsb x₀
    (C.embedding none ⟨s,(ht 0).2⟩) (C.isometry_embedding _ _)
    (fun n => C.embedding (some (ns n)) ⟨s,(ht n).1⟩) (fun _ => C.isometry_embedding _ _)
    m hm hR⟩

end BryantBlueprint.SmoothCylindricalModel
