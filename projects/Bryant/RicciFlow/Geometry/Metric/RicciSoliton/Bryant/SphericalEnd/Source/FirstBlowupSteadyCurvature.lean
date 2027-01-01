/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupTrackedCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupParabolicMarking

/-! # Curvature on original closed stages converges to curvature on physical steady worldlines -/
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
/-- Curvature derivatives of a tracked sequence of closed spatial labels
converge to their actual intrinsic values at the steady physical point. -/
theorem firstBlowup_tendsto_steady_curvature
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {xs : ℕ → S.Space} {rs : ℕ → Ioo a b}
    (v : Ioo a b) (hv : a + 1 < (v : ℝ)) (X : M)
    (h : B.SpatialLabelsConverge (C := D.2.2.terminalCorrespondence) (J := {b}) κ xs rs
      (H.strictPastCanonicalPoint hdom e hb q hW hT v X)) (k : ℕ) :
    letI := H.connected
    Tendsto (fun n => curvDerivNorm k (B.metric (D.1 (κ n)) (rs n)) (xs n)) atTop
      (𝓝 (curvDerivNorm k g (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady v X))) := by
  let := H.connected
  obtain ⟨i, y, c, d, hK, _, hwin, _, hrep⟩ :=
    H.firstBlowup_exists_canonical_chart_window hB hdom e he hb q hW hT D v hv X
  let K := D.2.2.chart i
  let σ : K.lim.times := ⟨v, interior_subset (hK hwin)⟩
  let τ : Iio (0 : ℝ) := ⟨v, P.subset (hW (K.lim.times_subset σ.2))⟩
  let π (w : K.lim.Carrier) := (e τ).symm (K.lim.slice σ w).val
  let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady v
  have hh := hrep ⟨v, hwin⟩
  have heq : π y = Φ X := by
    apply (e τ).injective
    exact ((e τ).apply_symm_apply _).trans
      (congrArg (fun z : (Q).flow.Slice ⟨v, Ioo_subset_Ioc_self v.2⟩ => z.val)
        (eq_of_heq (SpaceTime.mk.inj hh).2))
  obtain ⟨hd, _, hπ, hmetric⟩ := H.limitChart_pullMetric hB hdom e he hb q hW hT K.lim σ v.2.2 y
  have hh' : K.lim.toSpaceTime (y, σ) = H.strictPastCanonicalPoint hdom e hb q hW hT v X := hh
  have hc := B.tendsto_curvature_of_spatialLabelsConverge K hd hκ (hK hwin) (hh'.symm ▸ h) k
  have hm : curvDerivNorm k (K.lim.metric v) y = curvDerivNorm k g (Φ X) :=
    (congrArg (fun m => curvDerivNorm k m y) hmetric.symm).trans
      ((curvDerivNorm_localPullMetric g π hπ k y).trans (congrArg (curvDerivNorm k g) heq))
  exact hm ▸ hc

end BryantBlueprint.SmoothCylindricalModel
