/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCorrespondence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCanonicalRegularChart
import RicciFlow.Bamler.MetricFlow.ClosedPointedPastKernel

/-! # Physical spatial embeddings of the first-blowup charts -/
noncomputable section
open Set Filter Topology Bamler Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- Distance identification in a nonempty four-dimensional chart determines the
physical smooth open embedding and its complete pullback metric. -/
theorem chart_pullMetric {W : Set ℝ} {F : MetricFlow.{u} W} (φ : F.RegularChart)
    {M : Type v} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I₄ M) (t : φ.times)
    (π : φ.Carrier → M) (hd : φ.dim = 4) (hinj : Function.Injective π)
    (he : ∀ x y, riemannianEDistOf g (π x) (π y) = edist (φ.slice t x) (φ.slice t y)) :
    Function.Injective π ∧ ∃ h : IsLocalDiffeomorph (𝓡 φ.dim) I₄ ∞ π,
      localPullMetric g π h = φ.metric t := by
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by simp [hd, Euc]⟩
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  have hloc : ∀ x ∈ (univ : Set φ.Carrier), ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf g (π a) (π b) = riemannianEDistOf (φ.metric t) a b := by
    intro x _
    obtain ⟨V,hV,hl⟩ := φ.localIsometry t x
    exact ⟨V,hV,fun a ha b hb => (he a b).trans (hl a ha b hb)⟩
  have hrank : Module.finrank ℝ (Euc φ.dim) = Module.finrank ℝ (Euc 4) := by rw [hd]
  have hD := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
    (isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq (φ.metric t) g hrank isOpen_univ hloc)
  refine ⟨hinj,hD,?_⟩
  ext x v w
  exact (localPullMetric_inner g π hD x v w).trans
    ((contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq (φ.metric t) g
      hloc).2 x (mem_univ _) v w)

namespace FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
  {K : ℕ → KernelFunction S.Space}
  (hKr : ∀ n, IsEvolvingHeatKernelOn (B.metric n) (Ioc a b) (B.normalizedKernel n (K n)))

/-- The stage projection is a physical injective local diffeomorphism, and its
pullback of the original rescaled metric is the stage metric at that very time. -/
theorem stageChart_pullMetric (i : ℕ)
    (φ : (ofConjugateHeatFlowSupport (B.measure hKr i)).flow.RegularChart)
    (s : φ.times) (hs : (s : ℝ) < b) (y : φ.Carrier) :
    let π : φ.Carrier → S.Space := fun x => (φ.slice s x).val
    φ.dim = 4 ∧ Function.Injective π ∧ ∃ h : IsLocalDiffeomorph (𝓡 φ.dim) I₄ ∞ π,
      localPullMetric (B.metric i s) π h = φ.metric s := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  let π : φ.Carrier → S.Space := fun x => (φ.slice s x).val
  have hleft (r : ℝ) (hr : r ∈ Ioc a b) : ∃ v ∈ Ioc a b, v < r := by
    obtain ⟨v,hv,hvr⟩ := exists_between hr.1
    exact ⟨v,⟨hv,hvr.le.trans hr.2⟩,hvr⟩
  let ψ := ricciFlowHeatKernelSupportRegularChart ordConnected_Ioc hleft
    (B.ricci i) (hKr i) B.greatest (B.physicalPole i)
  have hd : φ.dim = 4 := φ.dim_eq_of_toSpaceTime_eq ψ s.2
    (show (s : ℝ) ∈ ψ.times from ⟨φ.times_subset s.2,hs⟩) (y := y) (z := π y) rfl
  exact ⟨hd,chart_pullMetric φ _ s π hd ((Subtype.val_injective).comp (φ.injective_slice s))
    (fun _ _ => rfl)⟩
end FirstBlowupSlab

namespace SmoothCylindricalModel
open SphericalEnd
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

include H hB he in
/-- Projection in the original stationary presentation recovers the actual metric
of the smooth steady source throughout an arbitrary strict-past chart slice. -/
theorem limitChart_pullMetric (φ : (Q).flow.RegularChart) (s : φ.times)
    (hs : (s : ℝ) < b) (y : φ.Carrier) :
    let t : Iio (0 : ℝ) := ⟨s,P.subset (hW (φ.times_subset s.2))⟩
    let π : φ.Carrier → M := fun x => (e t).symm (φ.slice s x).val
    φ.dim = 4 ∧ Function.Injective π ∧ ∃ h : IsLocalDiffeomorph (𝓡 φ.dim) I₄ ∞ π,
      localPullMetric g π h = φ.metric s := by
  intro t π
  let := H.connected
  let ψ := P.closedPointedPastRegularChart hb q hW hT (H.physicalCanonicalRegularChart hB hdom e he)
  have hψ : (s : ℝ) ∈ ψ.times := ⟨t.2, (φ.times_subset s.2).1, hs⟩
  let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady s
  have hd : φ.dim = 4 := by
    apply φ.dim_eq_of_toSpaceTime_eq ψ s.2 hψ (y := y) (z := Φ.symm (π y))
    apply congrArg (fun z : (Q).flow.Slice ⟨s,φ.times_subset s.2⟩ =>
      (⟨⟨s,φ.times_subset s.2⟩,z⟩ : (Q).flow.SpaceTime))
    apply Subtype.ext
    change (φ.slice s y).val = e t (Φ (Φ.symm ((e t).symm (φ.slice s y).val)))
    exact ((congrArg (e t) (Φ.apply_symm_apply _)).trans ((e t).apply_symm_apply _)).symm
  refine ⟨hd,chart_pullMetric φ g s π hd
    ((e t).symm.injective.comp (Subtype.val_injective.comp (φ.injective_slice s))) ?_⟩
  intro x y
  have hm := he.distance t (π x) (π y)
  exact hm.symm.trans (congrArg₂ (fun (v w : (P.flow.restrict hdom).Slice t) => edist v w)
    ((e t).apply_symm_apply _) ((e t).apply_symm_apply _))

end SmoothCylindricalModel
end BryantBlueprint
