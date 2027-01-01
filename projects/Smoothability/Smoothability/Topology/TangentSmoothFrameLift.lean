/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ActualTangentSpinLift
public import Smoothability.Topology.CoveringLocalSections
public import Smoothability.Topology.SmoothMetricFrameExistence

/-! # Smooth frame lifts in the original tangent Spin cover

The total space, metric and orientation remain those of the given Spin structure.
The local sections are continuous; their projected tangent frame columns are smooth
in the original tangent total space. No smooth principal atlas is assumed here.
-/

public section
noncomputable section
open Bundle TopologicalSpace TauCeti
open scoped Bundle Manifold ContDiff

namespace Smoothability

namespace TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A continuous frame family over an open subset lifts locally to the same original Spin
cover. Both its exact frame projection and its original base point are retained. -/
theorem exists_local_frameLift_on_open (s : TangentSpinLift I M)
    (U : Opens M) (f : C(U, s.FrameSpace)) (hf : ∀ y : U, (f y).proj = y.val)
    (x : M) (hx : x ∈ U) :
    ∃ W : Opens M, x ∈ W ∧ ∃ hWU : W ≤ U, ∃ σ : C(W, s.TotalSpace),
      (∀ y : W, s.frameProjection (σ y) = f ⟨y.val, hWU y.property⟩) ∧
      ∀ y : W, (σ y).proj = y.val := by
  obtain ⟨W, hxW, hWU, σ, hσ⟩ := exists_covering_local_lift_on_open
    s.frameProjection s.frameProjection_isCoveringMap s.frameProjection_surjective U f x hx
  refine ⟨W, hxW, hWU, σ, hσ, fun y => ?_⟩
  exact (s.frameProjection_proj (σ y)).symm.trans
    ((congrArg OrientedMetricFrame.proj (hσ y)).trans (hf _))

/-- Every point has a local section of the original Spin cover whose actual projected
oriented orthonormal tangent frame has smooth columns. The metric and orientation are
those of the original Spin structure, with no extra frame or lift hypothesis. -/
theorem exists_local_smooth_frameLift (s : TangentSpinLift I M) (x : M) :
    ∃ U : Opens M, x ∈ U ∧ ∃ σ : C(U, s.TotalSpace),
      (∀ y : U, (σ y).proj = y.val) ∧
      ∀ i : Fin 4, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y : U =>
        (s.frameProjection (σ y)).evaluation.2 (Pi.single i 1)) := by
  obtain ⟨U, hx, f, hf, hfs⟩ := exists_local_smooth_metric_frame
    (IB := I) s.modelRank s.metric s.orientation x
  obtain ⟨W, hxW, hWU, σ, hσ, hbase⟩ :=
    s.exists_local_frameLift_on_open U f hf x hx
  refine ⟨W, hxW, σ, hbase, fun i => ?_⟩
  apply ((hfs i).comp (contMDiff_inclusion (I := I) hWU)).congr
  intro y
  exact congrArg (fun f : s.FrameSpace => f.evaluation.2 (Pi.single i 1)) (hσ y)

/-- The same original Spin cover has an open covering by sections with smooth projected
frame columns. The cover and the actual sections are constructed from the Spin structure. -/
theorem exists_smooth_frameLift_cover (s : TangentSpinLift I M) :
    ∃ U : M → Opens M, (∀ x, x ∈ U x) ∧
      ∃ σ : ∀ x, C(U x, s.TotalSpace),
        (∀ x (y : U x), (σ x y).proj = y.val) ∧
        ∀ x (i : Fin 4), ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y : U x =>
          (s.frameProjection (σ x y)).evaluation.2 (Pi.single i 1)) := by
  choose U hU σ hσ hs using s.exists_local_smooth_frameLift
  exact ⟨U, hU, σ, hσ, hs⟩

end TangentSpinLift
end Smoothability
