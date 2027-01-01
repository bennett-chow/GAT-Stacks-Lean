/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentFrameConnection

/-! # Local smoothness of the original orthonormal connection coefficients -/

public section
noncomputable section
open Bundle NormedSpace
open scoped Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift.SmoothFrameLiftCover

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The derivative of a local original frame column is a smooth hom-bundle
section on its open domain. No smoothness of the extension outside is used. -/
theorem contMDiffOn_frameColumn_covariant (a : M) (j : Fin 4) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x
        (s.tangentMetricConnection (c.frameColumn a j) x)) (c.cover a) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have h := CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
    (I := I) (M := M) (n := ∞) (m := ∞) (k := ∞)
    (c.cover a).isOpen (by simp) (by simp)
  exact h.contMDiff (by simpa using c.contMDiffOn_frameColumn a j)

/-- The original connection evaluated on another actual local column is smooth
on their shared original open domain. -/
theorem contMDiffOn_frameColumn_covariant_apply (a : M) (k j : Fin 4) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x
        (s.tangentMetricConnection (c.frameColumn a j) x (c.frameColumn a k x)))
      (c.cover a) :=
  (c.contMDiffOn_frameColumn_covariant a j).clm_bundle_apply
    (c.contMDiffOn_frameColumn a k)

/-- Actual coefficients, evaluated on each original frame direction, are smooth
on the same open set. These are the entries of the genuine local connection form. -/
theorem contMDiffOn_frameConnectionMatrix_entry (a : M) (k i j : Fin 4) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => c.frameConnectionMatrix a x (c.frameColumn a k x) i j) (c.cover a) := by
  have h := s.metric.contMDiff.contMDiffOn.clm_bundle_apply₂
    (c.contMDiffOn_frameColumn a i) (c.contMDiffOn_frameColumn_covariant_apply a k j)
  intro x hx
  exact (contMDiffWithinAt_totalSpace.mp (h x hx)).2

end Smoothability.TangentSpinLift.SmoothFrameLiftCover
