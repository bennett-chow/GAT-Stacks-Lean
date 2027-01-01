/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSymbolAlgebra
public import Smoothability.Topology.SmoothIntrinsicFrameCoordinates

/-! # Metric-frame independence of the original Clifford contraction -/

public section
noncomputable section
open Bundle TauCeti
open scoped Bundle Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance contractionRealModule (s : TangentSpinLift I M) (x : M) :
    Module ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (Module ℝ (Fin 4 → ℂ))

local instance contractionScalarTower (s : TangentSpinLift I M) (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (Fin 4 → ℂ))

/-- Contracting the original Clifford action with an original tangent-to-spinor
map is independent of the actual orthonormal metric frame. -/
theorem tangentClifford_contraction_frame_independent (s : TangentSpinLift I M) (x : M)
    (e f : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap))
    (L : TangentSpace I x →L[ℝ] s.spinorCore.Fiber x) :
    (∑ i : Fin 4, s.tangentCliffordFiber x (e (Pi.single i 1)) (L (e (Pi.single i 1)))) =
      ∑ i : Fin 4, s.tangentCliffordFiber x (f (Pi.single i 1)) (L (f (Pi.single i 1))) := by
  let δ : Fin 4 → (Fin 4 → ℝ) := fun i => Pi.single i 1
  let C : TangentSpace I x →ₗ[ℝ] (s.spinorCore.Fiber x →ₗ[ℝ] s.spinorCore.Fiber x) :=
    (LinearMap.restrictScalarsₗ ℝ ℂ (s.spinorCore.Fiber x) (s.spinorCore.Fiber x) ℝ).comp
      (s.tangentCliffordFiber x)
  have hexpand (q : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) (w : TangentSpace I x) :
      w = ∑ i : Fin 4, q.symm w i • q (δ i) := by
    have h := congrArg q.toLinearEquiv (pi_eq_sum_univ' (q.symm w))
    simp only [map_sum, map_smul] at h
    change q (q.symm w) = ∑ i : Fin 4, q.symm w i • q (δ i) at h
    simpa only [q.apply_symm_apply] using h
  have hcross (i j : Fin 4) : f.symm (e (δ i)) j = e.symm (f (δ j)) i := by
    calc
      f.symm (e (δ i)) j = s.metric.inner x (f (δ j)) (e (δ i)) :=
        bilin_positiveCliffordFrame_inverse_coordinate
          (s.metric.inner x).toBilinForm (s.metric.symm x) f (e (δ i)) j
      _ = s.metric.inner x (e (δ i)) (f (δ j)) := s.metric.symm x _ _
      _ = e.symm (f (δ j)) i :=
        (bilin_positiveCliffordFrame_inverse_coordinate
          (s.metric.inner x).toBilinForm (s.metric.symm x) e (f (δ j)) i).symm
  have hfirst (i : Fin 4) :
      C (e (δ i)) (L (e (δ i))) =
        ∑ j : Fin 4, f.symm (e (δ i)) j • C (f (δ j)) (L (e (δ i))) := by
    have h := congrArg (C.flip (L (e (δ i)))) (hexpand f (e (δ i)))
    simpa only [map_sum, map_smul, LinearMap.flip_apply] using h
  have hsecond (j : Fin 4) :
      (∑ i : Fin 4, f.symm (e (δ i)) j • C (f (δ j)) (L (e (δ i)))) =
        C (f (δ j)) (L (f (δ j))) := by
    calc
      (∑ i : Fin 4, f.symm (e (δ i)) j • C (f (δ j)) (L (e (δ i)))) =
          ∑ i : Fin 4, e.symm (f (δ j)) i • C (f (δ j)) (L (e (δ i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcross i j]
      _ = C (f (δ j)) (L (f (δ j))) := by
        have h := congrArg ((C (f (δ j))).comp L.toLinearMap) (hexpand e (f (δ j)))
        simpa only [map_sum, map_smul, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe] using h.symm
  change (∑ i : Fin 4, C (e (δ i)) (L (e (δ i)))) =
    ∑ i : Fin 4, C (f (δ i)) (L (f (δ i)))
  calc
    (∑ i : Fin 4, C (e (δ i)) (L (e (δ i)))) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          f.symm (e (δ i)) j • C (f (δ j)) (L (e (δ i))) :=
      Finset.sum_congr rfl fun i _ => hfirst i
    _ = ∑ j : Fin 4, ∑ i : Fin 4,
        f.symm (e (δ i)) j • C (f (δ j)) (L (e (δ i))) := Finset.sum_comm
    _ = ∑ j : Fin 4, C (f (δ j)) (L (f (δ j))) :=
      Finset.sum_congr rfl fun j _ => hsecond j

end Smoothability.TangentSpinLift
