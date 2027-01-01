/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHermitian
public import Smoothability.Topology.TangentCliffordContraction

/-! # Frame independence of the original Hermitian derivative pairing -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance gradientRealModule (x : M) : Module ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (Module ℝ S)
local instance gradientScalarTower (x : M) : IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ S)

/-- The full complex derivative pairing is independent of the actual quadratic
orthonormal frame; neither the tangent norm nor the spinor norm is changed. -/
theorem spinorGradientHermitian_frame_independent (x : M)
    (e f : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap))
    (L K : TangentSpace I x →L[ℝ] s.spinorCore.Fiber x) :
    (∑ i : Fin 4, s.spinorHermitianFiber x (L (e (Pi.single i 1))) (K (e (Pi.single i 1)))) =
      ∑ i : Fin 4, s.spinorHermitianFiber x (L (f (Pi.single i 1))) (K (f (Pi.single i 1))) := by
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
    { toFun := fun v => ((s.spinorHermitianFiber x (L v)).restrictScalars ℝ).comp K.toLinearMap
      map_add' := by
        intro v w
        ext z
        change s.spinorHermitianFiber x (L (v + w)) (K z) =
          s.spinorHermitianFiber x (L v) (K z) + s.spinorHermitianFiber x (L w) (K z)
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro r v
        ext z
        change s.spinorHermitianFiber x (L (r • v)) (K z) =
          r • s.spinorHermitianFiber x (L v) (K z)
        rw [L.map_smul]
        change spinorHermitian (r • id (α := S) (L v)) (id (α := S) (K z)) =
          r • spinorHermitian (id (α := S) (L v)) (id (α := S) (K z))
        rw [algebra_compatible_smul ℂ r _, spinorHermitian.map_smulₛₗ,
          LinearMap.smul_apply]
        have hr : (starRingEnd ℂ) (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r :=
          Complex.conj_ofReal r
        rw [hr, algebraMap_smul] }
  let δ : Fin 4 → (Fin 4 → ℝ) := fun i => Pi.single i 1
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
      B (e (δ i)) (e (δ i)) =
        ∑ j : Fin 4, f.symm (e (δ i)) j • B (f (δ j)) (e (δ i)) := by
    have h := congrArg (B.flip (e (δ i))) (hexpand f (e (δ i)))
    simpa only [map_sum, map_smul, LinearMap.flip_apply] using h
  have hsecond (j : Fin 4) :
      (∑ i : Fin 4, f.symm (e (δ i)) j • B (f (δ j)) (e (δ i))) =
        B (f (δ j)) (f (δ j)) := by
    calc
      (∑ i : Fin 4, f.symm (e (δ i)) j • B (f (δ j)) (e (δ i))) =
          ∑ i : Fin 4, e.symm (f (δ j)) i • B (f (δ j)) (e (δ i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcross i j]
      _ = B (f (δ j)) (f (δ j)) := by
        have h := congrArg (B (f (δ j))) (hexpand e (f (δ j)))
        simpa only [map_sum, map_smul] using h.symm
  change (∑ i : Fin 4, B (e (δ i)) (e (δ i))) = ∑ i : Fin 4, B (f (δ i)) (f (δ i))
  calc
    (∑ i : Fin 4, B (e (δ i)) (e (δ i))) =
        ∑ i : Fin 4, ∑ j : Fin 4, f.symm (e (δ i)) j • B (f (δ j)) (e (δ i)) :=
      Finset.sum_congr rfl fun i _ => hfirst i
    _ = ∑ j : Fin 4, ∑ i : Fin 4, f.symm (e (δ i)) j • B (f (δ j)) (e (δ i)) :=
      Finset.sum_comm
    _ = ∑ j : Fin 4, B (f (δ j)) (f (δ j)) := Finset.sum_congr rfl fun j _ => hsecond j

end Smoothability.TangentSpinLift
