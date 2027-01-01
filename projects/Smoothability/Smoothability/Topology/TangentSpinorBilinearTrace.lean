/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentCliffordContraction

/-! # Frame independence of an original spinor-valued quadratic trace -/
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

local instance spinorTraceRealModule (x : M) : Module ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (Module ℝ S)

local instance spinorTraceAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance spinorTraceSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)

/-- The actual metric trace of an original spinor-valued bilinear map is
independent of its original quadratic frame. No symmetry assumption is needed. -/
theorem spinorBilinearTrace_frame_independent (x : M)
    (e f : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap))
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] s.spinorCore.Fiber x) :
    (∑ i : Fin 4, A (e (Pi.single i 1)) (e (Pi.single i 1))) =
      ∑ i : Fin 4, A (f (Pi.single i 1)) (f (Pi.single i 1)) := by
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
      A (e (δ i)) (e (δ i)) =
        ∑ j : Fin 4, f.symm (e (δ i)) j • A (f (δ j)) (e (δ i)) := by
    have h := congrArg (fun w => A w (e (δ i))) (hexpand f (e (δ i)))
    simpa only [map_sum, map_smul, sum_apply, smul_apply] using h
  have hsecond (j : Fin 4) :
      (∑ i : Fin 4, f.symm (e (δ i)) j • A (f (δ j)) (e (δ i))) =
        A (f (δ j)) (f (δ j)) := by
    calc
      (∑ i : Fin 4, f.symm (e (δ i)) j • A (f (δ j)) (e (δ i))) =
          ∑ i : Fin 4, e.symm (f (δ j)) i • A (f (δ j)) (e (δ i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcross i j]
      _ = A (f (δ j)) (f (δ j)) := by
        have h := congrArg (A (f (δ j))) (hexpand e (f (δ j)))
        simpa only [map_sum, map_smul] using h.symm
  calc
    (∑ i : Fin 4, A (e (δ i)) (e (δ i))) =
        ∑ i : Fin 4, ∑ j : Fin 4, f.symm (e (δ i)) j • A (f (δ j)) (e (δ i)) :=
      Finset.sum_congr rfl fun i _ => hfirst i
    _ = ∑ j : Fin 4, ∑ i : Fin 4, f.symm (e (δ i)) j • A (f (δ j)) (e (δ i)) :=
      Finset.sum_comm
    _ = ∑ j : Fin 4, A (f (δ j)) (f (δ j)) := Finset.sum_congr rfl fun j _ => hsecond j

end Smoothability.TangentSpinLift
