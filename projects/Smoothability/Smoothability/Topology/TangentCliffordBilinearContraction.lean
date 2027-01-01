/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentCliffordMixed
public import Smoothability.Topology.TangentCliffordContraction
import Mathlib.Tactic.Module

/-! # Bilinear contraction of the original negative Clifford action -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance bilinearContractionAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance bilinearContractionSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
/-- The negative Clifford contraction of any bilinear spinor-valued map splits
into its negative metric trace and half its antisymmetric contraction.
The actual quadratic frame is arbitrary; no symmetry of the map is required. -/
theorem tangentClifford_bilinear_contraction (x : M)
    (q : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap))
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] s.spinorCore.Fiber x) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      s.tangentCliffordFiber x (q (Pi.single i 1))
        (s.tangentCliffordFiber x (q (Pi.single j 1))
          (A (q (Pi.single j 1))
            (q (Pi.single i 1))))) =
    -(∑ i : Fin 4, A (q (Pi.single i 1))
        (q (Pi.single i 1))) +
      (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
        s.tangentCliffordFiber x (q (Pi.single i 1))
          (s.tangentCliffordFiber x (q (Pi.single j 1))
            (A (q (Pi.single j 1))
                (q (Pi.single i 1)) -
              A (q (Pi.single i 1))
                (q (Pi.single j 1)))) := by
  let e := fun i : Fin 4 => q (Pi.single i 1)
  let C := fun i => s.tangentCliffordFiber x (e i)
  have hpair (i j : Fin 4) (z : s.spinorCore.Fiber x) :
      C i (C j z) + C j (C i z) = if i = j then -(z + z) else 0 := by
    have h := s.tangentCliffordFiber_anticommutator x (e i) (e j) z
    have hg : s.metric.inner x (e i) (e j) = (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i :=
      bilin_positiveCliffordFrame_coordinate (s.metric.inner x).toBilinForm
        (s.metric.symm x) q i (Pi.single j 1)
    rw [hg] at h
    by_cases hij : i = j
    · subst j
      simpa [C, e, neg_smul, two_smul] using h
    · simpa [C, e, Pi.single_apply, hij] using h
  let T := ∑ i : Fin 4, ∑ j : Fin 4, C i (C j (A (e j) (e i)))
  let U := ∑ i : Fin 4, ∑ j : Fin 4, C j (C i (A (e j) (e i)))
  let P := -(∑ i : Fin 4, A (e i) (e i))
  have hTU : T + U = (2 : ℝ) • P := by
    change (∑ i : Fin 4, ∑ j : Fin 4, C i (C j (A (e j) (e i)))) +
      (∑ i : Fin 4, ∑ j : Fin 4, C j (C i (A (e j) (e i)))) = _
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hpair]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [P, Finset.sum_neg_distrib, Finset.sum_add_distrib, two_smul, neg_add]
  have hanti : (∑ i : Fin 4, ∑ j : Fin 4,
      C i (C j (A (e j) (e i) - A (e i) (e j)))) = T - U := by
    simp only [map_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  change T = P + (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
    C i (C j (A (e j) (e i) - A (e i) (e j)))
  rw [hanti]
  apply (smul_right_injective (s.spinorCore.Fiber x) (by norm_num : (2 : ℝ) ≠ 0))
  change (2 : ℝ) • T = (2 : ℝ) • (P + (1 / 2 : ℝ) • (T - U))
  rw [smul_add, smul_smul]
  norm_num only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  rw [← hTU, two_smul]
  abel

end Smoothability.TangentSpinLift
