/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryHarmonicRemainder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Bounded measurable data for the actual harmonic remainder -/

noncomputable section
open Set Filter MeasureTheory DeGiorgi DifferentialGeometry.Analysis
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Subtract the same smooth Poisson lift and choose zero only on the deleted
set. This constructs the bounded measurable harmonic data, rather than
assuming a Sobolev extension of the original potential. -/
theorem exists_bounded_measurable_harmonic_remainder
    {O S : Set V} (openO : IsOpen O) (closedS : IsClosed S)
    {a : V → Matrix (Fin d) (Fin d) ℝ} {f v : V → ℝ}
    (sa : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O)
    (sf : ContDiffOn ℝ ∞ f (O \ S)) (sv : ContDiffOn ℝ ∞ v O)
    (bounded : ∀ K, IsCompact K → K ⊆ O →
      ∃ B, ∀ x ∈ K \ S, ‖f x‖ ≤ B)
    (source : ∀ x ∈ O \ S,
      (∑ i : Fin d, fderiv ℝ
        (fun y => matMulE (a y) (smoothGradField f y) i) x
        (EuclideanSpace.single i 1)) =
      ∑ i : Fin d, fderiv ℝ
        (fun y => matMulE (a y) (smoothGradField v y) i) x
        (EuclideanSpace.single i 1)) :
    ∃ q : V → ℝ, Measurable q ∧ ContDiffOn ℝ ∞ q (O \ S) ∧
      EqOn q (f - v) (O \ S) ∧
      (∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ x ∈ K, ‖q x‖ ≤ B) ∧
      ∀ x ∈ O \ S, (∑ i : Fin d, fderiv ℝ
        (fun y => matMulE (a y) (smoothGradField q y) i) x
        (EuclideanSpace.single i 1)) = 0 := by
  classical
  let T := O \ S
  have op : IsOpen T := openO.sdiff closedS
  let q : V → ℝ := T.piecewise (f - v) 0
  have equal : EqOn q (f - v) T := by
    intro x hx
    exact piecewise_eq_of_mem T (f - v) 0 hx
  have smooth : ContDiffOn ℝ ∞ q T :=
    (sf.sub (sv.mono sdiff_subset)).congr equal
  have measurable : Measurable q :=
    (sf.sub (sv.mono sdiff_subset)).continuousOn.measurable_piecewise
      continuous_zero.continuousOn op.measurableSet
  refine ⟨q, measurable, smooth, equal, ?_, ?_⟩
  · intro K compact sub
    obtain ⟨Bf, hf⟩ := bounded K compact sub
    obtain ⟨Bv, hv⟩ := compact.exists_bound_of_continuousOn (sv.continuousOn.mono sub)
    refine ⟨max (Bf + Bv) 0, ?_⟩
    intro x hx
    by_cases regular : x ∈ T
    · rw [equal regular]
      exact (norm_sub_le (f x) (v x)).trans
        ((add_le_add (hf x ⟨hx, regular.2⟩) (hv x hx)).trans (le_max_left _ _))
    · have zero : q x = 0 := piecewise_eq_of_notMem T (f - v) 0 regular
      rw [zero, norm_zero]
      exact le_max_right _ _
  · intro x hx
    have germ : q =ᶠ[𝓝 x] f - v := by
      filter_upwards [op.mem_nhds hx] with y hy
      exact equal hy
    have gradients : smoothGradField q =ᶠ[𝓝 x] smoothGradField (f - v) := by
      filter_upwards [germ.fderiv (𝕜 := ℝ)] with y hy
      exact congrArg (fun L : V →L[ℝ] ℝ =>
        WithLp.toLp 2 (fun i => L (EuclideanSpace.single i 1))) hy
    have flux (i : Fin d) :
        (fun y => matMulE (a y) (smoothGradField q y) i) =ᶠ[𝓝 x]
        (fun y => matMulE (a y) (smoothGradField (f - v) y) i) := by
      filter_upwards [gradients] with y hy
      rw [hy]
    have identity : (∑ i : Fin d, fderiv ℝ
        (fun y => matMulE (a y) (smoothGradField q y) i) x
        (EuclideanSpace.single i 1)) =
      ∑ i : Fin d, fderiv ℝ
        (fun y => matMulE (a y) (smoothGradField (f - v) y) i) x
        (EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(flux i).fderiv_eq]
    rw [identity]
    exact divergence_sub_eq_zero_of_same_source
      (fun i j => ((sa i j).contDiffAt (openO.mem_nhds hx.1)).differentiableAt (by simp))
      ((sf.contDiffAt (op.mem_nhds hx)).of_le (by simp))
      ((sv.contDiffAt (openO.mem_nhds hx.1)).of_le (by simp)) (source x hx)

end RicciFlow.VolumeDichotomy.Closing
