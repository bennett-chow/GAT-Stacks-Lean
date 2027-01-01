/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness

/-!
# Strong recovery in the native scalar H¹ completion

Strong scalar L² convergence and convergence of the native Dirichlet norm defect
imply strong native H¹ convergence of the whole sequence. Boundedness is derived
from these two convergence hypotheses. Native weak compactness is applied to each
cofinal subsequence, and the Hilbert norm identity recovers strong convergence.
-/

noncomputable section
open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Use the native Borel structure for actual-volume scalar integration. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is the Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- Strong scalar L² convergence and convergence of the native Dirichlet defect
recover strong convergence of the whole native scalar H¹ sequence. -/
theorem scalarH1_tendsto_of_tendsto_L2_and_norm_defect
    (g : SmoothRiemannianMetric I M) (s : ℕ → TensorH1Compl g 0 0)
    (a : TensorH1Compl g 0 0)
    (hu : Tendsto (fun n => scalarH1ToL2 g (s n)) atTop
      (𝓝 (scalarH1ToL2 g a)))
    (hd : Tendsto (fun n => ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2) atTop
      (𝓝 (‖a‖ ^ 2 - ‖scalarH1ToL2 g a‖ ^ 2))) :
    Tendsto s atTop (𝓝 a) := by
  have hn2 : Tendsto (fun n => ‖s n‖ ^ 2) atTop (𝓝 (‖a‖ ^ 2)) := by
    convert hd.add (hu.norm.pow 2) using 1 <;> simp only [sub_add_cancel]
  have hn : Tendsto (fun n => ‖s n‖) atTop (𝓝 ‖a‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hn2.sqrt
  obtain ⟨R, hR0, hR⟩ := (Metric.isBounded_range_of_tendsto _ hn).exists_pos_norm_le
  have hs : ∀ n, ‖s n‖ ≤ R := by
    intro n
    simpa only [norm_norm] using hR (‖s n‖) (Set.mem_range_self n)
  let R' : ℝ≥0 := ⟨R, hR0.le⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨b, φ, hφ, hjb, huniq, hweak, hbR, hbnorm, hbdefect⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g (fun n => s (ns n))
      (scalarH1ToL2 g a) R' (fun n => hs (ns n)) (hu.comp hns)
  have hba : b = a := scalarH1ToL2_injective g hjb
  subst b
  refine ⟨φ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hi : Tendsto (fun n => ⟪a, s (ns (φ n))⟫_ℝ) atTop (𝓝 (‖a‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using hweak (innerSL ℝ a)
  have hn2' := hn2.comp (hns.comp hφ.tendsto_atTop)
  have hcalc := (hn2'.sub (hi.const_mul 2)).add
    (tendsto_const_nhds (x := ‖a‖ ^ 2))
  have hzero : ‖a‖ ^ 2 - 2 * ‖a‖ ^ 2 + ‖a‖ ^ 2 = (0 : ℝ) := by ring
  have heq (n : ℕ) : ‖s (ns (φ n)) - a‖ ^ 2 =
      ‖s (ns (φ n))‖ ^ 2 - 2 * ⟪a, s (ns (φ n))⟫_ℝ + ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hdist2 : Tendsto (fun n => ‖s (ns (φ n)) - a‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [heq, hzero, Function.comp_def] using hcalc
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hdist2.sqrt
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
