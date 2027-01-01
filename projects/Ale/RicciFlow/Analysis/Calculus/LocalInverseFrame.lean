/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-! # A smooth global representative of an actual local inverse frame -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ContinuousLinearMap
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near any point where a smooth operator field is invertible, its actual
inverse has a globally smooth compactly supported representative. Both inverse
identities hold on the produced closed ball. -/
theorem exists_contDiff_local_inverse_frame (theta : P → E →L[ℝ] F)
    (htheta : ContDiff ℝ ∞ theta) (p : P) (hp : (theta p).IsInvertible) :
    ∃ r > 0, ∃ A : P → F →L[ℝ] E,
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ∀ x ∈ closedBall p r,
        (theta x).comp (A x) = ContinuousLinearMap.id ℝ F ∧
          (A x).comp (theta x) = ContinuousLinearMap.id ℝ E := by
  let U : Set P := {x | (theta x).IsInvertible}
  have hU : IsOpen U := isOpen_setOfPred_isInvertible.preimage htheta.continuous
  have hi : ContDiffOn ℝ ∞ (fun x => (theta x).inverse) U := by
    intro x hx
    exact ((hx : (theta x).IsInvertible).contDiffAt_map_inverse.comp x
      htheta.contDiffAt).contDiffWithinAt
  obtain ⟨A, hA, hAc, he⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      (isCompact_singleton (x := p)) hU (singleton_subset_iff.mpr hp) hi
  have he' : A =ᶠ[𝓝 p] (fun x => (theta x).inverse) :=
    eventually_nhdsSet_iff_forall.mp he p (mem_singleton p)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (he'.and (hU.mem_nhds hp))
  refine ⟨r / 2, half_pos hr, A, hA, hAc, ?_⟩
  intro x hx
  have hx' : x ∈ ball p r :=
    (mem_closedBall.mp hx).trans_lt (half_lt_self hr)
  obtain ⟨heq, hxinv⟩ := hball hx'
  change A x = (theta x).inverse at heq
  rw [heq]
  rcases hxinv with ⟨e, he⟩
  rw [← he, inverse_equiv]
  constructor <;> ext v <;> simp

end ContinuousLinearMap
