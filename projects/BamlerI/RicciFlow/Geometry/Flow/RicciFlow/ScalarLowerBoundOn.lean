/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-!
# Scalar lower bounds on the original Ricci-flow time domain

Bamler I, arXiv:2008.07093v3, Lemma `Lem_lower_scal`, lines 444–449.
The actual Ricci equation produces the solution and regular-time interfaces.
The printed denominator is proved positive, including equal times. The finite
infimum bound holds strictly after that infimum, even when it is not admitted;
it supplies no scalar control at an original reference equal to the infimum.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Topology Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

/-- The exact printed scalar comparison on the original domain. Positivity of
its denominator is produced from the flow, rather than required as an input. -/
theorem IsRicciFlowOn.scalar_lower_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hflow : IsRicciFlowOn g J) (hJ : OrdConnected J)
    {a t Rmin : ℝ} (ha : a ∈ J) (ht : t ∈ J) (hat : a ≤ t)
    (hinit : ∀ x, Rmin ≤ metricScalarAt (g a) x) :
    0 < (Module.finrank ℝ E : ℝ) / 2 - Rmin * (t - a) ∧
      ∀ x, ((Module.finrank ℝ E : ℝ) / 2) * Rmin /
        ((Module.finrank ℝ E : ℝ) / 2 - Rmin * (t - a)) ≤ metricScalarAt (g t) x := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  change 0 < n / 2 - Rmin * (t - a) ∧
    ∀ x, (n / 2) * Rmin / (n / 2 - Rmin * (t - a)) ≤ metricScalarAt (g t) x
  rcases hat.eq_or_lt with heq | hlt
  · subst t
    have hn2 : n / 2 ≠ 0 := ne_of_gt (div_pos hn (by norm_num))
    simpa only [sub_self, mul_zero, sub_zero,
      mul_div_cancel_left₀ Rmin hn2] using
      And.intro (by positivity : 0 < n / 2) hinit
  let D := RealTimeInterval.closed a t hlt.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono (hJ.out ha ht)
  have hS : IsSolutionOn S := hrestricted.isSolutionOn_of_ordConnected
    ordConnected_Icc hlt (fun _ h => h)
  have h := scalar_lower_bound_slab S hS (fun _ h => h) (fun _ h => h)
    hinit t ⟨hlt.le, le_rfl⟩
  change 0 < 1 - (2 / n) * Rmin * (t - a) ∧
    ∀ x, Rmin / (1 - (2 / n) * Rmin * (t - a)) ≤ metricScalarAt (g t) x at h
  have heq : n / 2 - Rmin * (t - a) =
      (n / 2) * (1 - (2 / n) * Rmin * (t - a)) := by
    field_simp
  have hden : 0 < n / 2 - Rmin * (t - a) := by
    rw [heq]
    exact mul_pos (by positivity) h.1
  refine ⟨hden, fun x => ?_⟩
  calc
    (n / 2) * Rmin / (n / 2 - Rmin * (t - a)) =
        Rmin / (1 - (2 / n) * Rmin * (t - a)) := by
      rw [heq]
      exact mul_div_mul_left Rmin _ (div_ne_zero hn.ne' (by norm_num))
    _ ≤ _ := h.2 x

private def scalarSourceInterval (J : Set ℝ) (t : ℝ) (ht : t ∈ J) :
    RealTimeInterval where
  carrier := J
  regular := interior J
  initial := t
  initial_mem := ht
  regular_subset := interior_subset
  regular_isOpen := isOpen_interior
  regular_mem_nhds := fun h => mem_interior_iff_mem_nhds.mp h

/-- The finite-infimum scalar bound from raw geometry. The strict inequality
`sInf J < t` is essential; the lower endpoint need not belong to `J`. -/
theorem IsRicciFlowOn.scalar_lower_bound_csInf
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hflow : IsRicciFlowOn g J) (hJ : OrdConnected J) (hbelow : BddBelow J)
    {t : ℝ} (ht : t ∈ J) (hstart : sInf J < t) (x : M) :
    -(Module.finrank ℝ E : ℝ) / (2 * (t - sInf J)) ≤ metricScalarAt (g t) x := by
  obtain ⟨a, ha, hat⟩ := (csInf_lt_iff hbelow ⟨t, ht⟩).mp hstart
  let D := scalarSourceInterval J t ht
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected
    (S := S) hJ hat (hJ.out ha ht)
  exact DifferentialGeometry.PDE.RicciFlow.scalar_lower_bound_csInf S hS hJ
    (fun _ h => h) hbelow ht hstart x

/-- An actual Ricci flow on an original interval unbounded into the past has
nonnegative scalar curvature. No uniform ancient curvature bound is assumed. -/
theorem IsRicciFlowOn.scalar_nonneg_of_not_bddBelow
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hflow : IsRicciFlowOn g J) (hJ : OrdConnected J) (hbelow : ¬ BddBelow J)
    {t : ℝ} (ht : t ∈ J) (x : M) : 0 ≤ metricScalarAt (g t) x := by
  obtain ⟨a, ha, hat⟩ := not_bddBelow_iff.mp hbelow t
  let D := scalarSourceInterval J t ht
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected
    (S := S) hJ hat (hJ.out ha ht)
  exact DifferentialGeometry.PDE.RicciFlow.scalar_nonneg_of_not_bddBelow S hS hJ
    (fun _ h => h) hbelow ht x

end RicciFlow.Geometry.Flow
