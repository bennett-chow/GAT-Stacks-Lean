/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.RadialGeodesic
import Mathlib.Topology.MetricSpace.Completion

/-!+# Completion of an open ball in a complete geodesic space

At positive radius the open ball is dense in the closed ball. Completing it
therefore gives precisely the closed ball, with its ambient distance. This is
the geometric bridge behind the compact closed-ball GH convention in CJN.
-/

noncomputable section
open Set UniformSpace

namespace Isometry
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
  {f : X → Y}

/-- Extend a dense isometry to an isometric equivalence from the completion. -/
def completionIsometryEquiv (hf : Isometry f) (hd : DenseRange f) : Completion X ≃ᵢ Y := by
  let F := Completion.extension f
  have hF : Isometry F := hf.completion_extension
  have hsub : range f ⊆ range F := by
    rintro y ⟨x, rfl⟩
    exact ⟨(x : Completion X), Completion.extension_coe hf.uniformContinuous x⟩
  have hclosed : IsClosed (range F) :=
    hF.antilipschitzWith.isClosed_range hF.uniformContinuous
  have hsurj : Function.Surjective F := range_eq_univ.mp <| by
    rw [← hclosed.closure_eq]
    exact (hd.mono hsub).closure_eq
  exact { toEquiv := Equiv.ofBijective F ⟨hF.injective, hsurj⟩, isometry_toFun := hF }

@[simp] theorem completionIsometryEquiv_coe (hf : Isometry f) (hd : DenseRange f) (x : X) :
    hf.completionIsometryEquiv hd (x : Completion X) = f x :=
  Completion.extension_coe hf.uniformContinuous x

end Isometry

namespace Metric
variable {X : Type*} [MetricSpace X]

/-- Positive-radius closed balls are the closures of open balls in any space
with constant-speed minimizing segments. The assertion is false at radius zero. -/
theorem closure_ball_eq_closedBall_of_geodesic
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (p : X) {R : ℝ} (hR : 0 < R) : closure (ball p R) = closedBall p R := by
  apply Subset.antisymm (closure_minimal ball_subset_closedBall isClosed_closedBall)
  intro x hx
  apply mem_closure_iff.mpr
  intro ε hε
  obtain ⟨γ, hγ⟩ := hseg p x
  obtain ⟨z, hz, hzx⟩ := exists_radial_point_of_geodesic p x γ hγ
    (max (R - ε / 2) 0) (le_max_right _ _)
  have hsR : max (R - ε / 2) 0 < R := max_lt (by linarith) hR
  refine ⟨z, ?_, ?_⟩
  · exact (hz.trans_le (min_le_left _ _)).trans_lt hsR
  · rw [dist_comm, hzx]
    apply max_lt
    · have := le_max_left (R - ε / 2) 0
      have hxR : dist x p ≤ R := hx
      linarith
    · exact hε

/-- Whenever an open ball is dense in the corresponding closed ball, completion
identifies the two metric spaces. -/
def openBallCompletionIsometryOfClosure [CompleteSpace X] (p : X) (R : ℝ)
    (hclosure : closure (ball p R) = closedBall p R) :
    Completion (ball p R) ≃ᵢ closedBall p R := by
  let : CompleteSpace (closedBall p R) := isClosed_closedBall.completeSpace_coe
  let f : ball p R → closedBall p R := Set.inclusion ball_subset_closedBall
  have hf : Isometry f := fun _ _ => rfl
  have hd : DenseRange f := (denseRange_inclusion_iff ball_subset_closedBall).mpr <| by
    rw [hclosure]
  exact hf.completionIsometryEquiv hd

/-- The metric completion of a positive open ball is canonically isometric to
the corresponding closed ball. In a proper space this is a compact completion. -/
def openBallCompletionIsometry [CompleteSpace X]
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (p : X) {R : ℝ} (hR : 0 < R) : Completion (ball p R) ≃ᵢ closedBall p R :=
  openBallCompletionIsometryOfClosure p R (closure_ball_eq_closedBall_of_geodesic hseg p hR)

end Metric
