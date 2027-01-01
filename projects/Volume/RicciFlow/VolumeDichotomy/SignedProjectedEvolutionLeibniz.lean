import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionOperator

/-! # The proved first-order tensor Leibniz bridge for the induced connection

This identifies `inducedTensorJet` with the actual scalar evaluation product
rule, subtracting one genuine projected connection term in each slot. It is
the first step toward eliminating the separate second-order Leibniz contract.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- The induced first jet is the actual covariant tensor derivative associated
to the projected connection, rather than a surrogate pointwise formula. -/
theorem inducedTensorJet_eq_eval_derivative_sub_induced_slots {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M)
    (hU : ∀ i, (fun y => g.inner y (U i y) (ν y)) =ᶠ[nhds x] fun _ => 0) :
    inducedTensorJet g (fun y => ν y) A x (X x) (fun i => U i x) =
      mvfderiv I (fun y => A y (fun i => U i y)) x (X x) -
        ∑ i, A x (Function.update (fun j => U j x) i
          (normalComplementCov g (fun y => ν y) (fun y => U i y) x (X x))) := by
  classical
  have heval := nabla0SFun_eval_smooth_slots (metricCov g) X U A x
  have ht := totalNabla0SFun_apply_section s (metricCov g) X A x (fun i => U i x)
  rw [← ht] at heval
  have h (i : Fin s) :
      A x (Function.update (fun j => U j x) i
        (normalComplementCov g (fun y => ν y) (fun y => U i y) x (X x))) =
      A x (Function.update (fun j => U j x) i
        (metricCov g (fun y => U i y) x (X x))) +
        g.inner x (U i x) (metricCov g (fun y => ν y) x (X x)) *
          A x (Function.update (fun j => U j x) i (ν x)) := by
    unfold normalComplementCov normalComplementProjection
    rw [sub_eq_add_neg,(A x).map_update_add]
    rw [show -(g.inner x (metricCov g (fun y => U i y) x (X x)) (ν x) • ν x) =
      (-g.inner x (metricCov g (fun y => U i y) x (X x)) (ν x)) • ν x by simp]
    rw [(A x).map_update_smul,
      horizontal_connection_normal_component g ν (U i) x (X x) (hU i)]
    simp only [neg_neg,smul_eq_mul]
  unfold inducedTensorJet
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  linarith

end RicciFlow.VolumeDichotomy
