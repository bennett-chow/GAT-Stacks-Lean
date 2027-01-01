import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionSynchronous
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Realization

/-! The differentiated normal-slot correction, with all factors tied to the
actual connection and tensor evaluation. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Differentiation of the actual induced jet splits into the ambient jet
and the explicit normal-slot correction; both scalar functions are smooth. -/
theorem inducedTensorJet_derivative_split {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M) :
    mvfderiv I (fun y => inducedTensorJet g (fun z => ν z) A y (X y) (fun i => U i y))
        x (X x) =
      mvfderiv I (fun y => totalNabla0SFun s (metricCov g) A y
        (Fin.cons (X y) (fun i => U i y))) x (X x) -
      mvfderiv I (fun y => ∑ i, g.inner y (U i y) (metricCov g (fun z => ν z) y (X y)) *
        A y (Function.update (fun j => U j y) i (ν y))) x (X x) := by
  classical
  let NA := totalNabla0S s (metricCov g) A
    (totalNabla0S_regularity s (metricCov g) (metricCov_smooth g) A)
  let T : Fin (s+1) → SmoothTangentField (I := I) (M := M) := Fin.cons X U
  have hN := TensorMultilinear.contMDiff_tensor0SField_apply NA T
  have hslots (y : M) : (fun k => T k y) =
      Fin.cons (X y) (fun i => U i y) := by
    ext k; refine Fin.cases ?_ (fun i => ?_) k <;> rfl
  simp_rw [hslots] at hN
  have hα (i : Fin s) : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => g.inner y (U i y) (metricCov g (fun z => ν z) y (X y))) x :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g (U i)
      (projectedEvolutionFieldDerivative g X ν)).mdifferentiableAt (by simp)
  have hβ (i : Fin s) : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => A y (Function.update (fun j => U j y) i (ν y))) x := by
    have h := TensorMultilinear.contMDiff_tensor0SField_apply A (Function.update U i ν)
    have hw (y : M) : (fun k => Function.update U i ν k y) =
        Function.update (fun k => U k y) i (ν y) := by
      ext k; by_cases hki : k=i <;> simp [hki]
    simp_rw [hw] at h
    exact h.mdifferentiableAt (by simp)
  have hC : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => ∑ i, g.inner y (U i y) (metricCov g (fun z => ν z) y (X y)) *
        A y (Function.update (fun j => U j y) i (ν y))) x := by
    let α : Fin s → M → ℝ := fun i y =>
      g.inner y (U i y) (metricCov g (fun z => ν z) y (X y))
    let β : Fin s → M → ℝ := fun i y =>
      A y (Function.update (fun j => U j y) i (ν y))
    have hsum : (∑ i, α i * β i) = (fun y => ∑ i, α i y * β i y) := by
      funext y
      simp only [Finset.sum_apply,Pi.mul_apply]
    have hh := mdifferentiableAt_finset_sum Finset.univ (fun i => α i * β i)
      (fun i _ => (hα i).mul (hβ i))
    rw [hsum] at hh
    exact hh
  have hn := hN.mdifferentiableAt (x := x) (by simp)
  change MDifferentiableAt I 𝓘(ℝ, ℝ)
    (fun y => totalNabla0SFun s (metricCov g) A y
      (Fin.cons (X y) (fun i => U i y))) x at hn
  unfold inducedTensorJet
  exact DifferentialGeometry.Tensor.RicciIdentity.mvfderiv_sub_at (X x) hn hC

/-- Twice the curvature-jet contribution in the commutator arises by combining
this differentiated correction with the ordinary moving-slot trace terms. -/
theorem normalCorrection_derivative_synchronous {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : (fun y => g.inner y (ν y) (ν y)) =ᶠ[nhds x] fun _ => 1)
    (hsync : ∀ k, metricCov g (fun y => U k y) x (X x) =
      (-g.inner x (U k x) (metricCov g (fun y => ν y) x (X x))) • ν x) :
    mvfderiv I (fun y => ∑ i, g.inner y (U i y) (metricCov g (fun z => ν z) y (X y)) *
      A y (Function.update (fun j => U j y) i (ν y))) x (X x) =
    ∑ i, (g.inner x (U i x) (metricCov g (fun z => ν z) x (X x)) *
      (totalNabla0SFun s (metricCov g) A x
          (Fin.cons (X x) (Function.update (fun j => U j x) i (ν x))) +
        A x (Function.update (fun j => U j x) i (metricCov g (fun z => ν z) x (X x))) -
        ∑ k ∈ Finset.univ.erase i,
          g.inner x (U k x) (metricCov g (fun z => ν z) x (X x)) *
          A x (Function.update (Function.update (fun j => U j x) i (ν x)) k (ν x))) +
      A x (Function.update (fun j => U j x) i (ν x)) *
        g.inner x (U i x) (metricCov g
          (fun y => metricCov g (fun z => ν z) y (X y)) x (X x))) := by
  classical
  have hα (i : Fin s) : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => g.inner y (U i y) (metricCov g (fun z => ν z) y (X y))) x :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g (U i)
      (projectedEvolutionFieldDerivative g X ν)).mdifferentiableAt (by simp)
  have hβ (i : Fin s) : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => A y (Function.update (fun j => U j y) i (ν y))) x := by
    have h := TensorMultilinear.contMDiff_tensor0SField_apply A (Function.update U i ν)
    have hw (y : M) : (fun k => Function.update U i ν k y) =
        Function.update (fun k => U k y) i (ν y) := by
      ext k; by_cases hki : k=i <;> simp [hki]
    simp_rw [hw] at h
    exact h.mdifferentiableAt (by simp)
  have hh := mvfderiv_finset_sum_mul_at Finset.univ
    (fun i y => g.inner y (U i y) (metricCov g (fun z => ν z) y (X y)))
    (fun i y => A y (Function.update (fun j => U j y) i (ν y))) (X x)
    (fun i _ => hα i) (fun i _ => hβ i)
  simp_rw [tensor_normal_slot_derivative_synchronous g ν X A U x _ hsync,
    normalCoefficient_derivative_synchronous g ν X _ x hunit (hsync _)] at hh
  exact hh

end RicciFlow.VolumeDichotomy
