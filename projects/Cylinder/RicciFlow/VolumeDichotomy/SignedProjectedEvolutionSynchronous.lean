import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionLeibniz
import DifferentialGeometry.Geometry.Metric.Evaluation

/-! # Differentiating the normal-slot correction in a synchronous plane frame

Only first derivatives of the horizontal frame are needed at the center. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smooth ambient covariant derivative field, with no prescribed frame gauge. -/
def projectedEvolutionFieldDerivative (g : SmoothRiemannianMetric I M)
    (X ν : SmoothTangentField (I := I) (M := M)) :
    SmoothTangentField (I := I) (M := M) :=
  ⟨fun y => metricCov g (fun z => ν z) y (X y),
    covApply_contMDiff (cov := LeviCivita g) X.contMDiff ν.contMDiff⟩

omit [I.Boundaryless] [T2Space M] in
/-- A local unit normal has covariant derivative orthogonal to itself. -/
theorem unitNormal_covDerivative_orthogonal
    (g : SmoothRiemannianMetric I M) (ν : SmoothTangentField (I := I) (M := M))
    (x : M) (V : TangentSpace I x)
    (hunit : (fun y => g.inner y (ν y) (ν y)) =ᶠ[nhds x] fun _ => 1) :
    g.inner x (ν x) (metricCov g (fun y => ν y) x V) = 0 := by
  have hc := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) V
    (ν.contMDiff.mdifferentiableAt (by simp)) (ν.contMDiff.mdifferentiableAt (by simp))
  have hz : mvfderiv I (fun y => g.inner y (ν y) (ν y)) x V = 0 := by
    rw [DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr V hunit,mvfderiv_const]
    rfl
  rw [hz] at hc
  change 0 = g.inner x (metricCov g (fun y => ν y) x V) (ν x) +
    g.inner x (ν x) (metricCov g (fun y => ν y) x V) at hc
  rw [g.symm x (metricCov g (fun y => ν y) x V)] at hc
  linarith

omit [I.Boundaryless] [T2Space M] in
/-- In a synchronous induced gauge, differentiating a normal curvature slot
produces the first curvature jet, one normal derivative, and the ordered
normal-normal slot terms. -/
theorem tensor_normal_slot_derivative_synchronous {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M) (i : Fin s)
    (hsync : ∀ k, metricCov g (fun y => U k y) x (X x) =
      (-g.inner x (U k x) (metricCov g (fun y => ν y) x (X x))) • ν x) :
    mvfderiv I (fun y => A y (Function.update (fun k => U k y) i (ν y))) x (X x) =
      totalNabla0SFun s (metricCov g) A x
        (Fin.cons (X x) (Function.update (fun k => U k x) i (ν x))) +
      A x (Function.update (fun k => U k x) i (metricCov g (fun y => ν y) x (X x))) -
      ∑ k ∈ Finset.univ.erase i,
        g.inner x (U k x) (metricCov g (fun y => ν y) x (X x)) *
        A x (Function.update (Function.update (fun j => U j x) i (ν x)) k (ν x)) := by
  classical
  let W := Function.update U i ν
  have hw (y : M) : (fun k => W k y) = Function.update (fun k => U k y) i (ν y) := by
    ext k; by_cases hki : k=i <;> simp [W,hki]
  have hh := nabla0SFun_eval_smooth_slots (metricCov g) X W A x
  have ht := totalNabla0SFun_apply_section s (metricCov g) X A x (fun k => W k x)
  rw [← ht] at hh
  simp_rw [hw] at hh
  have hterm (k : Fin s) (hki : k ≠ i) :
      A x (Function.update (Function.update (fun j => U j x) i (ν x)) k
        (metricCov g (fun y => W k y) x (X x))) =
      -(g.inner x (U k x) (metricCov g (fun y => ν y) x (X x)) *
        A x (Function.update (Function.update (fun j => U j x) i (ν x)) k (ν x))) := by
    simp only [W,Function.update_of_ne hki]
    rw [hsync k]
    simpa only [smul_eq_mul,neg_mul] using
      (A x).map_update_smul
        (Function.update (fun j => U j x) i (ν x)) k
        (-g.inner x (U k x) (metricCov g (fun y => ν y) x (X x))) (ν x)
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin s))
    (fun k => A x (Function.update (Function.update (fun j => U j x) i (ν x)) k
      (metricCov g (fun y => W k y) x (X x)))) (Finset.mem_univ i)
  rw [← hsplit] at hh
  have hsum : (∑ k ∈ Finset.univ.erase i,
      A x (Function.update (Function.update (fun j => U j x) i (ν x)) k
        (metricCov g (fun y => W k y) x (X x)))) =
      -(∑ k ∈ Finset.univ.erase i,
        g.inner x (U k x) (metricCov g (fun y => ν y) x (X x)) *
        A x (Function.update (Function.update (fun j => U j x) i (ν x)) k (ν x))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k hk => hterm k (Finset.mem_erase.mp hk).1)
  rw [hsum] at hh
  simp only [W,Function.update_self,Function.update_idem] at hh
  linarith

/-- The derivative of the second fundamental coefficient has no frame error
in an induced synchronous gauge: the potentially troublesome term is zero
because the normal is unit. -/
theorem normalCoefficient_derivative_synchronous
    (g : SmoothRiemannianMetric I M)
    (ν X U : SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : (fun y => g.inner y (ν y) (ν y)) =ᶠ[nhds x] fun _ => 1)
    (hsync : metricCov g (fun y => U y) x (X x) =
      (-g.inner x (U x) (metricCov g (fun y => ν y) x (X x))) • ν x) :
    mvfderiv I (fun y => g.inner y (U y) (metricCov g (fun z => ν z) y (X y))) x (X x) =
      g.inner x (U x) (metricCov g
        (fun y => metricCov g (fun z => ν z) y (X y)) x (X x)) := by
  let D := projectedEvolutionFieldDerivative g X ν
  have hc := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (X x)
    (U.contMDiff.mdifferentiableAt (by simp)) (D.contMDiff.mdifferentiableAt (by simp))
  change mvfderiv I (fun y => g.inner y (U y) (D y)) x (X x) =
    g.inner x (metricCov g (fun y => U y) x (X x)) (D x) +
    g.inner x (U x) (metricCov g (fun y => D y) x (X x)) at hc
  rw [hsync] at hc
  have hD (y : M) : D y = metricCov g (fun z => ν z) y (X y) := rfl
  simp only [hD] at hc
  have hz := unitNormal_covDerivative_orthogonal g ν x (X x) hunit
  simpa only [map_smul,smul_apply,smul_eq_mul,hz,mul_zero,zero_add] using hc

end RicciFlow.VolumeDichotomy
