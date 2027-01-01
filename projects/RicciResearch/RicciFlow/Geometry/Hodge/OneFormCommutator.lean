/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.HessianDivergence
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-!
# Contracted commutation for an arbitrary one-form

The divergence of the transposed covariant derivative differs from the
differential of the divergence by the Ricci action. No exactness assumption
on the one-form is used.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The contracted Ricci identity for an arbitrary smooth covector field. -/
theorem oneForm_divergence_commutator
    (g : SmoothRiemannianMetric I M)
    (alpha : Tensor0SField (I := I) (M := M) ∞ 1)
    (x : M) (v : TangentSpace I x) :
    covDiv0SField g (Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
      (metricNabla0S g alpha)) x (fun _ : Fin 1 => v) -
      metricNabla0S g (covDiv0SField g alpha) x (fun _ : Fin 1 => v) =
        ricciTensor g x v (cotangentSharp g x (alpha x)) := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D := metricNabla0S g alpha
  let A := metricNabla0S g D
  let b := coordinateFrameAtToBasis (I := I) x
  let gi := fun i j => inverseMetricFlatModelInChartComponent (I := I) g x i j (extChartAt I x x)
  have hinv := Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
    (I := I) g x
  let K := metricCurvatureSections (I := I) g
  have hn := nabla2OneFormRealizesAt_of_totalNabla_leviCivita g alpha D A
    (totalNabla0S_realizes 1 (metricCov g) alpha
      (totalNabla0S_regularity 1 (metricCov g) (metricCov_smooth g) alpha))
    (totalNabla0S_realizes 2 (metricCov g) D
      (totalNabla0S_regularity 2 (metricCov g) (metricCov_smooth g) D)) x
  have hc := oneFormThirdCovDerivCommAt_of_leviCivita g K.rm13 alpha D
    (alpha x) (A x) K.rm13Realizes rfl hn
  have hs := rm13MetricSkewAt_of_leviCivita_realizes g K.rm13 K.rm04
    K.rm13Realizes K.rm04Realizes (x := x)
  have ha : alpha x = dualToCotangent
      (tangentFlatLinear g x (cotangentSharp g x (alpha x))) := by
    apply cotangentToDualLinear_injective
    ext w
    simp [tangentFlatLinear_apply, cotangentSharp_inner]
  have hcurv := curvatureTraceOneFormEqRicVectorAt_of_metric_dual g K.ricci K.rm13
    (alpha x) b gi (cotangentSharp g x (alpha x)) hinv K.ricciRealizes hs ha v
  have htrace := nabla_metricTraceFirstTwo0S (s := 0) (metricCov g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) D b gi hinv v (0 : Fin 0 → _)
  have htr : metricNabla0S g (covDiv0SField g alpha) x (fun _ : Fin 1 => v) =
      ∑ i, ∑ j, gi i j * A x (vec3 v (b i) (b j)) := by
    convert htrace using 1
    · congr 1
      funext i
      fin_cases i
      rfl
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 2
      funext k
      fin_cases k <;> rfl
  have hswap : covDiv0SField g
      (Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) D) x
        (fun _ : Fin 1 => v) =
      ∑ i, ∑ j, gi i j * A x (vec3 (b i) v (b j)) := by
    rw [covDiv0SField, metricTraceFirstTwoField_apply,
      metricTraceFirstTwo0STensor_apply, metricNabla0S_apply]
    rw [totalNabla0SFun_domDomCongr,
      metricTraceFirstTwo0SAt_eq_sum_basis g b gi hinv]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    change A x ((metricTraceInput (b i) (b j) (fun _ : Fin 1 => v)) ∘
      frontExtendEquiv (Equiv.swap (0 : Fin 2) 1)) = A x (vec3 (b i) v (b j))
    congr 1
    funext k
    fin_cases k <;> simp [Function.comp_def, frontExtendEquiv,
      metricTraceInput, vec3, Equiv.swap_apply_def] <;> rfl
  rw [hswap, htr, ← Finset.sum_sub_distrib]
  have he : (∑ i, ((∑ j, gi i j * A x (vec3 (b i) v (b j))) -
      ∑ j, gi i j * A x (vec3 v (b i) (b j)))) =
      -∑ i, ∑ j, gi i j * K.rm13 x (alpha x) (vec3 (b i) v (b j)) := by
    have hc' := hc
    unfold Tensor.RicciIdentity.OneFormThirdCovDerivCommAt at hc'
    simp only [← Finset.sum_sub_distrib, ← mul_sub, hc', mul_neg, Finset.sum_neg_distrib]
  rw [he]
  exact hcurv.trans (metricRicciAt_apply_eq_ricciTensor g x v (cotangentSharp g x (alpha x)))

end RicciFlow.Geometry.Hodge
