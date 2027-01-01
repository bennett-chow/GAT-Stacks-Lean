/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.MetricPairing
import RicciFlow.Geometry.Hodge.Insertion
import RicciFlow.Geometry.Hodge.CodifferentialOneForm

/-!
# The geometric Green identity in every degree

The cotangent contraction pairing is converted to an actual smooth one-form.
Metric compatibility and the covariant insertion rule give its covariant
derivative. Tracing that formula with the proved degree-one codifferential
identity gives the actual divergence identity
`div (sharp C(α, β)) = ⟨dα, β⟩ - ⟨α, δβ⟩`.

The existing divergence theorem then proves all-degree adjointness for the actual
exterior derivative, Levi-Civita codifferential, normalized form metric, and
Riemannian volume measure on a compact boundaryless manifold. No orientation or
positive-dimension assumption is imposed. Sobolev completion and elliptic
regularity are separate developments.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The contraction pairing as an actual smooth one-form. -/
def contractionOneForm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) :
    DifferentialForm I M 1 :=
  ofCotangent (contractionPairing g α β) (contractionPairing g α β).contMDiff_toFun

@[simp]
theorem contractionOneForm_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    contractionOneForm g α β x v =
      (normalizedMetric g k).inner x (α x) ((β x).curryLeft (v 0)) := rfl

/-- The covariant derivative of the contraction pairing for any metric-compatible connection. -/
theorem alternating_contractionOneForm [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I))
    (hcov : Geometry.Connection.IsMetricCompatible cov g) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) (x : M)
    (X v : TangentSpace I x) :
    cov.alternating 1 (contractionOneForm g α β) x X (fun _ => v) =
      (normalizedMetric g k).inner x (cov.alternating k α x X) ((β x).curryLeft v) +
        (normalizedMetric g k).inner x (α x)
          ((cov.alternating (k + 1) β x X).curryLeft v) := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  have hc := CovariantDerivative.alternating_apply_of_mdifferentiableAt cov 1
    (fun _ y => Y y) (contractionOneForm g α β).mdifferentiableAt
    (fun _ => Y.mdifferentiableAt) X
  simp only [contractionOneForm_apply, Fin.sum_univ_one, Function.update_self] at hc
  have hd := normalizedMetric_mvfderiv_inner g cov hcov α (insertion Y β) x X
  rw [alternating_insertion, insertion_apply, map_add] at hd
  have hc' : cov.alternating 1 (contractionOneForm g α β) x X (fun _ => Y x) =
      mvfderiv I (fun y => (normalizedMetric g k).inner y (α y) (insertion Y β y)) x X -
        (normalizedMetric g k).inner x (α x) ((β x).curryLeft (cov Y x X)) := hc
  have hd' : mvfderiv I (fun y => (normalizedMetric g k).inner y (α y) (insertion Y β y)) x X =
      (normalizedMetric g k).inner x (cov.alternating k α x X) ((β x).curryLeft (Y x)) +
        ((normalizedMetric g k).inner x (α x)
            ((cov.alternating (k + 1) β x X).curryLeft (Y x)) +
          (normalizedMetric g k).inner x (α x) ((β x).curryLeft (cov Y x X))) := hd
  rw [hd', add_sub_assoc, add_sub_cancel_right, hY] at hc'
  exact hc'


/-- The pointwise Green identity for the actual geometric differential operators. -/
theorem divergence_contractionOneForm [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) (x : M) :
    Integral.DivergenceTheorem.divergenceG g (sharpOneForm g (contractionOneForm g α β)) x =
      (normalizedMetric g (k + 1)).inner x (exteriorDerivative α x) (β x) -
        (normalizedMetric g k).inner x (α x) (codifferential g β x) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let C := contractionOneForm g α β
  let cov := Geometry.Connection.leviCivitaConnectionOfMetric g
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have hc := congrArg (fun a : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ => a 0)
    (codifferential_apply_orthonormal g C e he)
  have hc' : toFunction (codifferential g C) x =
      -(∑ i, cov.alternating 1 C x (e i) (fun _ => e i)) := by
    calc
      _ = _ := hc
      _ = _ := by
        simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.curryLeft_apply_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        ext j
        fin_cases j
        rfl
  have hdiv : Integral.DivergenceTheorem.divergenceG g (sharpOneForm g C) x =
      ∑ i, cov.alternating 1 C x (e i) (fun _ => e i) := by
    have ht := toFunction_codifferential_one g C x
    rw [hc'] at ht
    exact neg_injective ht.symm
  rw [hdiv, normalizedMetric_inner_exteriorDerivative g α β x e he,
    codifferential_apply_orthonormal g β e he, map_neg, map_sum, sub_neg_eq_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact alternating_contractionOneForm g cov
    (Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible g) α β x (e i) (e i)


open MeasureTheory Integral.Measure Integral.DivergenceTheorem

/-- All-degree adjointness for the actual Riemannian volume measure on a closed manifold. -/
theorem integral_normalizedMetric_exteriorDerivative_of_compact
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) :
    ∫ x, (normalizedMetric g (k + 1)).inner x (exteriorDerivative α x) (β x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, (normalizedMetric g k).inner x (α x) (codifferential g β x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hleft := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (contMDiff_normalizedMetric_inner g (exteriorDerivative α) β).continuous
    (show HasCompactSupport (fun x => (normalizedMetric g (k + 1)).inner x
      (exteriorDerivative α x) (β x)) from isClosed_closure.isCompact)
  have hright := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (contMDiff_normalizedMetric_inner g α (codifferential g β)).continuous
    (show HasCompactSupport (fun x => (normalizedMetric g k).inner x
      (α x) (codifferential g β x)) from isClosed_closure.isCompact)
  have hzero := integral_divergence_eq_zero_of_hasCompactSupport g
    (sharpOneForm g (contractionOneForm g α β)) isClosed_closure.isCompact
  have hfun := funext (divergence_contractionOneForm g α β)
  rw [hfun, integral_sub hleft hright] at hzero
  exact sub_eq_zero.mp hzero

end DifferentialGeometry.DifferentialForm
