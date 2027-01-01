import Continuation.SignatureHodgeParallel.All

/-! External consumers of original metric volume and native Hodge parallelism. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection IndexTheory
open scoped Manifold ContDiff BigOperators
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 0) (x : M) :
    (metricVolumeFormAt g o x Fin.elim0) ^ 2 = 1 := by
  rw [metricVolumeFormAt_sq]
  exact Matrix.det_isEmpty

example {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    metricVolumeFormAt g o x b ≠ 0 :=
  (metricVolumeFormAt_ne_zero_iff_linearIndependent g o x b).mpr b.linearIndependent

variable [T2Space M]

example {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (x : M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmc : IsMetricCompatible cov g) :
    totalNabla0SFun n cov
      (AlternatingSection.toMultilinearSection (metricVolumeForm g o)) x = 0 :=
  metricVolumeForm_totalNabla_eq_zero_of_metricCompatible cov g hmc o x

example {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (x : M) (X : TangentSpace I x) (v : Fin n → TangentSpace I x) :
    totalNabla0SFun n (LeviCivita g)
      (AlternatingSection.toMultilinearSection (metricVolumeForm g o)) x (Fin.cons X v) = 0 := by
  rw [metricVolumeForm_totalNabla_eq_zero]
  rfl

example {n : ℕ} (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M n) (x : M) (X : TangentSpace I x)
    (v : Fin n → TangentSpace I x) :
    ContinuousMultilinearMap.normalizedAlternatizationCLM
      ((totalNabla0SFun n cov (AlternatingSection.toMultilinearSection α) x).curryLeft X) v =
      totalNabla0SFun n cov (AlternatingSection.toMultilinearSection α) x (Fin.cons X v) :=
  congrArg (fun L => L v) (totalNabla0SFun_form_normalizedAlternatization cov α x X)

example
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) (X : TangentSpace I x) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    (totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (metricHodgeStarTwoForm g o α)) x).curryLeft X =
      (exteriorPower.musicalEquiv 2
        (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
          (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 2).symm
            (ContinuousMultilinearMap.normalizedAlternatizationCLM
              ((totalNabla0SFun 2 (LeviCivita g)
                (AlternatingSection.toMultilinearSection α) x).curryLeft
                  X))))).toContinuousMultilinearMap :=
  metricHodgeStarTwoForm_totalNabla g o α x X

example
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M) (X : TangentSpace I x) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    (totalNabla0SFun 3 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (metricHodgeStarOneForm g o α)) x).curryLeft X =
      (exteriorPower.musicalEquiv 3
        (exteriorPower.hodgeStar (k := 1) (l := 3) (tangentFlatLinear g x)
          (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 1).symm
            (ContinuousMultilinearMap.normalizedAlternatizationCLM
              ((totalNabla0SFun 1 (LeviCivita g)
                (AlternatingSection.toMultilinearSection α) x).curryLeft
                  X))))).toContinuousMultilinearMap :=
  metricHodgeStarOneForm_totalNabla g o α x X

example
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M) (X : TangentSpace I x) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    (totalNabla0SFun 1 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (metricHodgeStarThreeForm g o α)) x).curryLeft X =
      (exteriorPower.musicalEquiv 1
        (exteriorPower.hodgeStar (k := 3) (l := 1) (tangentFlatLinear g x)
          (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 3).symm
            (ContinuousMultilinearMap.normalizedAlternatizationCLM
              ((totalNabla0SFun 3 (LeviCivita g)
                (AlternatingSection.toMultilinearSection α) x).curryLeft
                  X))))).toContinuousMultilinearMap :=
  metricHodgeStarThreeForm_totalNabla g o α x X

end General

private theorem scalar_deriv
    (cov : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _))
    (x : ℝ) (v : Fin 0 → TangentSpace 𝓘(ℝ) x) :
    totalNabla0SFun 0 cov
      (Tensor0SField.fromScalarField ∞ (fun t : ℝ => t) contMDiff_id) x (Fin.cons 1 v) = 1 := by
  have h := totalNabla0SFun_apply_differentiable_slots 0 cov
    (Tensor0SField.fromScalarField ∞ (fun t : ℝ => t) contMDiff_id)
    (fun (a : Fin 0) (_ : ℝ) => Fin.elim0 a) (fun a => Fin.elim0 a)
    (show TangentSpace 𝓘(ℝ) x from 1)
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    Tensor0SField.fromScalarField_apply, mvfderiv_eq_fderiv] at h
  change totalNabla0SFun 0 cov
    (Tensor0SField.fromScalarField ∞ (fun t : ℝ => t) contMDiff_id) x
      (Fin.cons 1 Fin.elim0) = fderiv ℝ (fun t : ℝ => t) x 1 at h
  rw [fderiv_fun_id] at h
  rw [hv]
  exact h

example (cov : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)) :
    let A := Tensor0SField.fromScalarField ∞ (fun t : ℝ => t) contMDiff_id
    totalNabla0SFun 0 cov (tensor0SFieldProduct ∞ A A) 1
      (Fin.cons 1 Fin.elim0) = 2 := by
  let A := Tensor0SField.fromScalarField ∞ (fun t : ℝ => t) contMDiff_id
  have h := totalNabla0SFun_product_apply (s := 0) (q := 0) cov A A 1 1 Fin.elim0
  norm_num only [A, scalar_deriv, Tensor0SField.fromScalarField_apply, one_mul] at h
  exact h
