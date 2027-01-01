import Continuation.SignatureHodgeParallel.OddFormsParallel
import Continuation.SignatureHodgeParallel.FormAlternation

/-! Intrinsic Hodge-star parallelism for the unchanged original total tensor derivative. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- The original smooth two-form Hodge operator is parallel. Normalized alternation
only gives an alternating type to the unchanged derivative, as proved by its identity law. -/
theorem metricHodgeStarTwoForm_totalNabla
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
                  X))))).toContinuousMultilinearMap := by
  let A : Tensor0SField ∞ 2 (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection α
  let D : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousMultilinearMap.normalizedAlternatizationCLM
      ((totalNabla0SFun 2 (LeviCivita g) A x).curryLeft X)
  let : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x D
  have hβv (v : Fin 2 → TangentSpace I x) :
      β x v = totalNabla0SFun 2 (LeviCivita g) A x (Fin.cons X v) := by
    rw [hβ]
    exact congrArg (fun L => L v)
      (totalNabla0SFun_form_normalizedAlternatization (LeviCivita g) α x X)
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hs := metricHodgeStarTwoForm_apply g o β x
  rw [hβ] at hs
  change (totalNabla0SFun 2 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (metricHodgeStarTwoForm g o α)) x).curryLeft X =
    (exteriorPower.musicalEquiv 2
      (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv 2).symm D))).toContinuousMultilinearMap
  rw [← hs]
  apply ContinuousMultilinearMap.ext
  intro v
  change totalNabla0SFun 2 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (metricHodgeStarTwoForm g o α)) x
      (Fin.cons X v) = metricHodgeStarTwoForm g o β x v
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [metricHodgeStarTwoForm_totalNabla_apply_orthonormal g o α x b hb,
    metricHodgeStarTwoForm_apply_orthonormal g o β x b hb]
  simp only [hβv]
  rfl

/-- The original smooth one-form Hodge operator is parallel. Normalized alternation
only gives an alternating type to the unchanged derivative, as proved by its identity law. -/
theorem metricHodgeStarOneForm_totalNabla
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
                  X))))).toContinuousMultilinearMap := by
  let A : Tensor0SField ∞ 1 (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection α
  let D : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousMultilinearMap.normalizedAlternatizationCLM
      ((totalNabla0SFun 1 (LeviCivita g) A x).curryLeft X)
  let : FiniteDimensional ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 1]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x D
  have hβv (v : Fin 1 → TangentSpace I x) :
      β x v = totalNabla0SFun 1 (LeviCivita g) A x (Fin.cons X v) := by
    rw [hβ]
    exact congrArg (fun L => L v)
      (totalNabla0SFun_form_normalizedAlternatization (LeviCivita g) α x X)
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hs := metricHodgeStarOneForm_apply g o β x
  rw [hβ] at hs
  change (totalNabla0SFun 3 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (metricHodgeStarOneForm g o α)) x).curryLeft X =
    (exteriorPower.musicalEquiv 3
      (exteriorPower.hodgeStar (k := 1) (l := 3) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv 1).symm D))).toContinuousMultilinearMap
  rw [← hs]
  apply ContinuousMultilinearMap.ext
  intro v
  change totalNabla0SFun 3 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (metricHodgeStarOneForm g o α)) x
      (Fin.cons X v) = metricHodgeStarOneForm g o β x v
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [metricHodgeStarOneForm_totalNabla_apply_orthonormal g o α x b hb,
    metricHodgeStarOneForm_apply_orthonormal g o β x b hb]
  simp only [hβv]
  rfl

/-- The original smooth three-form Hodge operator is parallel. Normalized alternation
only gives an alternating type to the unchanged derivative, as proved by its identity law. -/
theorem metricHodgeStarThreeForm_totalNabla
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
                  X))))).toContinuousMultilinearMap := by
  let A : Tensor0SField ∞ 3 (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection α
  let D : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
    ContinuousMultilinearMap.normalizedAlternatizationCLM
      ((totalNabla0SFun 3 (LeviCivita g) A x).curryLeft X)
  let : FiniteDimensional ℝ (E [⋀^Fin 3]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 3)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 3]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 3]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x D
  have hβv (v : Fin 3 → TangentSpace I x) :
      β x v = totalNabla0SFun 3 (LeviCivita g) A x (Fin.cons X v) := by
    rw [hβ]
    exact congrArg (fun L => L v)
      (totalNabla0SFun_form_normalizedAlternatization (LeviCivita g) α x X)
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hs := metricHodgeStarThreeForm_apply g o β x
  rw [hβ] at hs
  change (totalNabla0SFun 1 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (metricHodgeStarThreeForm g o α)) x).curryLeft X =
    (exteriorPower.musicalEquiv 1
      (exteriorPower.hodgeStar (k := 3) (l := 1) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv 3).symm D))).toContinuousMultilinearMap
  rw [← hs]
  apply ContinuousMultilinearMap.ext
  intro v
  change totalNabla0SFun 1 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (metricHodgeStarThreeForm g o α)) x
      (Fin.cons X v) = metricHodgeStarThreeForm g o β x v
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [metricHodgeStarThreeForm_totalNabla_apply_orthonormal g o α x b hb,
    metricHodgeStarThreeForm_apply_orthonormal g o β x b hb]
  simp only [hβv]
  rfl

end IndexTheory
