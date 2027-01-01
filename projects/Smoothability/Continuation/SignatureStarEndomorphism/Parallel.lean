import Continuation.SignatureInducedConnection.All
import Continuation.SignatureHodgeParallel.All

/-! Original Hodge parallelism for the original induced alternating connection. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem totalNabla_form_apply {k : ℕ}
    (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M k) (x : M) (X : TangentSpace I x)
    (v : Fin k → TangentSpace I x) :
    totalNabla0SFun k (LeviCivita g) (AlternatingSection.toMultilinearSection α) x
      (Fin.cons X v) = (LeviCivita g).alternating k (fun y => α y) x X v :=
  totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x X v

/-- The original metric Hodge star is parallel for the actual induced Levi-Civita connection. -/
theorem metricHodgeStarTwoForm_covariantDerivative
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) (X : TangentSpace I x) :
    let D := (LeviCivita g).alternating 2
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    D (fun y => metricHodgeStarTwoForm g o α y) x X =
      exteriorPower.musicalEquiv 2
        (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
          (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 2).symm
            (D (fun y => α y) x X))) := by
  let D := (LeviCivita g).alternating 2
  let : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x (D (fun y => α y) x X)
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hs := metricHodgeStarTwoForm_apply g o β x
  rw [hβ] at hs
  change D (fun y => metricHodgeStarTwoForm g o α y) x X = _
  erw [← hs]
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [metricHodgeStarTwoForm_apply_orthonormal g o β x b hb, hβ]
  have hd := metricHodgeStarTwoForm_totalNabla_apply_orthonormal g o α x b hb X v
  rw [totalNabla_form_apply] at hd
  simp_rw [totalNabla_form_apply] at hd
  exact hd


/-- The original metric Hodge star is parallel for the actual induced Levi-Civita connection. -/
theorem metricHodgeStarOneForm_covariantDerivative
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M) (X : TangentSpace I x) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    (LeviCivita g).alternating 3 (fun y => metricHodgeStarOneForm g o α y) x X =
      exteriorPower.musicalEquiv 3
        (exteriorPower.hodgeStar (k := 1) (l := 3) (tangentFlatLinear g x)
          (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 1).symm
            ((LeviCivita g).alternating 1 (fun y => α y) x X))) := by
  let : FiniteDimensional ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 1]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x ((LeviCivita g).alternating 1 (fun y => α y) x X)
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hs := metricHodgeStarOneForm_apply g o β x
  rw [hβ] at hs
  change (LeviCivita g).alternating 3 (fun y => metricHodgeStarOneForm g o α y) x X = _
  erw [← hs]
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [metricHodgeStarOneForm_apply_orthonormal g o β x b hb, hβ]
  have hd := metricHodgeStarOneForm_totalNabla_apply_orthonormal g o α x b hb X v
  rw [totalNabla_form_apply] at hd
  simp_rw [totalNabla_form_apply] at hd
  exact hd


/-- The original metric Hodge star is parallel for the actual induced Levi-Civita connection. -/
theorem metricHodgeStarThreeForm_covariantDerivative
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M) (X : TangentSpace I x) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    (LeviCivita g).alternating 1 (fun y => metricHodgeStarThreeForm g o α y) x X =
      exteriorPower.musicalEquiv 1
        (exteriorPower.hodgeStar (k := 3) (l := 1) (tangentFlatLinear g x)
          (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 3).symm
            ((LeviCivita g).alternating 3 (fun y => α y) x X))) := by
  let : FiniteDimensional ℝ (E [⋀^Fin 3]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 3)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 3]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 3]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x ((LeviCivita g).alternating 3 (fun y => α y) x X)
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hs := metricHodgeStarThreeForm_apply g o β x
  rw [hβ] at hs
  change (LeviCivita g).alternating 1 (fun y => metricHodgeStarThreeForm g o α y) x X = _
  erw [← hs]
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [metricHodgeStarThreeForm_apply_orthonormal g o β x b hb, hβ]
  have hd := metricHodgeStarThreeForm_totalNabla_apply_orthonormal g o α x b hb X v
  rw [totalNabla_form_apply] at hd
  simp_rw [totalNabla_form_apply] at hd
  exact hd


end IndexTheory
