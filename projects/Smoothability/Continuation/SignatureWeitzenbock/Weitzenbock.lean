import Continuation.SignatureWeitzenbock.Expansion
/-! Differential Weitzenbock identity on the original smooth two-form operators. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem laplacian_curvatureAction
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    metricHodgeLaplacianTwoForm g o α x ![u, v] =
      -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x ![u, v]) +
      ∑ k, (curvatureAction0SAt (metricRm13 g) (α x).toContinuousMultilinearMap
        (b k) u ![b k, v] -
        curvatureAction0SAt (metricRm13 g) (α x).toContinuousMultilinearMap
          (b k) v ![b k, u]) := by
  rw [metricHodgeLaplacianTwoForm_covariant_expansion g o α x b hON]
  have ht := metricTraceFirstTwoField_apply_orthonormal g x
    (metricNabla0S g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))) b hON ![u, v]
  change roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _)) α) x ![u, v] = _ at ht
  rw [ht]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg₂ (· - ·)
    (metricNabla0S_commutator g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x (b k) u ![b k, v])
    (metricNabla0S_commutator g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x (b k) v ![b k, u])

/-- The differential Weitzenböck identity for the actual Hodge Laplacian on
smooth two-forms: its tensor image is the negative rough Laplacian plus the
canonically constructed curvature potential. -/
theorem metricHodgeLaplacianTwoForm_weitzenbock
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeLaplacianTwoForm g o α) =
      Add.add (α := Tensor0SField (I := I) (M := M) (n := ∞) 2)
        (-roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α))
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) (smoothTwoFormCurvaturePotential g α)) := by
  apply DFunLike.ext _ _
  intro x
  obtain ⟨b, hON, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro slots
  have hslots : (fun i : Fin 2 => b (slots i)) = ![b (slots 0), b (slots 1)] := by
    funext i
    fin_cases i <;> rfl
  change metricHodgeLaplacianTwoForm g o α x (fun i => b (slots i)) =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection
      (IB := I) (F := E) (E := (TangentSpace I : M → Type _)) α) x
        (fun i => b (slots i))) +
      smoothTwoFormCurvaturePotential g α x (fun i => b (slots i))
  rw [hslots]
  change metricHodgeLaplacianTwoForm g o α x ![b (slots 0), b (slots 1)] =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x ![b (slots 0), b (slots 1)]) +
      smoothTwoFormCurvaturePotential g α x ![b (slots 0), b (slots 1)]
  rw [smoothTwoFormCurvaturePotential_apply,
    metricTwoFormCurvaturePotential_apply_basis g x b hON (α x) (slots 0) (slots 1)]
  exact laplacian_curvatureAction g o α x b hON (b (slots 0)) (b (slots 1))

end IndexTheory
