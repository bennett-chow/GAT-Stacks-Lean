import Continuation.SignatureTensorFields.All
import Continuation.SignatureMetricHodge.MetricComparison

/-! Original tensor-section consumers, inverse composites and nonzero degree-zero multiplication. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle IndexTheory
open scoped Manifold ContDiff

section General
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (n : WithTop ℕ∞) [IsManifold I 1 M] [IsManifold I (n + 1) M]

example (f : M → 𝕜) (hf : ContMDiff I 𝓘(𝕜) n f) :
    Tensor0SField.toScalarField n (Tensor0SField.fromScalarField n f hf) = f :=
  Tensor0SField.toScalarField_fromScalarField n f hf

example (A : Tensor0SField (I := I) (M := M) n 0) :
    Tensor0SField.fromScalarField n (Tensor0SField.toScalarField n A)
      (Tensor0SField.toScalarField_contMDiff n inferInstance A) = A :=
  Tensor0SField.fromScalarField_toScalarField n A

example {s t : ℕ} (e : Fin s ≃ Fin t) (A : Tensor0SField (I := I) (M := M) n s) :
    Tensor0SField.domDomCongr n e.symm (Tensor0SField.domDomCongr n e A) = A :=
  Tensor0SField.domDomCongr_symm_apply n e A

example {s t : ℕ} (e : Fin s ≃ Fin t) (A : Tensor0SField (I := I) (M := M) n t) :
    Tensor0SField.domDomCongr n e (Tensor0SField.domDomCongr n e.symm A) = A :=
  Tensor0SField.domDomCongr_apply_symm n e A

example (f h : M → 𝕜) (hf : ContMDiff I 𝓘(𝕜) n f) (hh : ContMDiff I 𝓘(𝕜) n h)
    (x : M) (v : Fin 0 → TangentSpace I x) :
    tensor0SFieldProduct n (Tensor0SField.fromScalarField n f hf)
      (Tensor0SField.fromScalarField n h hh) x v = f x * h x := by
  rw [tensor0SFieldProduct_apply, Tensor0SSpace.product_apply,
    Tensor0SField.fromScalarField_apply, Tensor0SField.fromScalarField_apply]
end General

section Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (A B : Tensor0SField (I := I) (M := M) ∞ 2) (x : M)
    (hA : ∀ u v, A x ![u, v] = A x ![v, u])
    (hB : ∀ u v, B x ![u, v] = B x ![v, u]) :
    kulkarniNomizuField A B x ∈
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureTensorSubmodule (I := I) x :=
  kulkarniNomizuField_mem_algebraicCurvatureTensorSubmodule A B x hA hB

example (A B : Tensor0SField (I := I) (M := M) ∞ 2) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel 4 ℝ E) x (kulkarniNomizuField A B x)) :=
  (kulkarniNomizuField A B).contMDiff

example (g : SmoothRiemannianMetric I M) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm

example (x : M) :
    tensor0SFieldProduct (I := I) ∞
      (Tensor0SField.fromScalarField ∞ (fun _ : M => (2 : ℝ)) contMDiff_const)
      (Tensor0SField.fromScalarField ∞ (fun _ : M => (3 : ℝ)) contMDiff_const) x Fin.elim0 = 6 := by
  rw [tensor0SFieldProduct_apply, Tensor0SSpace.product_apply,
    Tensor0SField.fromScalarField_apply, Tensor0SField.fromScalarField_apply]
  norm_num
end Real
