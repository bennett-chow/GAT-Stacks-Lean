import Continuation.SignatureInducedConnection.All
import Continuation.SignatureWeitzenbock.All

/-! Consumers of the original induced connection, beyond constructor or forwarding checks. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection IndexTheory
open scoped Manifold ContDiff BigOperators
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (n : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (cov.alternating n) ∞ :=
  inferInstance

example {n : ℕ} (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (hmc : IsMetricCompatible cov g)
    (o : ManifoldOrientation I M n) (x : M) :
    cov.alternating n (fun y => metricVolumeForm g o y) x = 0 := by
  ext X v
  rw [← totalNabla0SFun_toMultilinearSection_apply,
    metricVolumeForm_totalNabla_eq_zero_of_metricCompatible cov g hmc o x]
  rfl

example {n : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (x : M) :
    (LeviCivita g).alternating n (fun y => metricVolumeForm g o y) x = 0 := by
  ext X v
  rw [← totalNabla0SFun_toMultilinearSection_apply,
    metricVolumeForm_totalNabla_eq_zero]
  rfl

example [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    metricCodifferentialTwoForm g o α x ![v] =
      -∑ i, (LeviCivita g).alternating 2 (fun y => α y) x (b i) ![b i, v] := by
  rw [metricCodifferentialTwoForm_apply_orthonormal g o α x b hb]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x (b i) ![b i, v]

end General

section Pullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, T2Space (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

example (φ : ∀ x, V x ≃ₗ[ℝ] V x)
    (hφ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) 1
      (fun p : TotalSpace F V => (⟨p.1, φ p.1 p.2⟩ : TotalSpace F V)))
    (hφinv : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) 1
      (fun p : TotalSpace F V => (⟨p.1, (φ p.1).symm p.2⟩ : TotalSpace F V)))
    (cov : CovariantDerivative I F V) :
    CovariantDerivative.pullbackFiberwiseLinearEquiv φ hφ
      (CovariantDerivative.pullbackFiberwiseLinearEquiv (fun x => (φ x).symm)
        hφinv cov) = cov ∧
    CovariantDerivative.pullbackFiberwiseLinearEquiv (fun x => (φ x).symm) hφinv
      (CovariantDerivative.pullbackFiberwiseLinearEquiv φ hφ cov) = cov := by
  constructor
  · exact CovariantDerivative.pullbackFiberwiseLinearEquiv_symm φ hφ hφinv cov
  · exact CovariantDerivative.pullbackFiberwiseLinearEquiv_symm
      (fun x => (φ x).symm) hφinv hφ cov

end Pullback

example (cov : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _))
    (x : ℝ) :
    let A := Tensor0SField.fromScalarField ∞ (fun t : ℝ => t) contMDiff_id
    cov.multilinear 0 (fun y => A y) x 1 Fin.elim0 = 1 := by
  let T : ∀ y : ℝ, Bundle.continuousMultilinearMap ℝ 0 ℝ (TangentSpace 𝓘(ℝ)) y :=
    fun y => Tensor0SField.fromScalarField ∞ (fun t : ℝ => t) contMDiff_id y
  change cov.multilinear 0 T x 1 Fin.elim0 = 1
  rw [CovariantDerivative.multilinear_apply_zero]
  change mvfderiv (I := 𝓘(ℝ)) (fun t : ℝ => t) x 1 = 1
  simp [mvfderiv_eq_fderiv]
  rfl
