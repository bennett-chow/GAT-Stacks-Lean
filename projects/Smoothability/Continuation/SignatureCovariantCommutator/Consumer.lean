import Continuation.SignatureCovariantCommutator.All

/-! Original-operator consumers for ranks zero, one and two, including torsion. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) : (metricCov g).torsion = 0 :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_torsion_eq_zero g

private theorem cons_two {F : Type*} (u v : F) :
    Fin.cons u (Fin.cons v Fin.elim0) = ![u, v] := by
  funext a
  fin_cases a <;> rfl

private theorem cons_three {F : Type*} (u v w : F) :
    Fin.cons u (Fin.cons v (fun _ : Fin 1 => w)) = ![u, v, w] := by
  funext a
  fin_cases a <;> rfl

variable [T2Space M]

example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (A : Tensor0SField ∞ 0 (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    let B := totalNabla0S 0 cov A (totalNabla0S_regularity 0 cov hcov A)
    totalNabla0SFun 1 cov B x ![X, Y] - totalNabla0SFun 1 cov B x ![Y, X] =
      -B x (Fin.cons (cov.torsion x X Y) Fin.elim0) := by
  have h := totalNabla0S_commutator_with_torsion cov hcov A x X Y Fin.elim0
  simpa only [curvatureAction0SAt, Finset.univ_eq_empty, Finset.sum_empty,
    neg_zero, zero_sub, cons_two] using h

example (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (X Y : TangentSpace I x) :
    let A := Tensor0SField.fromScalarField ∞ f hf
    metricNabla0S g (metricNabla0S g A) x ![X, Y] =
      metricNabla0S g (metricNabla0S g A) x ![Y, X] := by
  have h := IndexTheory.metricNabla0S_commutator g
    (Tensor0SField.fromScalarField ∞ f hf) x X Y Fin.elim0
  simpa only [curvatureAction0SAt, Finset.univ_eq_empty, Finset.sum_empty,
    neg_zero, sub_eq_zero, cons_two] using h

example (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField ∞ 1 (I := I) (M := M))
    (x : M) (X Y Z : TangentSpace I x) :
    let : _root_.CovariantDerivative.ContMDiffCovariantDerivative (metricCov g) ∞ :=
      ⟨metricCov_smooth g isOpen_univ⟩
    metricNabla0S g (metricNabla0S g A) x ![X, Y, Z] -
      metricNabla0S g (metricNabla0S g A) x ![Y, X, Z] =
      -A x (fun _ => (metricCov g).curvatureTensor x X Y Z) := by
  let : _root_.CovariantDerivative.ContMDiffCovariantDerivative (metricCov g) ∞ :=
    ⟨metricCov_smooth g isOpen_univ⟩
  have h := IndexTheory.metricNabla0S_commutator g A x X Y (fun _ => Z)
  have hR := curvatureAction0SAt_rm13Section (metricCov g) (metricCov_smooth g)
    (A x) X Y (fun _ => Z)
  change curvatureAction0SAt (metricRm13 g) (A x) X Y (fun _ => Z) = _ at hR
  rw [hR] at h
  simp only [Fin.sum_univ_one] at h
  have hv : Function.update (fun _ : Fin 1 => Z) 0
      ((metricCov g).curvatureTensor x X Y Z) =
      (fun _ : Fin 1 => (metricCov g).curvatureTensor x X Y Z) := by
    funext a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    exact Function.update_self 0 _ _
  rw [hv] at h
  simpa only [cons_three] using h

example (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    let D := metricNabla0S g (metricNabla0S g (AlternatingSection.toMultilinearSection α))
    IndexTheory.smoothTwoFormCurvaturePotential g α x ![b 0, b 1] =
      ∑ k, ((D x ![b k, b 0, b k, b 1] - D x ![b 0, b k, b k, b 1]) -
        (D x ![b k, b 1, b k, b 0] - D x ![b 1, b k, b k, b 0])) :=
  IndexTheory.smoothTwoFormCurvaturePotential_eq_commutator_trace g α x b hON 0 1
