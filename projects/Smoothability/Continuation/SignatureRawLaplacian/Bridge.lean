import Continuation.SignatureRawLaplacian.AlternatingLaplacian
import Continuation.SignatureWeitzenbock.All

/-! The original Hodge Laplacian equals minus the original heat generator, including powers. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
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

private local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
  ⟨metricCov_smooth g isOpen_univ⟩

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem form_add_apply {k : ℕ} (α β : DifferentialForm I M k) (x : M) :
    (α + β) x = α x + β x := rfl
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem form_smul_apply {k : ℕ} (c : ℝ) (α : DifferentialForm I M k) (x : M) :
    (c • α) x = c • α x := rfl

private theorem neg_neg_one_pow_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (j : ℕ) (T : V) : -((-1 : ℝ) ^ j • T) = (-1 : ℝ) ^ (j + 1) • T := by
  rw [pow_succ, mul_neg_one, neg_smul]

private theorem shifted_sq_expand {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℝ) (A B w : V) :
    (-1 : ℝ) ^ 2 • A + c • -B + c • (-B + c • w) = A - (2 * c) • B + c ^ 2 • w := by
  module

/-- **Pointwise Weitzenböck bridge.** The Hodge Laplacian of a smooth two-form is, at
every point, minus the bundle connection Laplacian of the alternating Levi-Civita
connection plus the curvature potential. -/
theorem metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) :
    metricHodgeLaplacianTwoForm g o α x =
      -(rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x -
        metricTwoFormCurvaturePotential g x (α x)) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hw := congrArg (fun T : Tensor0SField ∞ 2 (I := I) (M := M) => T x v)
    (metricHodgeLaplacianTwoForm_weitzenbock g o α)
  change metricHodgeLaplacianTwoForm g o α x v =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection α) x v) +
        metricTwoFormCurvaturePotential g x (α x) v at hw
  have hr := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ => T v)
    (rawBundleConnLap_multilinear_eq_roughLap0SField g
      (AlternatingSection.toMultilinearSection α) x)
  have hc := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ => T v)
    (rawBundleConnLap_alternating_toContinuousMultilinearMap g (LeviCivita g) 2 α x)
  change rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x v =
    rawBundleConnLap g ((LeviCivita g).multilinear 2)
      (fun y => (α y).toContinuousMultilinearMap) x v at hc
  change rawBundleConnLap g ((LeviCivita g).multilinear 2)
      (fun y => (α y).toContinuousMultilinearMap) x v =
    roughLap0SField g (AlternatingSection.toMultilinearSection α) x v at hr
  change _ = -(rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x v -
    metricTwoFormCurvaturePotential g x (α x) v)
  rw [hw, hc, hr]
  ring

/-- The pointwise heat operator `rawBundleConnLap - K` applied to the raw section of a
smooth two-form is minus the Hodge Laplacian of that form. -/
theorem rawBundleConnLap_sub_potential_eq_neg_metricHodgeLaplacianTwoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) :
    rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x -
        metricTwoFormCurvaturePotential g x (α x) =
      -(metricHodgeLaplacianTwoForm g o α x) := by
  rw [metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub, neg_neg]

/-- **Iterates, function form.** The raw section of a power of the shifted Hodge
Laplacian `Δ + c` on a smooth two-form is the corresponding iterate of the shifted
pointwise operator `σ ↦ c σ - (rawBundleConnLap σ - K σ)` on its raw section. -/
theorem metricHodgeLaplacianTwoForm_add_smul_pow_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (c : ℝ) (j : ℕ)
    (α : DifferentialForm I M 2) :
    (fun x => (((metricHodgeLaplacianTwoForm g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) α) x) =
      ((fun σ y => c • σ y -
        (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y)))^[j]) (fun y => α y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext x
    rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, form_add_apply, form_smul_apply,
      metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub, neg_add_eq_sub]

/-- **Iterates.** Powers of the shifted Hodge Laplacian `Δ + c` on smooth two-forms are,
pointwise, the iterates of the shifted pointwise operator
`σ ↦ c σ - (rawBundleConnLap σ - K σ)` used by the heat-parametrix development. -/
theorem metricHodgeLaplacianTwoForm_add_smul_pow_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (c : ℝ) (j : ℕ)
    (α : DifferentialForm I M 2) (x : M) :
    (((metricHodgeLaplacianTwoForm g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) α) x =
      ((fun σ y => c • σ y -
        (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y)))^[j]) (fun y => α y) x :=
  congrFun (metricHodgeLaplacianTwoForm_add_smul_pow_coe g o c j α) x

/-- **Iterates without shift, function form.** Iterating the pointwise heat operator
`rawBundleConnLap - K` on the raw section of a smooth two-form gives the raw section of
`(-1)^j` times the corresponding power of the Hodge Laplacian. -/
theorem iterate_rawBundleConnLap_sub_potential_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (j : ℕ)
    (α : DifferentialForm I M 2) :
    ((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
        metricTwoFormCurvaturePotential g y (σ y))^[j]) (fun y => α y) =
      fun x => ((-1 : ℝ) ^ j • (metricHodgeLaplacianTwoForm g o ^ j) α) x := by
  induction j with
  | zero =>
    funext x
    simp only [pow_zero, one_smul, Module.End.one_apply, Function.iterate_zero, id_eq]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    refine (rawBundleConnLap_sub_potential_eq_neg_metricHodgeLaplacianTwoForm g o _ x).trans ?_
    rw [map_smul, pow_succ' (metricHodgeLaplacianTwoForm g o) j, Module.End.mul_apply,
      form_smul_apply, form_smul_apply]
    exact neg_neg_one_pow_smul j _

/-- **Iterates without shift.** Powers of the Hodge Laplacian on smooth two-forms are,
pointwise, `(-1)^j` times the iterates of the pointwise heat operator
`rawBundleConnLap - K`. -/
theorem metricHodgeLaplacianTwoForm_pow_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (j : ℕ)
    (α : DifferentialForm I M 2) (x : M) :
    ((metricHodgeLaplacianTwoForm g o ^ j) α) x =
      (-1 : ℝ) ^ j • ((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
        metricTwoFormCurvaturePotential g y (σ y))^[j]) (fun y => α y) x := by
  have h := congrFun (iterate_rawBundleConnLap_sub_potential_coe g o j α) x
  have hs : (-1 : ℝ) ^ j • ((-1 : ℝ) ^ j • (metricHodgeLaplacianTwoForm g o ^ j) α) =
      (metricHodgeLaplacianTwoForm g o ^ j) α := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [h]
  exact (congrArg (fun β : DifferentialForm I M 2 => β x) hs).symm

/-- **Second power of the shifted Hodge Laplacian.** Pointwise expansion of
`(Δ + c)²` on a smooth two-form in the iterates of the pointwise heat operator
`L = rawBundleConnLap - K`: it is `L² α - 2c L α + c² α`. -/
theorem metricHodgeLaplacianTwoForm_add_smul_sq_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (c : ℝ)
    (α : DifferentialForm I M 2) (x : M) :
    (((metricHodgeLaplacianTwoForm g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α) x =
      ((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[2]) (fun y => α y) x -
        (2 * c) • (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x -
          metricTwoFormCurvaturePotential g x (α x)) +
        c ^ 2 • α x := by
  have h2 := metricHodgeLaplacianTwoForm_pow_apply g o 2 α x
  have h1 := metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub g o α x
  rw [pow_two (metricHodgeLaplacianTwoForm g o), Module.End.mul_apply] at h2
  have hΛ : (((metricHodgeLaplacianTwoForm g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α) x =
      metricHodgeLaplacianTwoForm g o (metricHodgeLaplacianTwoForm g o α) x +
        c • metricHodgeLaplacianTwoForm g o α x +
        c • (metricHodgeLaplacianTwoForm g o α x + c • α x) := by
    simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, form_add_apply,
      form_smul_apply]
  rw [hΛ, h2, h1]
  exact shifted_sq_expand c _ _ _

end IndexTheory
