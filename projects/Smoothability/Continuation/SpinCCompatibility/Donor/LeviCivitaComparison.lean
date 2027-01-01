import Continuation.SpinCCompatibility.Donor.LeviCivitaData

/-! # The literal donor Koszul producer equals current Levi-Civita on differentiable fields

No equality on nondifferentiable fields is asserted. The unchanged finite-basis
producer is compared by its actual metric dual and the current Koszul formula.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The current connection satisfies the donor's exact six-term Koszul convention. -/
theorem currentLeviCivita_inner_koszul (g : SmoothRiemannianMetric I M)
    (X Y Z : ∀ y, TangentSpace I y) (x : M)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    g.inner x (CovariantDerivative.leviCivitaConnection I M Y x (X x)) (Z x) =
      (1 / 2 : ℝ) * koszulScalar g X Y Z x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change g.inner x (CovariantDerivative.leviCivitaConnection I M Y x (X x)) (Z x) = _
  have h := CovariantDerivative.leviCivitaConnection_apply_inner I hX hY hZ
  change g.inner x (CovariantDerivative.leviCivitaConnection I M Y x (X x)) (Z x) =
    (mvfderiv I (fun y => g.inner y (Y y) (Z y)) x (X x) +
      mvfderiv I (fun y => g.inner y (Z y) (X y)) x (Y x) -
      mvfderiv I (fun y => g.inner y (X y) (Y y)) x (Z x) -
      g.inner x (Y x) (VectorField.mlieBracket I X Z x) -
      g.inner x (Z x) (VectorField.mlieBracket I Y X x) +
      g.inner x (X x) (VectorField.mlieBracket I Z Y x)) / 2 at h
  rw [VectorField.mlieBracket_swap_apply (V := X) (W := Z),
    VectorField.mlieBracket_swap_apply (V := Y) (W := X),
    VectorField.mlieBracket_swap_apply (V := Z) (W := Y)] at h
  simp only [map_neg] at h
  rw [h]
  unfold koszulScalar directionalDerivAlong
  ring

/-- The literal finite-basis covector evaluates to the intended Koszul scalar on that basis. -/
theorem koszulCovectorField_apply_basis (g : SmoothRiemannianMetric I M)
    (X Y : ∀ y, TangentSpace I y) (x : M)
    (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
    koszulCovectorField g X Y x ((Module.finBasis ℝ (TangentSpace I x)) i) =
      (1 / 2 : ℝ) * koszulScalar g X Y
        (tangentConstAt x ((Module.finBasis ℝ (TangentSpace I x)) i)) x := by
  classical
  simp [koszulCovectorField, Module.Basis.coord_apply, Finsupp.single_apply]

/-- Comparison of the literal metric-dual Koszul field with the current metric connection. -/
theorem koszulNablaField_eq_current (g : SmoothRiemannianMetric I M)
    (X Y : ∀ y, TangentSpace I y) (x : M)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    koszulNablaField g X Y x = CovariantDerivative.leviCivitaConnection I M Y x (X x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change koszulNablaField g X Y x = _
  apply metricFlatLinear_injective g x
  apply (Module.finBasis ℝ (TangentSpace I x)).ext
  intro i
  change g.inner x (koszulNablaField g X Y x) ((Module.finBasis ℝ (TangentSpace I x)) i) = _
  rw [koszulNablaField_inner_eq_covector, koszulCovectorField_apply_basis]
  have h := currentLeviCivita_inner_koszul g X Y
    (tangentConstAt x ((Module.finBasis ℝ (TangentSpace I x)) i)) x hX hY
    (mdifferentiableAt_tangentConstAt_self x _)
  rw [tangentConstAt_self] at h
  exact h.symm

/-- The unchanged finite-basis connection producer agrees on every differentiable field. -/
theorem leviCivitaConnectionAt_eq_current (g : SmoothRiemannianMetric I M)
    (Y : ∀ y, TangentSpace I y) (x : M) (hY : MDiffAt (T% Y) x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    leviCivitaConnectionAt g Y x = CovariantDerivative.leviCivitaConnection I M Y x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change leviCivitaConnectionAt g Y x = _
  apply ContinuousLinearMap.coe_injective
  apply (Module.finBasis ℝ (TangentSpace I x)).ext
  intro i
  change leviCivitaConnectionAt g Y x ((Module.finBasis ℝ (TangentSpace I x)) i) = _
  rw [leviCivitaConnectionAt_apply_basis,
    koszulNablaField_eq_current g _ Y x (mdifferentiableAt_tangentConstAt_self x _) hY,
    tangentConstAt_self]
  rfl

end DifferentialGeometry.Geometry.Connection
end
