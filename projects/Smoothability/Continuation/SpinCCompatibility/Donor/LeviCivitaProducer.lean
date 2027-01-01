import Continuation.SpinCCompatibility.Donor.LeviCivitaComparison

/-! # Faithful donor Levi-Civita producer with current-pin proof closure

The original finite-basis `toFun` is retained. Only its covariant-derivative
law proofs use the comparison with current Mathlib on differentiable sections.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The literal donor finite-basis Koszul connection, with its laws proved at current pins. -/
def leviCivitaConnectionOfMetric
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun := fun Y x => leviCivitaConnectionAt (I := I) g Y x
  isCovariantDerivativeOnUniv := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    constructor
    · intro Y Y' x hY hY' _
      rw [leviCivitaConnectionAt_eq_current g (Y + Y') x
        (mdifferentiableAt_add_section hY hY'),
        leviCivitaConnectionAt_eq_current g Y x hY,
        leviCivitaConnectionAt_eq_current g Y' x hY']
      exact (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hY hY'
    · intro Y f x hY hf _
      rw [leviCivitaConnectionAt_eq_current g (f • Y) x (hf.smul_section hY),
        leviCivitaConnectionAt_eq_current g Y x hY]
      exact (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hY hf

@[simp] theorem leviCivitaConnectionOfMetric_apply
    (g : SmoothRiemannianMetric I M) (Y : ∀ y, TangentSpace I y) (x : M) :
    leviCivitaConnectionOfMetric (I := I) g Y x =
      leviCivitaConnectionAt (I := I) g Y x := rfl

/-- The donor's public connection is its unchanged metric Koszul producer. -/
def LeviCivita (g : SmoothRiemannianMetric I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  leviCivitaConnectionOfMetric (I := I) g

theorem LeviCivita_eq_leviCivitaConnectionOfMetric (g : SmoothRiemannianMetric I M) :
    LeviCivita (I := I) g = leviCivitaConnectionOfMetric (I := I) g := rfl

/-- The exact donor public producer agrees on differentiable fields for the same metric. -/
theorem LeviCivita_eq_current_on_differentiable (g : SmoothRiemannianMetric I M)
    (Y : ∀ y, TangentSpace I y) (x : M) (hY : MDiffAt (T% Y) x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    LeviCivita g Y x = CovariantDerivative.leviCivitaConnection I M Y x :=
  leviCivitaConnectionAt_eq_current g Y x hY

end DifferentialGeometry.Geometry.Connection
end
