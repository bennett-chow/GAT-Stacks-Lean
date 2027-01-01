import Continuation.SignatureCovariantCommutator.Commutator

/-! The actual original Levi-Civita tensor derivative satisfies Ricci commutation. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace DifferentialGeometry.Geometry.Connection

/-- The original finite-basis metric connection is torsion-free. -/
theorem LeviCivita_torsion_eq_zero (g : SmoothRiemannianMetric I M) :
    (LeviCivita (I := I) g).torsion = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply (LeviCivita g).torsion_eq_zero_iff.mpr
  intro X Y x hX hY
  rw [LeviCivita_eq_current_on_differentiable g Y x hY,
    LeviCivita_eq_current_on_differentiable g X x hX]
  exact ((_root_.CovariantDerivative.leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (_root_.CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)) hX hY

end DifferentialGeometry.Geometry.Connection

namespace IndexTheory

/-- The commutator of the actual iterated Levi-Civita derivative is the
original curvature action on covariant tensors, in every rank including zero. -/
theorem metricNabla0S_commutator [T2Space M] {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (X Y : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    metricNabla0S g (metricNabla0S g A) x (Fin.cons X (Fin.cons Y v)) -
      metricNabla0S g (metricNabla0S g A) x (Fin.cons Y (Fin.cons X v)) =
      curvatureAction0SAt (metricRm13 g) (A x) X Y v := by
  have h := totalNabla0S_commutator_with_torsion (metricCov g) (metricCov_smooth g) A x X Y v
  change metricNabla0S g (metricNabla0S g A) x (Fin.cons X (Fin.cons Y v)) -
      metricNabla0S g (metricNabla0S g A) x (Fin.cons Y (Fin.cons X v)) =
      curvatureAction0SAt (metricRm13 g) (A x) X Y v -
        metricNabla0S g A x (Fin.cons ((metricCov g).torsion x X Y) v) at h
  have ht : (metricCov g).torsion x X Y = 0 := by
    have ht' : (metricCov g).torsion = 0 :=
      DifferentialGeometry.Geometry.Connection.LeviCivita_torsion_eq_zero g
    simpa using congrArg (fun T => T x X Y) ht'
  have hz : metricNabla0S g A x (Fin.cons (0 : TangentSpace I x) v) = 0 :=
    (metricNabla0S g A x).map_coord_zero (0 : Fin (s + 1)) rfl
  simpa only [ht, hz, sub_zero] using h

end IndexTheory
