import IndexTheory.Integration.ClosedStokes
import DifferentialGeometry.Tensor.Exterior.Leibniz

/-! # The signed integration-by-parts identity for the actual exterior product -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff DifferentialForm
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private theorem integralTopForm_reindex {p q : ℕ} (h : p=q)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M q)
    (α : DifferentialForm I M p) :
    integralTopForm g o (DifferentialForm.reindex (finCongr h) α) =
      integralTopForm g (h.symm ▸ o) α := by
  subst q
  simp

/-- Stokes gives the degree sign for integration by parts. Every transport is
only a change of the natural-number degree, rather than a slot permutation. -/
theorem integralTopForm_exteriorDerivative_wedge [I.Boundaryless] {k l : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (k+(l+1)))
    (α : DifferentialForm I M k) (β : DifferentialForm I M l) :
    integralTopForm g o
      (DifferentialForm.reindex (Fin.finAddFlipAssoc (m:=k) (p:=1) (n:=l))
        (DifferentialForm.wedge (DifferentialForm.exteriorDerivative α) β)) =
      (-1:ℝ)^(k+1) * integralTopForm g o
        (DifferentialForm.wedge α (DifferentialForm.exteriorDerivative β)) := by
  have hs : integralTopForm g o
      (DifferentialForm.reindex (finCongr (Nat.add_assoc k l 1))
        (DifferentialForm.exteriorDerivative (DifferentialForm.wedge α β))) = 0 := by
    rw [integralTopForm_reindex]
    exact integralTopForm_exteriorDerivative_eq_zero g _ _
  rw [DifferentialForm.exteriorDerivative_wedge,
    integralTopForm_add_of_compactSpace, integralTopForm_smul] at hs
  rw [pow_succ]
  linarith

end IndexTheory
