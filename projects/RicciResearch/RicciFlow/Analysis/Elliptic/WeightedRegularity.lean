/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.GroundStateTransform
import RicciFlow.Analysis.Elliptic.SchrodingerRegularity

/-! # Smooth regularity of the weighted Poisson weak solution -/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A weak Poisson solution for a smooth nonvanishing square weight is smooth.
The conclusion identifies the solution in the original Sobolev space. -/
theorem weightedWeak_eq_smooth_of_square (g : SmoothRiemannianMetric I M)
    (a b : C^∞⟮I, M; ℝ⟯) (hab : ∀ x, a x * b x = 1)
    (h : SmoothScalar g) (u : H1Compl g)
    (hu : ∀ v : H1Compl g, weightedDirichletForm g (a*a) u v =
      weightedL2Form g (a*a) (smoothToH1Compl g h) v) :
    ∃ w : SmoothScalar g, u = smoothToH1Compl g w := by
  have he := weightedWeak_groundState_resolvent g a b hab (smoothToH1Compl g h) u hu
  rw [smoothMulH1Compl_smoothToH1Compl] at he
  obtain ⟨w, hw⟩ := resolvent_smoothPotential_eq_smooth g (groundStateCoefficient g a * b * b)
    (smoothScalarMulFun g a h) (smoothMulH1Compl g a u) he
  refine ⟨smoothScalarMulFun g b w, ?_⟩
  rw [← smoothMulH1Compl_smoothToH1Compl, ← hw]
  exact (smoothMulH1Compl_cancel g b a (fun x => (mul_comm _ _).trans (hab x)) u).symm

end RicciFlow.Analysis
