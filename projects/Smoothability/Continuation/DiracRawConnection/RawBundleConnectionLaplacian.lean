import Continuation.DiracRawConnection.SmoothOrthoFrame
import Continuation.DeterminantCurvature.Curvature.Defs
import Continuation.SpinCCompatibility.Donor.LeviCivitaProducer

/-! # The original raw bundle connection Laplacian

The corrected trace uses the original smooth frame and literal donor
Levi-Civita connection. Its value definition and application law are retained.
-/

noncomputable section

open Bundle CovariantDerivative
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

section Raw

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

def rawBundleConnLap
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (s : (x : M) → V x) (x : M) : V x :=
  ∑ i : Fin (Module.finrank ℝ E),
    (cov (covApply cov (smoothOrthoFrame (I := I) g x i) s) x
        (smoothOrthoFrame (I := I) g x i x) -
      cov s x
        ((LeviCivita (I := I) g)
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)))

omit [T2Space M] [FiniteDimensional ℝ F] in
@[simp] theorem rawBundleConnLap_def
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (s : (x : M) → V x) (x : M) :
    rawBundleConnLap (I := I) g cov s x =
      ∑ i : Fin (Module.finrank ℝ E),
        (cov (covApply cov (smoothOrthoFrame (I := I) g x i) s) x
            (smoothOrthoFrame (I := I) g x i x) -
          cov s x
            ((LeviCivita (I := I) g)
              (smoothOrthoFrame (I := I) g x i) x
              (smoothOrthoFrame (I := I) g x i x))) := rfl

end Raw
end DifferentialGeometry.Geometry.Connection
