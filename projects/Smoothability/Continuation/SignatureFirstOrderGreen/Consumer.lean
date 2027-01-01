import Continuation.SignatureFirstOrderGreen.All

/-! Consumers of the original tensor integration-by-parts law. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    2 * (∫ x, inner0S g x s ((LeviCivita g).multilinear s (fun y => A y) x (X x)) (A x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, normSq0S g x s (A x) *
        Geometry.Operator.divergence (LeviCivita g) (fun y => X y) x
        ∂riemannianVolumeMeasure I M g) := by
  have h := integral_inner0S_covariant_eq_neg g s A A X
  have he (x : M) := inner0S_symm g x (A x)
    ((LeviCivita g).multilinear s (fun y => A y) x (X x))
  rw [integral_congr_ae (Filter.Eventually.of_forall he)] at h
  change 2 * _ = -(∫ x, inner0S g x s (A x) (A x) *
    Geometry.Operator.divergence (LeviCivita g) (fun y => X y) x
      ∂riemannianVolumeMeasure I M g)
  linarith

example (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : Tensor0SField ∞ s (I := I) (M := M))
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : ∀ x, Geometry.Operator.divergence (LeviCivita g) (fun y => X y) x = 0) :
    (∫ x, inner0S g x s ((LeviCivita g).multilinear s (fun y => A y) x (X x)) (B x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner0S g x s (A x) ((LeviCivita g).multilinear s (fun y => B y) x (X x))
        ∂riemannianVolumeMeasure I M g) := by
  simpa only [hX, mul_zero, integral_zero, sub_zero] using
    integral_inner0S_covariant_eq_neg g s A B X
