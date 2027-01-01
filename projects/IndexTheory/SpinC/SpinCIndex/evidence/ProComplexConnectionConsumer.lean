import IndexTheory.Index.SpinCBundleConnection4
import IndexTheory.SpinCIndex.ComplexBundleCalculus

/-! Complex scalar compatibility for the original chiral connections and their
actual real-base connection Laplacians. The smooth-connection witnesses remain
explicit inputs; these declarations do not supply the global Dirac square. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProComplexConnectionConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

/-- The original positive complex Leibniz rule gives the scalar intertwining
required by the real-base connection Laplacian. -/
theorem originalPositiveConnection_complex_smul
    (c : ℂ) (σ : ∀ y, C.positiveCore.Fiber y) {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, σ y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x) :
    A.positiveCovariantDerivative (c • σ) x = c • A.positiveCovariantDerivative σ x := by
  ext X
  have heq : (fun _ : M => c) • σ = c • σ := by
    funext y
    rfl
  simpa [heq, mvfderiv_const] using A.positiveCovariantDerivative_complex_leibniz
    (f := fun _ => c) hσ mdifferentiableAt_const X

/-- The same scalar compatibility on the original negative bundle. -/
theorem originalNegativeConnection_complex_smul
    (c : ℂ) (σ : ∀ y, C.negativeCore.Fiber y) {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, σ y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x) :
    A.negativeCovariantDerivative (c • σ) x = c • A.negativeCovariantDerivative σ x := by
  ext X
  have heq : (fun _ : M => c) • σ = c • σ := by
    funext y
    rfl
  simpa [heq, mvfderiv_const] using A.negativeCovariantDerivative_complex_leibniz
    (f := fun _ => c) hσ mdifferentiableAt_const X

variable [IsManifold I ∞ M] [T2Space M]

local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- The actual positive connection Laplacian preserves complex scalars on C²
germs, using the original connection and its still-required smoothness witness. -/
theorem originalPositiveLaplacian_complex_smul
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {σ : ∀ y, C.positiveCore.Fiber y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x) (c : ℂ) :
    rawBundleConnLap g A.positiveCovariantDerivative (c • σ) x =
      c • rawBundleConnLap g A.positiveCovariantDerivative σ x :=
  rawBundleConnLap_complex_smul_at g A.positiveCovariantDerivative hcov
    (fun c σ _ hσ => originalPositiveConnection_complex_smul A c σ hσ) hσ c

/-- The same local C² statement on the original negative spinor bundle. -/
theorem originalNegativeLaplacian_complex_smul
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {σ : ∀ y, C.negativeCore.Fiber y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x) (c : ℂ) :
    rawBundleConnLap g A.negativeCovariantDerivative (c • σ) x =
      c • rawBundleConnLap g A.negativeCovariantDerivative σ x :=
  rawBundleConnLap_complex_smul_at g A.negativeCovariantDerivative hcov
    (fun c σ _ hσ => originalNegativeConnection_complex_smul A c σ hσ) hσ c

#check @originalPositiveConnection_complex_smul
#print axioms originalPositiveConnection_complex_smul
#check @originalNegativeConnection_complex_smul
#print axioms originalNegativeConnection_complex_smul
#check @originalPositiveLaplacian_complex_smul
#print axioms originalPositiveLaplacian_complex_smul
#check @originalNegativeLaplacian_complex_smul
#print axioms originalNegativeLaplacian_complex_smul

end IndexTheory.SpinCIndex.ProComplexConnectionConsumer
