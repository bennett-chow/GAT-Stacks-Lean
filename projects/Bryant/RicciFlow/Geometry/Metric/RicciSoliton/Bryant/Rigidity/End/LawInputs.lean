/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.NormalField
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeakTangency
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CorrectedField
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ScalarOscillation

/-! # Weak spherical-end and linear input for the rotation argument

The geometry is in one fixed potential chart. The field, its true Lie derivative,
Law's one-dimensional Ricci correction, and the global weighted integral all use the
same metric. Only boundedness of the original strain is recorded here; Law's
stronger initial inverse-square-root bound supplies it. The tensor stability law
is used also for the corrected field.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.DeTurck

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}

local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "TwoField" =>
  Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞ 2

/-- The normal-coordinate consequences of the cylindrical geometry used in angular
reduction. The scale-sharp angular lower bound follows from uniform round convergence;
the unrestricted polynomial inverse bound covers all four directions. -/
structure NormalEndChart.WeakSphericalGeometry (C : NormalEndChart g f) : Prop where
  round : C.RoundLimit
  gram_jets : PolynomialJetGrowth C.gram
  scalar_jets : PolynomialJetGrowth (fun x => metricScalarAt g (C.chart x))
  inverse_bound : ∃ m : ℕ, ∀ᶠ x in L∞, ∀ z : Euc 4, ‖z‖ ^ 2 ≤ ‖x‖ ^ m * C.gram x z z
  angular_bound : ∀ᶠ x in L∞, ∀ z : Euc 4, inner ℝ x z = 0 → ‖z‖ ^ 2 ≤ ‖x‖ * C.gram x z z

/-- The harmonic-field-to-strain equation of the linear input, in the sign convention
where the weighted rough Laplacian with weight parameter `-f` has outward drift. -/
def LawStrainStability (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) : Prop :=
  ∀ (U : Vec) (h : TwoField), (∀ p, weightedVectorLaplacian g (-f) U p = 0) →
    (∀ p v w, h p (vec2 (I := I₄) v w) = lieDerivMetric g U p v w) →
    SteadyStabilityEquation g (-f) h

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Data furnished by Law for one round rotation, before correcting its vector field.
The tail bound on the distance is in the true metric and the weight is the actual
Riemannian volume, including the core. -/
structure LawRotationData (C : NormalEndChart g f) (A : Euc 4 →L[ℝ] Euc 4) where
  field : Vec
  strain : TwoField
  realizes : ∀ p v w, strain p (vec2 (I := I₄) v w) = lieDerivMetric g field p v w
  harmonic : ∀ p, weightedVectorLaplacian g (-f) field p = 0
  close : ∃ B : ℝ, ∀ᶠ x in L∞,
    C.gram x (C.chartField field x - A x) (C.chartField field x - A x) ≤ B ^ 2
  strain_bounded : ∃ K : ℝ, ∀ᶠ x in L∞, normSq0S g (C.chart x) 2 (strain (C.chart x)) ≤ K
  coefficient : ℝ
  weighted : Integrable (fun p => Real.exp (f p) *
    normSq0S g p 2 (correctedStrain g strain coefficient p)) (riemannianVolumeMeasure I₄ M g)

/-- Each of the six coordinate planes has its own field and one Ricci coefficient. -/
def SixLawRotations (C : NormalEndChart g f) : Prop :=
  ∀ i j : Fin 4, i < j → Nonempty (LawRotationData C
    (planeGenerator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

end BryantBlueprint
