import Continuation.DeterminantCurvature.Reference.ReferenceConnection
import Continuation.SpinCCompatibility.DeterminantCompatibility

/-! # The original reference determinant connection on the induced Spin cocycle -/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4

namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The original determinant transition is globally the identity character. -/
theorem referenceDeterminantTransition_eq_one (a b x : M) :
    DeterminantConnection4.determinantTransition (spinCCocycle c) a b x = 1 :=
  spinCCocycle_determinant c a b x

/-- The logarithmic derivative vanishes before choosing a partition. -/
theorem referenceLogForm_eq_zero (a b x : M) :
    DeterminantConnection4.logForm (spinCCocycle c) a b x = 0 := by
  simp only [DeterminantConnection4.logForm, referenceDeterminantTransition_eq_one,
    Circle.coe_one, mvfderiv_const, smul_zero]

/-- Every original partition average vanishes, independently of its support or choice. -/
theorem referencePartitionForm_eq_zero (ρ : SmoothPartitionOfUnity M I M univ) (a x : M) :
    DeterminantConnection4.partitionForm (spinCCocycle c) ρ a x = 0 := by
  unfold DeterminantConnection4.partitionForm
  apply Finset.sum_eq_zero
  intro k _
  rw [referenceLogForm_eq_zero]
  change (ρ k x : ℝ) • (0 : TangentSpace I x →L[ℝ] ℂ) = 0
  exact _root_.smul_zero (M := ℝ) (A := TangentSpace I x →L[ℝ] ℂ) (ρ k x)

variable [T2Space M] [SigmaCompactSpace M]

/-- The original chosen reference coefficients vanish on the actual induced determinant line. -/
theorem referenceDeterminantForm_eq_zero (a x : M) :
    DeterminantConnection4.determinantForm (spinCCocycle c) a x = 0 :=
  referencePartitionForm_eq_zero c _ a x

/-- The donor's original reference connection equals the actual flat Spin determinant connection. -/
theorem referenceDeterminantConnection_eq :
    DeterminantConnection4.determinantConnection (spinCCocycle c) =
      (spinCConnectionForms c).determinantCovariantDerivative := by
  unfold DeterminantConnection4.determinantConnection
    DeterminantConnection4.partitionConnection
    SpinCConnectionForms4.determinantCovariantDerivative
  congr 1
  funext a x
  ext X z
  change DeterminantConnection4.partitionForm (spinCCocycle c) _ a x X * z = 0 * z
  rw [referencePartitionForm_eq_zero]
  rfl

end Smoothability.SpinSpinCCompatibility
