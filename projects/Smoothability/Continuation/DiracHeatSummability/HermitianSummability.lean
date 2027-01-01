import Continuation.DiracHeatSummability.CompletedEvaluationSummability
import Continuation.DiracH3Evaluation.EvaluationNorm
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-! Spectral summability from a resolvent-power lift into original Hermitian H3. -/
noncomputable section
namespace IndexTheory.Index.HermitianH3Evaluation
open Bundle MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) := Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := Spin4.volumeOpenPositive g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance h3NormedAddCommGroup :
    NormedAddCommGroup (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
  inferInstance
private local instance h3SeminormedAddCommGroup :
    SeminormedAddCommGroup (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
  (h3NormedAddCommGroup (F := F) (V := V) I g ρ a b ha hb).toSeminormedAddCommGroup

private local instance h3BoundedSMul :
    IsBoundedSMul ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) := by
  apply IsBoundedSMul.of_norm_smul_le
  intro c x
  exact (HermitianSectionH3.originalNormedSpace (F := F) (V := V)
    I g ρ a b ha hb).norm_smul_le c x

local notation "L₂" => L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)
local notation "W" => HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb

/-- A resolvent-power lift into the original H3 of a finite-rank Hermitian bundle
in dimension four gives inverse-weight and positive-time heat summability. All
fiber evaluations and their integral norm laws are derived from the geometry. -/
theorem summable_heat_of_H3_resolventPowerLift [FiniteDimensional ℂ F]
    (hd : Module.finrank ℝ E = 4) {ι : Type*}
    (e : HilbertBasis ι ℂ L₂) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : L₂ →L[ℂ] L₂)
    (hR : ∀ j, R (e j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • e j)
    (Q : L₂ →L[ℂ] W) (p : ℕ)
    (hQ : (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb).comp Q = R ^ p) :
    Summable (fun j => (((rate j + 1) ^ p)⁻¹) ^ 2) ∧
    ∀ t : ℝ, 0 < t → Summable (fun j => Real.exp (-t * rate j)) := by
  let : FiniteDimensional ℝ F := Module.Finite.trans (R := ℝ) ℂ F
  let : ∀ x, FiniteDimensional ℂ (V x) := fun x => VectorBundle.finiteDimensional ℂ F V x
  let : ∀ x, CompleteSpace (V x) := fun x => FiniteDimensional.complete ℂ (V x)
  let : NormedSpace ℂ W :=
    HermitianSectionH3.originalNormedSpace (F := F) (V := V) I g ρ a b ha hb
  refine (evaluationH3_uniform (F := F) (V := V) I g ρ a b ha hb hd).elim ?_
  intro A hA
  have hs :=
    IndexTheory.SpinCIndex.CompletedEvaluationSummability.summable_heat_of_completed_evaluation
      (H := L₂) (G := W) (B := V) (riemannianVolumeMeasure I M g) e rate hrate R hR
      (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb) Q p hQ
      (evaluationH3 (F := F) (V := V) I g ρ a b ha hb)
      (fun w => (evaluationH3_integral_norm (F := F) (V := V) I g ρ a b ha hb hd w).1)
      (fun w => (evaluationH3_integral_norm (F := F) (V := V) I g ρ a b ha hb hd w).2)
      (Module.finrank ℂ F) (fun x => (VectorBundle.finrank_eq ℂ F V x).le) A hA.2
  exact ⟨hs.1, hs.2.2⟩

end FiniteCharts
end IndexTheory.Index.HermitianH3Evaluation
