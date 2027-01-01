import SpinCIndex.evidence.ProHermitianH4NormConsumer
import SpinCIndex.evidence.ProCompletedEvaluationSummabilityConsumer

/-! Spectral heat summability from the actual completed H4 norm on a
Hermitian vector bundle. This geometric layer precedes a concrete Dirac
spectrum, keeping both regularity and fiber structures explicit. -/

noncomputable section
open Bundle MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory.Index HermitianSectionL2
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProHermitianH4SummabilityConsumer
open ProHermitianSobolevAliasesConsumer ProHermitianH4EvaluationConsumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [CompactSpace M] [T2Space M]
  {F : Type*} [modelGroup : NormedAddCommGroup F] [modelInner : InnerProductSpace ℂ F]
  [modelReal : NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]

private local instance cached0 : MeasurableSpace M := borel M
private local instance cached1 : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

open ProHermitianH4NormConsumer

/-- A squared-resolvent lift into the original Hermitian H4 space gives
inverse-power and positive-time heat summability for its original basis. -/
theorem hermitianH4_spectral_summability [FiniteDimensional ℝ F]
    [∀ x, FiniteDimensional ℂ (V x)] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4) {κ : Type*}
    (basis : HilbertBasis κ ℂ (L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)))
    (rate : κ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
      L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hR : ∀ j, R (basis j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • basis j)
    (Q : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
      SpaceH4 (F := F) (V := V) I g ρ a b ha hb)
    (hQ : (inclusionH4 (F := F) (V := V) I g ρ a b ha hb).comp Q = R.comp R)
    (d : ℕ) (hdim : ∀ x, Module.finrank ℂ (V x) ≤ d) :
    Summable (fun j => (((rate j + 1) ^ 2)⁻¹) ^ 2) ∧
      ∀ t : ℝ, 0 < t → Summable (fun j => Real.exp (-t * rate j)) := by
  obtain ⟨A, _, hA⟩ := evaluationH4_uniform (F := F) (V := V) I g ρ a b ha hb hd
  have hn := evaluationH4_integral_norm (F := F) (V := V) I g ρ a b ha hb hd
  have h := ProCompletedEvaluationSummabilityConsumer.summable_heat_of_completed_evaluation
    (riemannianVolumeMeasure I M g) basis rate hrate R hR
    (inclusionH4 (F := F) (V := V) I g ρ a b ha hb) Q 2 (by simpa only [pow_two, ContinuousLinearMap.mul_def] using hQ)
    (evaluationH4 (F := F) (V := V) I g ρ a b ha hb)
    (fun w => (hn w).1) (fun w => (hn w).2) d hdim A hA
  exact ⟨h.1, h.2.2⟩

#check @hermitianH4_spectral_summability
#print axioms hermitianH4_spectral_summability

end IndexTheory.SpinCIndex.ProHermitianH4SummabilityConsumer
