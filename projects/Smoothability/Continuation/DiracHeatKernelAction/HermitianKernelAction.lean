import Continuation.DiracHeatKernelAction.HermitianPairing
import Continuation.DiracHeatKernelAction.CompletedKernelAction

/-! Integral action on original completed Hermitian H3 sections. -/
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
local notation "J₃" => HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb
local notation "ev" => evaluationH3 (F := F) (V := V) I g ρ a b ha hb

/-- Original H3 geometry supplies the pairing and integrability needed to
identify its spectral kernel action with the same lifted heat. -/
theorem integral_spectralKernel_apply_H3 [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4) {ι : Type*}
    (e : HilbertBasis ι ℂ L₂) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : L₂ →L[ℂ] L₂) (hR : ∀ j, R (e j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • e j)
    (hJ : Function.Injective J₃) (Q : L₂ →L[ℂ] W) (p : ℕ) (hQ : (J₃).comp Q = R ^ p)
    (v : ι → W) (hv : ∀ j, J₃ (v j) = e j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hmode : ∀ j x, ‖ev x (v j)‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (w : W) (x : M) :
    Integrable (fun y => IndexTheory.SpinCIndex.spectralSectionKernel
      (fun j z => ev z (v j)) rate t x y (ev y w)) (riemannianVolumeMeasure I M g) ∧
    (∫ y, IndexTheory.SpinCIndex.spectralSectionKernel
      (fun j z => ev z (v j)) rate t x y (ev y w) ∂riemannianVolumeMeasure I M g) =
      ev x (Q (e.shiftedHeat rate hrate p t ht (J₃ w))) := by
  let : NormedSpace ℂ W := HermitianSectionH3.originalNormedSpace
    (F := F) (V := V) I g ρ a b ha hb
  exact IndexTheory.SpinCIndex.integral_kernel_action_of_completed_evaluation
    (riemannianVolumeMeasure I M g) e rate hrate R hR J₃ hJ Q p hQ v hv ev C hC m hmode
    (integrable_norm_evaluationH3 (F := F) (V := V) I g ρ a b ha hb hd)
    (evaluationH3_integral_inner (F := F) (V := V) I g ρ a b ha hb hd) ht hs w x

end FiniteCharts
end IndexTheory.Index.HermitianH3Evaluation
