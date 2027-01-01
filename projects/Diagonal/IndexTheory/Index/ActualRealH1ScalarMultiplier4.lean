import IndexTheory.Index.ActualRealH1CutoffBound4
import IndexTheory.Index.HermitianSectionScalarMultiplier
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualRealH1ScalarMultiplier4
private def scalarLinearMap {A S : Type*} [Semiring A] [AddCommMonoid S]
    [Module A S] [Module ℝ S] [SMulCommClass A ℝ S] (c : A) : S →ₗ[ℝ] S where
  toFun x := c • x
  map_add' x y := smul_add c x y
  map_smul' r x := smul_comm c r x

private theorem extend_smooth_eq {S X Y : Type*}
    [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : S →ₗ[ℝ] Y) (e : S →ₗ[ℝ] X) (he : DenseRange e)
    (hf : ∃ B : ℝ, 0≤B ∧ ∀ s, ‖f s‖≤B*‖e s‖) (s : S) :
    f.extendOfNorm e (e s) = f s :=
  LinearMap.extendOfNorm_eq he (hf.imp (fun _ h => h.2)) s

private theorem extend_norm_bound {S X Y : Type*}
    [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : S →ₗ[ℝ] Y) (e : S →ₗ[ℝ] X) (he : DenseRange e)
    (hf : ∃ B : ℝ, 0≤B ∧ ∀ s, ‖f s‖≤B*‖e s‖) :
    ∃ B : ℝ, 0≤B ∧ ∀ x, ‖f.extendOfNorm e x‖≤B*‖x‖ := by
  obtain ⟨B,hB,h⟩ := hf
  exact ⟨B,hB,fun x => LinearMap.norm_extendOfNorm_apply_le he B h x⟩

open ActualRealH1CutoffBound4
open ActualCoulombH1WeakClosure4
open DPlusOnOriginalH1 ActualCoulombH1LowerBound4 CoulombCutoffEnergy4
open FullExteriorH1StokesClosure4 ActualCoulombH1Kernel4 ActualExteriorSquarePrimitive4
open FullExteriorOnOriginalH1 PhysicalHodgeStarL2 DPlusOnOriginalH1 MetricTwoFormRange4
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Manifold Spin4.WeakLocalization4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)


open CovectorFirstDerivativeFrame4 MetricCovectorFiniteFrame4 ActualCoulombFrameFormula4
  CoulombCutoffCommutator4 HermitianSectionChartL2 HermitianSectionLocalL2
open Spin4.DiracChartEstimate4
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


open MeasureTheory FullExteriorChartUpper4 CoulombCutoffSupport4
open DifferentialGeometry.Integral.Measure HermitianSectionL2
open scoped ENNReal
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g


open MetricCotangentH1Real MetricCotangentL2Real MetricCotangentCodifferentialH1
  FullExteriorH1Upper4 FullExteriorFrame4
variable {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : IsBoundedSMul ℝ (realH1Subspace Q σ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _

private local instance smoothRealScalarComm :
    SMulCommClass C^∞⟮I,M;ℝ⟯ ℝ (SmoothRealOneForm (I := I) (M := M)) :=
  ⟨fun ρ c α => by
    apply ContMDiffSection.ext
    intro x
    exact smul_comm (ρ x) c (α x)⟩

/-- Actual smooth multiplication followed by the original real H1 embedding. -/
def smoothCutoffH1 (ρ : C^∞⟮I,M;ℝ⟯) :
    SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ] realH1Subspace Q σ a b ha hb :=
  (realSmoothH1 Q σ a b ha hb).comp (scalarLinearMap ρ)

/-- Genuine smooth scalar multiplication on the SAME original real H1 carrier,
constructed from the proved cutoff bound and actual original smooth density. -/
def cutoffH1 (ρ : C^∞⟮I,M;ℝ⟯) :
    realH1Subspace Q σ a b ha hb →L[ℝ] realH1Subspace Q σ a b ha hb :=
  (smoothCutoffH1 g Q σ a b ha hb ρ).extendOfNorm (realSmoothH1 Q σ a b ha hb)

include C q hm hq in
/-- Actual smooth agreement, derived from the physical commutator estimate. -/
theorem cutoffH1_smooth (ρ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    cutoffH1 g Q σ a b ha hb ρ (realSmoothH1 Q σ a b ha hb α) =
      realSmoothH1 Q σ a b ha hb (ρ • α) := by
  exact extend_smooth_eq (smoothCutoffH1 g Q σ a b ha hb ρ)
    (realSmoothH1 Q σ a b ha hb) (denseRange_realSmoothH1 Q σ a b ha hb)
    (exists_actual_real_H1_cutoff_bound C g q hm hq Q σ a b ha hb ρ) α

include C q hm hq in
/-- Boundedness is on the unchanged inherited original norm. -/
theorem exists_cutoffH1_bound (ρ : C^∞⟮I,M;ℝ⟯) :
    ∃ B : ℝ, 0≤B ∧ ∀ u : realH1Subspace Q σ a b ha hb,
      ‖cutoffH1 g Q σ a b ha hb ρ u‖ ≤ B*‖u‖ := by
  exact extend_norm_bound (smoothCutoffH1 g Q σ a b ha hb ρ)
    (realSmoothH1 Q σ a b ha hb) (denseRange_realSmoothH1 Q σ a b ha hb)
    (exists_actual_real_H1_cutoff_bound C g q hm hq Q σ a b ha hb ρ)

include C q hm hq in
/-- The original coefficient inclusion agrees with the already constructed
actual Hermitian scalar multiplier, proved by original smooth density. -/
theorem cutoffH1_original_L2 (ρ : C^∞⟮I,M;ℝ⟯)
    (u : realH1Subspace Q σ a b ha hb) :
    (MetricCotangentH1Real.realInclusion Q σ a b ha hb (cutoffH1 g Q σ a b ha hb ρ u)).1 =
      HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) ρ.contMDiff
        (MetricCotangentH1Real.realInclusion Q σ a b ha hb u).1 := by
  have he := (denseRange_realSmoothH1 Q σ a b ha hb).equalizer
    (continuous_subtype_val.comp ((MetricCotangentH1Real.realInclusion Q σ a b ha hb).continuous.comp
      (cutoffH1 g Q σ a b ha hb ρ).continuous))
    ((HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g)
      ρ.contMDiff).continuous.comp (continuous_subtype_val.comp
        (MetricCotangentH1Real.realInclusion Q σ a b ha hb).continuous))
    (funext fun α => by
      simp only [Function.comp_apply,cutoffH1_smooth C g q hm hq,realInclusion_smooth]
      change smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm (ρ • α)) =
        HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) ρ.contMDiff
          (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))
      rw [HermitianScalarMultiplier.multiplierL2_smooth]
      congr 1
      exact fromRealForm_scalar_product g Q ρ α)
  exact congrFun he u
end IndexTheory.Index.ActualRealH1ScalarMultiplier4
#print axioms IndexTheory.Index.ActualRealH1ScalarMultiplier4.cutoffH1_original_L2
#lint- only unusedArguments simpNF synTaut
