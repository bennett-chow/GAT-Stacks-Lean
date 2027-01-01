import IndexTheory.Index.PhysicalExteriorStokesEnergy4
import IndexTheory.Index.FullExteriorH1AntiSelfDual4
import IndexTheory.Index.FullExteriorOnOriginalH1
import IndexTheory.Index.DPlusOnOriginalH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FullExteriorH1StokesClosure4
open PhysicalExteriorStokesEnergy4 FullExteriorH1AntiSelfDual4 ActualExteriorSquarePrimitive4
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

/-- Actual smooth density on the unchanged original H1 carrier extends the
proved physical Stokes identity. No maximal-domain or zero-kernel premise is used. -/
theorem original_H1_fullExterior_star_energy_zero
    (u : realH1Subspace Q σ a b ha hb) :
    (inner ℂ
      (fullExterior1 C g q hm hq Q σ a b ha hb u)
      (starL2 C (riemannianVolumeMeasure I M g)
        (fullExterior1 C g q hm hq Q σ a b ha hb u))).re = 0 := by
  have hc : Continuous (fun v : realH1Subspace Q σ a b ha hb =>
      (inner ℂ (fullExterior1 C g q hm hq Q σ a b ha hb v)
        (starL2 C (riemannianVolumeMeasure I M g)
          (fullExterior1 C g q hm hq Q σ a b ha hb v))).re) :=
    Complex.continuous_re.comp ((fullExterior1 C g q hm hq Q σ a b ha hb).continuous.inner
      ((starL2 C (riemannianVolumeMeasure I M g)).continuous.comp
        (fullExterior1 C g q hm hq Q σ a b ha hb).continuous))
  have he := (denseRange_realSmoothH1 Q σ a b ha hb).equalizer hc continuous_const
    (funext fun α => by
      simp only [Function.comp_apply,fullExterior1_smooth]
      exact physical_L2_star_energy_zero C g q hm hq Q α)
  exact congrFun he u

/-- On the original H1 carrier, vanishing actual d-plus forces the actual
full exterior image to vanish. This proves weak closure, not one-form vanishing. -/
theorem fullExterior1_zero_of_dPlus1_zero
    (u : realH1Subspace Q σ a b ha hb)
    (hu : dPlus1 C g q hm hq Q σ a b ha hb u = 0) :
    fullExterior1 C g q hm hq Q σ a b ha hb u = 0 := by
  have he := original_H1_fullExterior_star_energy_zero C g q hm hq Q σ a b ha hb u
  rw [fullExterior1_antiSelfDual_of_dPlus1_zero C g q hm hq Q σ a b ha hb u hu,
    inner_neg_right,Complex.neg_re] at he
  apply (re_inner_self_nonpos (𝕜 := ℂ)).mp
  change (inner ℂ (fullExterior1 C g q hm hq Q σ a b ha hb u)
    (fullExterior1 C g q hm hq Q σ a b ha hb u)).re ≤ 0
  linarith
end IndexTheory.Index.FullExteriorH1StokesClosure4
#print axioms IndexTheory.Index.FullExteriorH1StokesClosure4.fullExterior1_zero_of_dPlus1_zero
#lint- only unusedArguments simpNF synTaut
