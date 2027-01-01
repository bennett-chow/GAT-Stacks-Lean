import Continuation.SpinCCompatibility.Donor.SmoothScalarSections
import Continuation.DiracFirstJet.Donor.ChartCoefficients
import Continuation.SpinCCompatibility.Donor.NativeDiracLocalFormula
import Continuation.DiracFirstJetImage.CutoffSymbolLocal

/-! Negative-chirality receiving proof adapted from the verified positive estimate.
The original negative operator, real chart maps and hypotheses are retained.
The same receiving compact coefficient extension is used throughout. -/
noncomputable section
namespace IndexTheory.Index.Spin4.CutoffSymbol4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)

/-- Genuine base-chart matrix for the cutoff product rule. -/
def negativeBase (χ : M → ℝ) (i : ι) (x : M) :
    negativeSpinors →L[ℝ] positiveSpinors :=
  ∑ r : Fin 4, (mvfderiv I χ x
    (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) •
      (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ

/-- The same actual matrix in the original inverse base chart. -/
def negativeMatrix (χ : M → ℝ) (a b : M) (y : EuStd) :
    negativeSpinors →L[ℝ] positiveSpinors :=
  negativeBase g q χ (C.indexAt b) (ChartCoefficients4.chartInverse (I := I) a y)


omit [I.Boundaryless] in
/-- No chosen chart or frame can create a correction outside the cutoff support. -/
theorem negativeBase_eq_zero {χ : M → ℝ} (i : ι) {x : M}
    (hx : x ∉ tsupport χ) : negativeBase g q χ i x = 0 := by
  simp only [negativeBase, mvfderiv_eq_zero_of_notMem_tsupport hx, zero_apply]
  apply Finset.sum_eq_zero
  intro r _
  change (0 : ℝ) •
    (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ = 0
  exact zero_smul ℝ
    ((chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)

/-- The real-cutoff product rule in the actual local trivializations. -/
theorem bundleDiracMinus_cutoff_local
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (χ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    (C.positiveCore.localTriv i
      ⟨x, bundleDiracMinus A g q (χ • s : ContMDiffSection I negativeSpinors ∞
        C.negativeCore.Fiber) x⟩).2 =
      χ x • (C.positiveCore.localTriv i ⟨x, bundleDiracMinus A g q s x⟩).2 +
        negativeBase g q χ i x (coreChartCoordinates C.negativeRealCore i s x) := by
  have hsmul : coreChartCoordinates C.negativeRealCore i (χ • s) =
      (χ : M → ℝ) • coreChartCoordinates C.negativeRealCore i s := by
    funext y
    exact map_smul (C.negativeRealCore.coordChange (C.indexAt y) i y) (χ y) (s y)
  have hs := mdifferentiableAt_coreChartCoordinates C.negativeRealCore
    s.mdifferentiableAt i hx
  have hχ := χ.contMDiff.mdifferentiable (by simp) x
  rw [bundleDiracMinus_localFormula A g q hmatch (χ • s).mdifferentiableAt i hx,
    bundleDiracMinus_localFormula A g q hmatch s.mdifferentiableAt i hx,
    hsmul, mvfderiv_smul hχ hs]
  let e : Fin 4 → TangentSpace I x := fun r =>
    ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)
  let u : negativeSpinors := coreChartCoordinates C.negativeRealCore i s x
  let du : Fin 4 → negativeSpinors := fun r =>
    mvfderiv I (coreChartCoordinates C.negativeRealCore i s) x (e r)
  let c : Fin 4 → negativeSpinors →L[ℝ] positiveSpinors := fun r =>
    (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ
  let B : Fin 4 → negativeSpinors →L[ℝ] negativeSpinors := fun r =>
    (A.negativeForm i x (e r)).restrictScalars ℝ
  let dc : Fin 4 → ℝ := fun r => mvfderiv I χ x (e r)
  change (∑ r, c r (χ x • du r + dc r • u + B r (χ x • u))) =
    χ x • (∑ r, c r (du r + B r u)) + (∑ r, dc r • c r) u
  simp only [map_add, map_smul, sum_apply, smul_apply,
    Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  abel

omit [I.Boundaryless] in
/-- Smoothness is supplied by the actual frame regularity and actual dχ. -/
theorem contMDiffOn_negativeBase (R : SpinCFrameRegularity4 A g q)
    (χ : C^∞⟮I, M; ℝ⟯) (i : ι) :
    ContMDiffOn I 𝓘(ℝ, negativeSpinors →L[ℝ] positiveSpinors) ∞
      (negativeBase g q χ i) (C.baseSet i) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  unfold negativeBase
  apply ContMDiffAt.sum
  intro r _
  exact (contMDiffAt_mvfderiv_vector_apply χ.contMDiff.contMDiffAt
    ((R.frame_smooth i r).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx))).smul
      contMDiffAt_const

/-- Local Euclidean smoothness on exactly the common base/bundle chart domain. -/
theorem contDiffOn_negativeMatrix (R : SpinCFrameRegularity4 A g q)
    (χ : C^∞⟮I, M; ℝ⟯) (a b : M) :
    ContDiffOn ℝ ∞ (negativeMatrix (C := C) g q χ a b)
      (ChartCoefficients4.chartCoefficientDomain (C := C) a b) := by
  intro y hy
  exact (ChartCoefficients4.contDiffAt_chartInverse_comp (C := C) a b
    (contMDiffOn_negativeBase A g q R χ (C.indexAt b)) hy).contDiffWithinAt

end IndexTheory.Index.Spin4.CutoffSymbol4
