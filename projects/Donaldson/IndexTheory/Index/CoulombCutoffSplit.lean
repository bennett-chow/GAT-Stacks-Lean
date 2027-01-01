import IndexTheory.Index.CoulombLocalOperator
import IndexTheory.Index.RealJetLift
import Mathlib.Tactic.Linter

/-!
# P7b: the cutoff split of the chart Coulomb operator, and the support of the jet lift

For cutoffs `ρ` and `η` in the spin frame at `b`, with `η = 1` on `tsupport ρ`, the pulled-back
fixed-frame value of `(δ, d⁺)(ρ α)` splits on all of `ℝ⁴` as
* the chart pullback of `ρ δα`, paired with the chart coordinates of `ρ d⁺α` in the
  `(complexCore C)` trivialization at `b`, plus
* the Coulomb symbol of the chart vector of `dρ` applied to the chart vector of `η α`
  (`pushed_fixedValue_cutoff`).

The symbol is a continuous linear function of the covector (`symbolCLM`). The jet lift of `χ α`
vanishes off `tsupport χ` (`jetLift_eq_zero`), so any `η` equal to one there fixes it
(`smul_jetLift`).
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombCutoffSplit
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4 ActualCoulombZeroChart4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4 Spin4.ChartCoefficients4
  CoulombCutoffSupport4 CoulombPrincipalSymbol4 SmoothCoulombSymbol4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent MeasureTheory
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open CovectorChartZeroExtension4 HermitianSectionChartL2 DifferentialGeometry.Analysis.Sobolev.Chart
open CovectorCoordinateNorm4 SmoothRealCodifferential4 SmoothDPlus4 HermitianSectionL2
  ChartTestReconstruction RealJetLift
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- The Coulomb symbol as a continuous linear function of the covector. -/
def symbolCLM : R4 →L[ℝ] (R4 →L[ℝ] (ℝ × C6)) :=
  LinearMap.toContinuousLinearMap
    { toFun := coulombSymbol
      map_add' := by
        intro ξ ζ
        refine ContinuousLinearMap.ext fun a => ?_
        rw [add_apply, coulombSymbol_apply, coulombSymbol_apply,
          coulombSymbol_apply]
        apply Prod.ext
        · change -Inner.inner ℝ (ξ + ζ) a = -Inner.inner ℝ ξ a + -Inner.inner ℝ ζ a
          rw [inner_add_left]
          ring
        · change plusSymbol (ξ + ζ) a = plusSymbol ξ a + plusSymbol ζ a
          unfold plusSymbol
          rw [← map_add]
          congr 1
          ext p
          simp [imaginaryWedge, TwoFormRepresentation4.wedgeCoordinates]
          ring
      map_smul' := by
        intro r ξ
        refine ContinuousLinearMap.ext fun a => ?_
        rw [smul_apply, coulombSymbol_apply, coulombSymbol_apply]
        apply Prod.ext
        · change -Inner.inner ℝ (r • ξ) a = r • -Inner.inner ℝ ξ a
          rw [real_inner_smul_left, smul_eq_mul]
          ring
        · change plusSymbol (r • ξ) a = r • plusSymbol ξ a
          unfold plusSymbol
          rw [← map_smul]
          congr 1
          ext p
          simp [imaginaryWedge, TwoFormRepresentation4.wedgeCoordinates, Complex.real_smul]
          ring }

theorem symbolCLM_apply (ξ a : R4) : symbolCLM ξ a = coulombSymbol ξ a := rfl

theorem coulombSymbol_zero : coulombSymbol (0 : R4) = 0 := map_zero symbolCLM

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The differential of a cutoff vanishes off its closed support. -/
theorem cutoffDifferential_eq_zero (ρ : C^∞⟮I,M;ℝ⟯) (x : M)
    (hx : x ∉ tsupport (ρ : M → ℝ)) : cutoffDifferential ρ.contMDiff x = 0 := by
  have h : (ρ : M → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  change mvfderiv I (ρ : M → ℝ) x = 0
  simp only [mvfderiv, h.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]

variable [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

omit [T2Space M] [CompactSpace M] in
/-- **P7b.** The cutoff split of the pulled-back fixed-frame Coulomb value, on all of `ℝ⁴`. -/
theorem pushed_fixedValue_cutoff (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    pushed I a (fixedValue C g q hm hq Q (C.indexAt b) (ρ • α)) =
      fun y => (pushed I a (fun x => ρ x * delta0 Q α x) y,
          chartCoordinatesLinear I a b (ρ : M → ℝ) (dPlus C g q hm hq α) y) +
        symbolCLM (chartZeroVector (spinMetricCover C q hq) a b η hη
          (cutoffDifferential ρ.contMDiff) y)
          (chartZeroVector (spinMetricCover C q hq) a b η hη α y) := by
  funext y
  have hcc : chartCoordinatesLinear I a b (ρ : M → ℝ) (dPlus C g q hm hq α) y =
      pushed I a (cutoffCoordinates I b (ρ : M → ℝ) (dPlus C g q hm hq α)) y := rfl
  rw [hcc]
  unfold chartZeroVector
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy,
      pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy]
    set x := (extChartAt I a).symm (toEuclidean.symm y)
    have hdρ : (η • cutoffDifferential ρ.contMDiff) x = cutoffDifferential ρ.contMDiff x := by
      change η x • cutoffDifferential ρ.contMDiff x = cutoffDifferential ρ.contMDiff x
      by_cases hxρ : x ∈ tsupport (ρ : M → ℝ)
      · rw [hone x hxρ, one_smul]
      · rw [cutoffDifferential_eq_zero ρ x hxρ, smul_zero]
    have hsym : coulombSymbol (covectorCoordinates g x (q (C.indexAt b) x)
          (cutoffDifferential ρ.contMDiff x))
          (covectorCoordinates g x (q (C.indexAt b) x) ((η • α) x)) =
        coulombSymbol (covectorCoordinates g x (q (C.indexAt b) x)
          (cutoffDifferential ρ.contMDiff x))
          (covectorCoordinates g x (q (C.indexAt b) x) (α x)) := by
      by_cases hxρ : x ∈ tsupport (ρ : M → ℝ)
      · congr 2
        change η x • α x = α x
        rw [hone x hxρ, one_smul]
      · rw [cutoffDifferential_eq_zero ρ x hxρ, covectorCoordinates_zero, coulombSymbol_zero]
        rfl
    rw [coefficientVector_eq_coordinates, coefficientVector_eq_coordinates, hdρ]
    change _ = _ + coulombSymbol _ _
    rw [hsym]
    by_cases hxb : x ∈ C.baseSet (C.indexAt b)
    · rw [fixedValue_scalar_product C g q hm hq Q (C.indexAt b) ρ α x hxb]
      rfl
    · have hxρ : x ∉ tsupport (ρ : M → ℝ) := fun h => hxb (hρ h)
      rw [fixed_cutoff_eq_zero C g q hm hq Q (C.indexAt b) ρ α x hxρ,
        cutoffDifferential_eq_zero ρ x hxρ, covectorCoordinates_zero, coulombSymbol_zero]
      have h0 : (ρ : M → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hxρ
      simp [cutoffCoordinates, h0]
      rfl
  · rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy,
      pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy,
      pushed_apply_of_notMem I a _ hy]
    simp
    rfl

omit [BoundarylessManifold I M] [T2Space M] in
/-- The symbol coefficient field is smooth with compact support. -/
theorem symbolField_regular (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H a).source)
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ContDiff ℝ ∞ (fun y => symbolCLM (chartZeroVector (spinMetricCover C q hq) a b η hη
      (cutoffDifferential ρ.contMDiff) y)) ∧
    HasCompactSupport (fun y => symbolCLM (chartZeroVector (spinMetricCover C q hq) a b η hη
      (cutoffDifferential ρ.contMDiff) y)) := by
  have h := chartZeroVector_regular (spinMetricCover C q hq) a b η hηa hη
    (cutoffDifferential ρ.contMDiff)
  exact ⟨symbolCLM.contDiff.comp h.1, h.2.1.comp_left (map_zero _)⟩

section JetLift
variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ R4 H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [I'.Boundaryless] [CompactSpace M'] [T2Space M']
  {g' : SmoothRiemannianMetric I' M'} {ι' : Type*} (Q' : MetricCoframeCover g' ι')
open DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace M' := borel M'
private local instance : BorelSpace M' := ⟨rfl⟩

/-- The jet lift of `χ α` vanishes off `tsupport χ`. -/
theorem jetLift_eq_zero (a b : M') (χ : C^∞⟮I',M';ℝ⟯)
    (ha : tsupport (χ : M' → ℝ) ⊆ (chartAt H' a).source)
    (hb : tsupport (χ : M' → ℝ) ⊆ (trivializationAt C4 Q'.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I') (M := M')) (k : ℕ)
    (w : Fin k → Fin (Module.finrank ℝ R4)) (x : M') (hx : x ∉ tsupport (χ : M' → ℝ)) :
    jetLift Q' a b χ ha hb α k w x = 0 := by
  have hψc := jetModel_hasCompactSupport Q' a b χ ha hb α k w
  have hψt := jetModel_target Q' a b χ ha hb α k w
  have hpull : Spin4.WeakChartTranspose4.modelTestPullback (I := I') a
      (jetModel Q' a b χ hb α k w) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx (jetModel_inverse_support Q' a b χ ha hb α k w
      (Spin4.WeakChartTranspose4.modelTestPullback_tsupport a hψc hψt h))
  have hs : (toSection I' (riemannianVolumeMeasure I' M' g')
      (liftTest I' g' a b (jetModel Q' a b χ hb α k w)
        (jetModel_contDiff Q' a b χ ha hb α k w) hψc hψt
        ((jetModel_inverse_support Q' a b χ ha hb α k w).trans hb))) x = 0 := by
    change (trivializationAt C4 Q'.complexCore.Fiber b).symmL ℝ x
      (Spin4.WeakChartTranspose4.modelTestPullback (I := I') a
        (jetModel Q' a b χ hb α k w) x) = 0
    rw [hpull, map_zero]
  change Complex.reCLM.comp ((Q'.fiberEquiv x).symm _) = 0
  rw [hs, map_zero, ContinuousLinearMap.comp_zero]

/-- A cutoff equal to one on `tsupport χ` fixes the jet lift of `χ α`. -/
theorem smul_jetLift (a b : M') (χ : C^∞⟮I',M';ℝ⟯)
    (ha : tsupport (χ : M' → ℝ) ⊆ (chartAt H' a).source)
    (hb : tsupport (χ : M' → ℝ) ⊆ (trivializationAt C4 Q'.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I') (M := M')) (k : ℕ)
    (w : Fin k → Fin (Module.finrank ℝ R4)) (η : C^∞⟮I',M';ℝ⟯)
    (hηone : ∀ x ∈ tsupport (χ : M' → ℝ), η x = 1) :
    η • jetLift Q' a b χ ha hb α k w = jetLift Q' a b χ ha hb α k w := by
  apply ContMDiffSection.ext
  intro x
  change η x • jetLift Q' a b χ ha hb α k w x = jetLift Q' a b χ ha hb α k w x
  by_cases hx : x ∈ tsupport (χ : M' → ℝ)
  · rw [hηone x hx, one_smul]
  · rw [jetLift_eq_zero Q' a b χ ha hb α k w x hx, smul_zero]

end JetLift

end IndexTheory.Index.CoulombCutoffSplit
#lint- only unusedArguments simpNF checkType synTaut
