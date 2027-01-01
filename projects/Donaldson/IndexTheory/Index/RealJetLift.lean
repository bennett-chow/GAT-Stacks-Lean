import IndexTheory.Index.CovectorOriginalChartJets4
import IndexTheory.Index.HermitianSectionChartTestReconstruction
import Mathlib.Tactic.Linter

/-!
# P1: the real jet lift of a cut-off one-form

For a chart `a`, a `Q`-trivialization point `b`, a cutoff `χ` supported in both, a smooth real
one-form `α` and a word `w` of length `k`, `jetLift` is a smooth real one-form whose real chart
vector, for any cutoff `η` equal to one on the support of `χ`, is the ordered partial `∂^w` of the
real chart vector of `χ α` (`chartZeroVector_jetLift`).

It is `Q.realPartForm` of Codex's `liftTest` of the complexified `∂^w` of the chart vector. The
real chart vector of `Q.realPartForm s` is the real part of the chart coordinates of `s`
(`chartZeroVector_realPartForm`), and `chartCoordinates_liftTest` recovers the lifted function.
-/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.RealJetLift
open Bundle Set Filter Function DifferentialGeometry MetricComplexCotangent
open HermitianSectionChartL2 HermitianSectionL2 ChartTestReconstruction
open CovectorChartZeroExtension4 CovectorOriginalChartJets4 OrderedWordNorm
open Spin4.VariationWeitzenbock4
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

/-- The frame coordinates of `fromRealForm (realPartForm s)` are the real parts of those of `s`. -/
theorem localTriv_fromRealForm_realPartForm (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (i : ι) (x : M) (r : Fin 4) :
    (Q.complexCore.localTriv i ⟨x, Q.fromRealForm (Q.realPartForm s) x⟩).2.ofLp r =
      (((Q.complexCore.localTriv i ⟨x, s x⟩).2.ofLp r).re : ℂ) := by
  rw [Q.localTriv_fromRealForm]
  have he := Q.localTriv_fiberEquiv i x ((Q.fiberEquiv x).symm (s x))
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  rw [he]
  rfl

private theorem realPart_smul (c : ℝ) (z : C4) :
    MetricComplexCotangent.realPart (c • z) = c • MetricComplexCotangent.realPart z := by
  ext i
  simp [MetricComplexCotangent.realPart]

private theorem realPart_eq_of_re (z z' : C4) (h : ∀ r, z' r = ((z r).re : ℂ)) :
    MetricComplexCotangent.realPart z' = MetricComplexCotangent.realPart z := by
  ext i
  simp [MetricComplexCotangent.realPart, h i]

/-- The real chart vector of `realPartForm s` is the real part of the chart coordinates of `s`. -/
theorem chartZeroVector_realPartForm (a b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (y : EuStd) :
    chartZeroVector Q a b η hη (Q.realPartForm s) y =
      MetricComplexCotangent.realPart (chartCoordinatesLinear I a b η s y) := by
  rw [← chart_real_part Q a b η hη (Q.realPartForm s) y]
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · change MetricComplexCotangent.realPart (pushed I a _ y) =
      MetricComplexCotangent.realPart (pushed I a _ y)
    rw [pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy]
    let x := (extChartAt I a).symm (toEuclidean.symm y)
    change MetricComplexCotangent.realPart
        (cutoffCoordinates I b η (Q.fromRealForm (Q.realPartForm s)) x) =
      MetricComplexCotangent.realPart (cutoffCoordinates I b η s x)
    unfold cutoffCoordinates
    rw [realPart_smul, realPart_smul]
    by_cases hx : (η : M → ℝ) x = 0
    · rw [hx, zero_smul, zero_smul]
    congr 1
    rw [(trivializationAt C4 Q.complexCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ)
      (hη (subset_tsupport _ hx))]
    change MetricComplexCotangent.realPart
        (Q.complexCore.localTriv (Q.indexAt b) ⟨x, Q.fromRealForm (Q.realPartForm s) x⟩).2 =
      MetricComplexCotangent.realPart (Q.complexCore.localTriv (Q.indexAt b) ⟨x, s x⟩).2
    exact realPart_eq_of_re _ _ fun r => localTriv_fromRealForm_realPartForm Q s _ x r
  · change MetricComplexCotangent.realPart (pushed I a _ y) =
      MetricComplexCotangent.realPart (pushed I a _ y)
    rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy]

/-- The support of an ordered partial lies in the support of the function. -/
theorem tsupport_orderedPartial_subset {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] : ∀ (j : ℕ) (w : Fin j → Fin d) (u : EuclideanSpace ℝ (Fin d) → F),
    tsupport (orderedPartial j w u) ⊆ tsupport u
  | 0, _, _ => subset_rfl
  | j + 1, w, _ =>
    (tsupport_orderedPartial_subset j (fun i : Fin j => w i.succ) _).trans
      (tsupport_fderiv_apply_subset ℝ _)

/-- Complexification of real coordinate vectors, as a continuous linear map. -/
private def complexifyCLM : R4 →L[ℝ] C4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => combine v 0
      map_add' := by intro u v; ext i; simp [combine]
      map_smul' := by intro c v; ext i; simp [combine] }

private theorem combine_contDiff : ContDiff ℝ ∞ (fun v : R4 => combine v 0) :=
  complexifyCLM.contDiff

variable [I.Boundaryless] [CompactSpace M]

/-- The complexified ordered partial of the real chart vector, on the model space. -/
def jetModel (a b : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (k : ℕ) (w : Fin k → Fin (Module.finrank ℝ R4)) :
    R4 → C4 :=
  fun z => combine (orderedPartial k w (chartZeroVector Q a b χ hb α) (toEuclidean z)) 0

section Model
variable (a b : M) (χ : C^∞⟮I,M;ℝ⟯)
  (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
  (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
  (α : SmoothRealOneForm (I := I) (M := M)) (k : ℕ) (w : Fin k → Fin (Module.finrank ℝ R4))
include ha

theorem jetModel_contDiff : ContDiff ℝ ∞ (jetModel Q a b χ hb α k w) :=
  combine_contDiff.comp ((contDiff_orderedPartial k w
    (chartZeroVector_regular Q a b χ ha hb α).1).comp toEuclidean.contDiff)

theorem jetModel_tsupport :
    tsupport (jetModel Q a b χ hb α k w) ⊆ (extChartAt I a) '' tsupport (χ : M → ℝ) := by
  have hpre : tsupport (jetModel Q a b χ hb α k w) ⊆
      toEuclidean ⁻¹' tsupport (orderedPartial k w (chartZeroVector Q a b χ hb α)) := by
    apply closure_minimal
    · intro z hz
      apply subset_tsupport
      intro h0
      apply hz
      simp only [jetModel, h0]
      ext i; simp [combine]
    · exact (isClosed_tsupport _).preimage toEuclidean.continuous
  intro z hz
  have h1 := tsupport_orderedPartial_subset k w _ (hpre hz)
  obtain ⟨x, hx, hxz⟩ := (chartZeroVector_regular Q a b χ ha hb α).2.2 h1
  exact ⟨x, hx, toEuclidean.injective hxz⟩

theorem jetModel_hasCompactSupport : HasCompactSupport (jetModel Q a b χ hb α k w) :=
  ((image_extChartAt_compact_subset_target_of_subset (I := I) (isClosed_tsupport _).isCompact
    ha).1).of_isClosed_subset (isClosed_tsupport _) (jetModel_tsupport Q a b χ ha hb α k w)

theorem jetModel_target : tsupport (jetModel Q a b χ hb α k w) ⊆ (extChartAt I a).target :=
  (jetModel_tsupport Q a b χ ha hb α k w).trans
    (image_extChartAt_compact_subset_target_of_subset (I := I) (isClosed_tsupport _).isCompact
      ha).2

theorem jetModel_inverse_support :
    (extChartAt I a).symm '' tsupport (jetModel Q a b χ hb α k w) ⊆ tsupport (χ : M → ℝ) := by
  rintro x ⟨z, hz, rfl⟩
  obtain ⟨y, hy, rfl⟩ := jetModel_tsupport Q a b χ ha hb α k w hz
  have hys : y ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using ha hy
  simpa only [(extChartAt I a).left_inv hys] using hy

end Model

variable [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **P1.** The real jet lift: a smooth real one-form whose real chart vector is `∂^w` of the real
chart vector of `χ α`. -/
def jetLift (a b : M) (χ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (k : ℕ) (w : Fin k → Fin (Module.finrank ℝ R4)) :
    SmoothRealOneForm (I := I) (M := M) :=
  Q.realPartForm (toSection I (riemannianVolumeMeasure I M g)
    (liftTest I g a b (jetModel Q a b χ hb α k w)
      (jetModel_contDiff Q a b χ ha hb α k w) (jetModel_hasCompactSupport Q a b χ ha hb α k w)
      (jetModel_target Q a b χ ha hb α k w)
      ((jetModel_inverse_support Q a b χ ha hb α k w).trans hb)))

/-- **P1, recovery.** For any cutoff `η` equal to one on the support of `χ`, the real chart vector
of the jet lift is the ordered partial of the real chart vector of `χ α`. -/
theorem chartZeroVector_jetLift (a b : M) (χ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (k : ℕ) (w : Fin k → Fin (Module.finrank ℝ R4))
    (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hηone : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1) :
    chartZeroVector Q a b η hη (jetLift Q a b χ ha hb α k w) =
      orderedPartial k w (chartZeroVector Q a b χ hb α) := by
  funext y
  rw [jetLift, chartZeroVector_realPartForm,
    chartCoordinates_liftTest I g a b _ _ _ _ _ η
      (fun x hx => hηone x (jetModel_inverse_support Q a b χ ha hb α k w hx))]
  simp [jetModel]

end IndexTheory.Index.RealJetLift
#lint- only unusedArguments simpNF checkType synTaut
