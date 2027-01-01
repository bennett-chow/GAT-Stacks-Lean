import IndexTheory.Index.MetricRealCovectorTest4
import IndexTheory.Index.SpinorSmoothVariationChartAE4
import IndexTheory.Index.ComplexSupportedChartPairing4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.LocalCurrentIntegrand4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionLocalL2 HermitianScalarMultiplier
open VariationCompact4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open MetricComplexCotangent MetricRealCovectorTest4
variable {ιQ : Type*} (Q : MetricCoframeCover g ιQ)

open HermitianComplexChartPairing HermitianSectionChartL2 HermitianSectionChartAE
open MixedFrameCutoffVariation4 ChartCoefficients4 DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))

/-- Real components in the supplied spin coframe, with no coincidence of Q and q. -/
def covectorComponents (β : SmoothRealOneForm (I := I) (M := M)) (b x : M) : E4 :=
  WithLp.toLp 2 (fun j : Fin 4 => β x
    (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)))

/-- Genuine raw cutoff Clifford representative for arbitrary original L2 input.
The sole outer cutoff multiplies the input exactly once. -/
theorem positive_pushed_clifford_ae
    (β : SmoothRealOneForm (I := I) (M := M)) (a b p : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p)) (u : PositiveL2Space C g) :
    pushed I a (fun x => η x • localL2 I (riemannianVolumeMeasure I M g) b
      (positiveVariationL2 g q hm hq β u) x) =ᵐ[volume]
    pushed I a (fun x => (Complex.I / 2 : ℂ) • chiralSymbolPlus
      (covectorComponents (C := C) g q β b x)
      (η x • localL2 I (riemannianVolumeMeasure I M g) b u x)) := by
  have hout := chartL2_ae (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g a b hη ha hb (positiveVariationL2 g q hm hq β u)
  have hin := chartL2_ae (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g a b hη ha hb u
  have hv := SmoothVariationChartAE4.positiveVariationL2_chart_ae
    g Q q hm hq β a b p hη ha hb hQ (η := fun _ => 1) (fun _ _ => rfl) u
  filter_upwards [hout,hin,hv] with y hyout hyin hyv
  rw [← hyout,hyv,hyin]
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy]
    by_cases hx : chartInverse (I := I) a y ∈ tsupport η
    · rw [chartMixedCovector_fromRealForm g Q q β a b p η (fun _ => 1)
        hQ (fun _ _ => rfl) hy hx]
      rfl
    · have hz := image_eq_zero_of_notMem_tsupport hx
      change (Complex.I / 2 : ℂ) • chiralSymbolPlus _
        (η (chartInverse (I := I) a y) • _) =
          (Complex.I / 2 : ℂ) • chiralSymbolPlus _
            (η (chartInverse (I := I) a y) • _)
      simp only [hz,zero_smul,map_zero,smul_zero]
  · rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy]
    simp only [map_zero,smul_zero]

include hm hq in
/-- L2 membership is derived from the genuine completed variation output. -/
theorem positive_pushed_clifford_memLp
    (β : SmoothRealOneForm (I := I) (M := M)) (a b p : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p)) (u : PositiveL2Space C g) :
    MemLp (pushed I a (fun x => (Complex.I / 2 : ℂ) • chiralSymbolPlus
      (covectorComponents (C := C) g q β b x)
      (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))) 2 volume := by
  have h := (chartL2_ae (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g a b hη ha hb (positiveVariationL2 g q hm hq β u)).trans
    (positive_pushed_clifford_ae g q hm hq Q β a b p hη ha hb hQ u)
  exact (memLp_congr_ae h).mp (Lp.memLp (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g a b hη ha hb (positiveVariationL2 g q hm hq β u)))

/-- AE replacement of the full complex density integrand, retaining i/2
inside the conjugate-linear first slot of the inner product. -/
theorem positive_current_integrand_ae
    (β : SmoothRealOneForm (I := I) (M := M)) (a b p : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p))
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    chartDensityPush g a (fun x => inner ℂ
      (η x • localL2 I (riemannianVolumeMeasure I M g) b (positiveVariationL2 g q hm hq β u) x)
      (localL2 I (riemannianVolumeMeasure I M g) b v x)) =ᵐ[volume]
    chartDensityPush g a (fun x => inner ℂ
      ((Complex.I / 2 : ℂ) • chiralSymbolPlus (covectorComponents (C := C) g q β b x)
        (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
      (localL2 I (riemannianVolumeMeasure I M g) b v x)) := by
  filter_upwards [positive_pushed_clifford_ae g q hm hq Q β a b p hη ha hb hQ u] with y hy
  by_cases ht : (toEuclidean (E := E4)).symm y ∈ (extChartAt I a).target
  · have hyt : y ∈ chartTargetEuclid (I := I) a :=
      ⟨(toEuclidean (E := E4)).symm y, ht, ContinuousLinearEquiv.apply_symm_apply _ y⟩
    rw [pushed_apply_of_mem I a _ hyt, pushed_apply_of_mem I a _ hyt] at hy
    simp only [chartDensityPush, Set.indicator_of_mem ht]
    exact congrArg (fun z => (chartDensity g a ((extChartAt I a).symm (toEuclidean.symm y)) : ℂ) *
      inner ℂ z (localL2 I (riemannianVolumeMeasure I M g) b v
        ((extChartAt I a).symm (toEuclidean.symm y)))) hy
  · simp only [chartDensityPush, Set.indicator_of_notMem ht]

/-- Actual normalized supported variation equals its integrable Clifford current
in Euclidean volume, for both original completed spinor arguments. -/
theorem positive_current_integral
    (β : SmoothRealOneForm (I := I) (M := M)) (a b p : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p))
    (he : ∀ x, β x ≠ 0 → η x = 1)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    Integrable (chartDensityPush g a (fun x => inner ℂ
      ((Complex.I / 2 : ℂ) • chiralSymbolPlus (covectorComponents (C := C) g q β b x)
        (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
      (localL2 I (riemannianVolumeMeasure I M g) b v x))) volume ∧
    inner ℂ (positiveVariationL2 g q hm hq β u) v =
      ∫ y, chartDensityPush g a (fun x => inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolPlus (covectorComponents (C := C) g q β b x)
          (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  have h := positive_current_integrand_ae g q hm hq Q β a b p hη ha hb hQ u v
  exact ⟨(integrable_cutoff_pairing_Euclidean g a b hη ha
    (positiveVariationL2 g q hm hq β u) v).congr h,
    (SupportedChartPairing4.inner_positiveVariationL2_eq_Euclidean
      g q hm hq β a b hη ha hb he u v).trans (integral_congr_ae h)⟩

/-- Genuine raw cutoff Clifford representative for arbitrary original L2 input.
The sole outer cutoff multiplies the input exactly once. -/
theorem negative_pushed_clifford_ae
    (β : SmoothRealOneForm (I := I) (M := M)) (a b p : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p)) (u : NegativeL2Space C g) :
    pushed I a (fun x => η x • localL2 I (riemannianVolumeMeasure I M g) b
      (negativeVariationL2 g q hm hq β u) x) =ᵐ[volume]
    pushed I a (fun x => (Complex.I / 2 : ℂ) • chiralSymbolMinus
      (covectorComponents (C := C) g q β b x)
      (η x • localL2 I (riemannianVolumeMeasure I M g) b u x)) := by
  have hout := chartL2_ae (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g a b hη ha hb (negativeVariationL2 g q hm hq β u)
  have hin := chartL2_ae (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g a b hη ha hb u
  have hv := SmoothVariationChartAE4.negativeVariationL2_chart_ae
    g Q q hm hq β a b p hη ha hb hQ (η := fun _ => 1) (fun _ _ => rfl) u
  filter_upwards [hout,hin,hv] with y hyout hyin hyv
  rw [← hyout,hyv,hyin]
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy]
    by_cases hx : chartInverse (I := I) a y ∈ tsupport η
    · rw [chartMixedCovector_fromRealForm g Q q β a b p η (fun _ => 1)
        hQ (fun _ _ => rfl) hy hx]
      rfl
    · have hz := image_eq_zero_of_notMem_tsupport hx
      change (Complex.I / 2 : ℂ) • chiralSymbolMinus _
        (η (chartInverse (I := I) a y) • _) =
          (Complex.I / 2 : ℂ) • chiralSymbolMinus _
            (η (chartInverse (I := I) a y) • _)
      simp only [hz,zero_smul,map_zero,smul_zero]
  · rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy]
    simp only [map_zero,smul_zero]

include hm hq in
/-- L2 membership is derived from the genuine completed variation output. -/
theorem negative_pushed_clifford_memLp
    (β : SmoothRealOneForm (I := I) (M := M)) (a b p : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p)) (u : NegativeL2Space C g) :
    MemLp (pushed I a (fun x => (Complex.I / 2 : ℂ) • chiralSymbolMinus
      (covectorComponents (C := C) g q β b x)
      (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))) 2 volume := by
  have h := (chartL2_ae (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g a b hη ha hb (negativeVariationL2 g q hm hq β u)).trans
    (negative_pushed_clifford_ae g q hm hq Q β a b p hη ha hb hQ u)
  exact (memLp_congr_ae h).mp (Lp.memLp (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g a b hη ha hb (negativeVariationL2 g q hm hq β u)))

/-- AE replacement of the full complex density integrand, retaining i/2
inside the conjugate-linear first slot of the inner product. -/
theorem negative_current_integrand_ae
    (β : SmoothRealOneForm (I := I) (M := M)) (a b p : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p))
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    chartDensityPush g a (fun x => inner ℂ
      (η x • localL2 I (riemannianVolumeMeasure I M g) b (negativeVariationL2 g q hm hq β u) x)
      (localL2 I (riemannianVolumeMeasure I M g) b v x)) =ᵐ[volume]
    chartDensityPush g a (fun x => inner ℂ
      ((Complex.I / 2 : ℂ) • chiralSymbolMinus (covectorComponents (C := C) g q β b x)
        (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
      (localL2 I (riemannianVolumeMeasure I M g) b v x)) := by
  filter_upwards [negative_pushed_clifford_ae g q hm hq Q β a b p hη ha hb hQ u] with y hy
  by_cases ht : (toEuclidean (E := E4)).symm y ∈ (extChartAt I a).target
  · have hyt : y ∈ chartTargetEuclid (I := I) a :=
      ⟨(toEuclidean (E := E4)).symm y, ht, ContinuousLinearEquiv.apply_symm_apply _ y⟩
    rw [pushed_apply_of_mem I a _ hyt, pushed_apply_of_mem I a _ hyt] at hy
    simp only [chartDensityPush, Set.indicator_of_mem ht]
    exact congrArg (fun z => (chartDensity g a ((extChartAt I a).symm (toEuclidean.symm y)) : ℂ) *
      inner ℂ z (localL2 I (riemannianVolumeMeasure I M g) b v
        ((extChartAt I a).symm (toEuclidean.symm y)))) hy
  · simp only [chartDensityPush, Set.indicator_of_notMem ht]

/-- Actual normalized supported variation equals its integrable Clifford current
in Euclidean volume, for both original completed spinor arguments. -/
theorem negative_current_integral
    (β : SmoothRealOneForm (I := I) (M := M)) (a b p : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p))
    (he : ∀ x, β x ≠ 0 → η x = 1)
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    Integrable (chartDensityPush g a (fun x => inner ℂ
      ((Complex.I / 2 : ℂ) • chiralSymbolMinus (covectorComponents (C := C) g q β b x)
        (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
      (localL2 I (riemannianVolumeMeasure I M g) b v x))) volume ∧
    inner ℂ (negativeVariationL2 g q hm hq β u) v =
      ∫ y, chartDensityPush g a (fun x => inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolMinus (covectorComponents (C := C) g q β b x)
          (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  have h := negative_current_integrand_ae g q hm hq Q β a b p hη ha hb hQ u v
  exact ⟨(integrable_cutoff_pairing_Euclidean g a b hη ha
    (negativeVariationL2 g q hm hq β u) v).congr h,
    (SupportedChartPairing4.inner_negativeVariationL2_eq_Euclidean
      g q hm hq β a b hη ha hb he u v).trans (integral_congr_ae h)⟩

/-- The actual independent Q-to-spin basis covector, in the original real E4. -/
def basisCovectorComponents (b p : M) (r : Fin 4) (x : M) : E4 :=
  WithLp.toLp 2 (fun j : Fin 4 =>
    (((Q.coframe (Q.indexAt p) x).toContinuousLinearEquiv g)
      (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single j 1))) r)

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M] in
/-- Exact whole-function real scalar factor of each constructed test covector. -/
theorem testForm_covectorComponents (a b p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p)) (x : M) :
    covectorComponents (C := C) g q (testForm Q a p r φ hφ hφc hφt hφQ) b x =
      WeakChartTranspose4.modelTestPullback (I := I) a φ x •
        basisCovectorComponents (C := C) g q Q b p r x := by
  ext j
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M] in
/-- Exact scalar-test factorization of the normalized current. Since the scalar
is real it leaves the conjugate-linear slot without changing its sign. -/
theorem positive_testForm_inner (a b p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    (x : M) (u : positiveSpinors) (v : negativeSpinors) :
    inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolPlus
      (covectorComponents (C := C) g q (testForm Q a p r φ hφ hφc hφt hφQ) b x) u) v =
    ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) *
      inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolPlus
        (basisCovectorComponents (C := C) g q Q b p r x) u) v := by
  rw [testForm_covectorComponents]
  have hs : chiralSymbolPlus
      (WeakChartTranspose4.modelTestPullback (I := I) a φ x •
        basisCovectorComponents (C := C) g q Q b p r x) u =
      WeakChartTranspose4.modelTestPullback (I := I) a φ x • chiralSymbolPlus
        (basisCovectorComponents (C := C) g q Q b p r x) u :=
    (positiveSpinorEvaluation u).map_smul _ _
  rw [hs,smul_comm (Complex.I / 2 : ℂ),← Complex.coe_smul,inner_smul_left]
  simp only [Complex.conj_ofReal]

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M] in
/-- Exact scalar-test factorization of the normalized current. Since the scalar
is real it leaves the conjugate-linear slot without changing its sign. -/
theorem negative_testForm_inner (a b p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    (x : M) (u : negativeSpinors) (v : positiveSpinors) :
    inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolMinus
      (covectorComponents (C := C) g q (testForm Q a p r φ hφ hφc hφt hφQ) b x) u) v =
    ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) *
      inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolMinus
        (basisCovectorComponents (C := C) g q Q b p r x) u) v := by
  rw [testForm_covectorComponents]
  have hs : chiralSymbolMinus
      (WeakChartTranspose4.modelTestPullback (I := I) a φ x •
        basisCovectorComponents (C := C) g q Q b p r x) u =
      WeakChartTranspose4.modelTestPullback (I := I) a φ x • chiralSymbolMinus
        (basisCovectorComponents (C := C) g q Q b p r x) u :=
    (negativeSpinorEvaluation u).map_smul _ _
  rw [hs,smul_comm (Complex.I / 2 : ℂ),← Complex.coe_smul,inner_smul_left]
  simp only [Complex.conj_ofReal]

/-- The actual four real test forms produce a scalar times the independent-frame
Clifford current. The same outer cutoff is fixed before both completed spinors. -/
theorem positive_testForm_current_integral
    (a b p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p))
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport φ, η x = 1)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    Integrable (chartDensityPush g a (fun x =>
      ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolPlus (basisCovectorComponents (C := C) g q Q b p r x)
          (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x))) volume ∧
    inner ℂ (positiveVariationL2 g q hm hq (testForm Q a p r φ hφ hφc hφt hφQ) u) v =
      ∫ y, chartDensityPush g a (fun x =>
        ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
          ((Complex.I / 2 : ℂ) • chiralSymbolPlus (basisCovectorComponents (C := C) g q Q b p r x)
            (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
          (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  have heγ : ∀ x, testForm Q a p r φ hφ hφc hφt hφQ x ≠ 0 → η x = 1 := by
    intro x hx
    exact he x (testForm_tsupport Q a p r φ hφ hφc hφt hφQ
      (subset_tsupport (fun y => ‖testForm Q a p r φ hφ hφc hφt hφQ y‖)
        (norm_ne_zero_iff.mpr hx)))
  have h := positive_current_integral g q hm hq Q
    (testForm Q a p r φ hφ hφc hφt hφQ) a b p hη ha hb hQ heγ u v
  simpa only [positive_testForm_inner] using h

/-- The actual four real test forms produce a scalar times the independent-frame
Clifford current. The same outer cutoff is fixed before both completed spinors. -/
theorem negative_testForm_current_integral
    (a b p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p))
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport φ, η x = 1)
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    Integrable (chartDensityPush g a (fun x =>
      ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolMinus (basisCovectorComponents (C := C) g q Q b p r x)
          (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x))) volume ∧
    inner ℂ (negativeVariationL2 g q hm hq (testForm Q a p r φ hφ hφc hφt hφQ) u) v =
      ∫ y, chartDensityPush g a (fun x =>
        ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
          ((Complex.I / 2 : ℂ) • chiralSymbolMinus (basisCovectorComponents (C := C) g q Q b p r x)
            (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
          (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  have heγ : ∀ x, testForm Q a p r φ hφ hφc hφt hφQ x ≠ 0 → η x = 1 := by
    intro x hx
    exact he x (testForm_tsupport Q a p r φ hφ hφc hφt hφQ
      (subset_tsupport (fun y => ‖testForm Q a p r φ hφ hφc hφt hφQ y‖)
        (norm_ne_zero_iff.mpr hx)))
  have h := negative_current_integral g q hm hq Q
    (testForm Q a p r φ hφ hφc hφt hφQ) a b p hη ha hb hQ heγ u v
  simpa only [negative_testForm_inner] using h

/-- The half-determinant normalization lies in the conjugate-linear first slot. -/
theorem halfI_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u v : F) : inner ℂ ((Complex.I / 2 : ℂ) • u) v =
      -(Complex.I / 2 : ℂ) * inner ℂ u v := by
  rw [inner_smul_left]
  simp only [map_div₀, map_ofNat, Complex.conj_I, neg_div]

end IndexTheory.Index.Spin4.LocalCurrentIntegrand4
