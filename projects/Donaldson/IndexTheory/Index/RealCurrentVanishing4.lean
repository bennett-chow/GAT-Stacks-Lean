import IndexTheory.Index.RealTestCurrentIntegral4
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.RealCurrentTestTools
open MeasureTheory Set Filter DifferentialGeometry
open scoped Topology Manifold ContDiff
/-- Local integrability follows from actual L1 products with all compact smooth
real tests. A smooth cutoff equal to one near each point is constructed. -/
theorem locallyIntegrableOn_of_tests
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {U : Set E}
    (hU : IsOpen U) (f : E → ℝ)
    (htest : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → Integrable (fun x => φ x * f x) μ) :
    LocallyIntegrableOn f U μ := by
  intro x hx
  obtain ⟨L,hL,hxL,hLU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hx)
  obtain ⟨φ,hφ1,hφ0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,E) isClosed_singleton hxL (n := ⊤)
  have hφs : tsupport (φ : E → ℝ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro y hy
    by_contra hn
    exact hy (hφ0 y hn)
  have hi := htest φ φ.contMDiff.contDiff
    (hL.of_isClosed_subset (isClosed_tsupport _) hφs) (hφs.trans hLU)
  have hone : {y | φ y = 1} ∈ 𝓝 x :=
    hφ1.filter_mono (nhds_le_nhdsSet (mem_singleton x))
  refine ⟨{y | φ y = 1}, nhdsWithin_le_nhds hone, ?_⟩
  exact hi.integrableOn.congr_fun (fun y hy => by
    change φ y = 1 at hy
    exact (congrArg (fun t : ℝ => t * f y) hy).trans (one_mul (f y)))
    (isClosed_eq φ.contMDiff.continuous continuous_const).measurableSet
end IndexTheory.Index.RealCurrentTestTools

namespace IndexTheory.Index.Spin4.RealCurrentVanishing4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionLocalL2 HermitianScalarMultiplier
open VariationCompact4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : MeasurableSpace E4 := borel E4
private local instance : BorelSpace E4 := ⟨rfl⟩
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

open LocalCurrentIntegrand4
open RealTestCurrentIntegral4 RealCurrentTestTools
/-- Fixed original triple overlap; Q and the spin cover remain independent. -/
def baseOverlap (a b p : M) : Set M :=
  (chartAt H a).source ∩ (Q.baseSet (Q.indexAt p) ∩ C.baseSet (C.indexAt b))

/-- Actual inverse-chart image of the same triple overlap. -/
def modelOverlap (a b p : M) : Set E4 :=
  (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹'
    (Q.baseSet (Q.indexAt p) ∩ C.baseSet (C.indexAt b))

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M] in
/-- Openness is proved from the actual chart inverse and actual two covers. -/
theorem isOpen_modelOverlap (a b p : M) : IsOpen (modelOverlap (C := C) g Q a b p) :=
  (contMDiffOn_extChartAt_symm (I := I) (n := ∞) a).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target a)
    ((Q.isOpen_baseSet (Q.indexAt p)).inter (C.isOpen_baseSet (C.indexAt b)))

/-- Fixed density-weighted complex current; no test function or cutoff occurs. -/
def positiveComplexCurrent (a b p : M) (r : Fin 4)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) : E4 → ℂ :=
  (extChartAt I a).target.indicator (fun z =>
    (chartDensity g a ((extChartAt I a).symm z) : ℂ) *
      inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolPlus
        (basisCovectorComponents (C := C) g q Q b p r ((extChartAt I a).symm z))
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z)))
      (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm z)))

/-- The selected perturbation annihilator is REAL, not complex. -/
def positiveRealCurrent (a b p : M) (r : Fin 4)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) (z : E4) : ℝ :=
  (positiveComplexCurrent g q Q a b p r u v z).re

/-- Every compact scalar test has internally derived L1 product and the exact
real pairing with its genuinely constructed original real covector. -/
theorem positive_real_test_pairing
    (a b p : M) (r : Fin 4) (u : PositiveL2Space C g) (v : NegativeL2Space C g)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ modelOverlap (C := C) g Q a b p) :
    Integrable (fun z => φ z * positiveRealCurrent g q Q a b p r u v z) (modelHaar (E := E4)) ∧
    (∫ z, φ z * positiveRealCurrent g q Q a b p r u v z ∂modelHaar (E := E4)) =
      (inner ℂ (positiveVariationL2 g q hm hq
        (testForm Q a p r φ hφ hφc (fun z hz => (hφs hz).1)
          (by rintro x ⟨z,hz,rfl⟩; exact (hφs hz).2.1)) u) v).re := by
  have ht : tsupport φ ⊆ (extChartAt I a).target := fun z hz => (hφs hz).1
  have hQφ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p) := by
    rintro x ⟨z,hz,rfl⟩
    exact (hφs hz).2.1
  have hbφ : (extChartAt I a).symm '' tsupport φ ⊆ C.baseSet (C.indexAt b) := by
    rintro x ⟨z,hz,rfl⟩
    exact (hφs hz).2.2
  let f := chartDensityPush g a (fun x =>
    ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
      ((Complex.I / 2 : ℂ) • chiralSymbolPlus (basisCovectorComponents (C := C) g q Q b p r x)
        (localL2 I (riemannianVolumeMeasure I M g) b u x))
      (localL2 I (riemannianVolumeMeasure I M g) b v x))
  have hp := positive_real_test_integral g q hm hq Q a b p r φ hφ hφc ht hQφ hbφ u v
  have heq : (fun z => f (toEuclidean z)) = fun z =>
      (φ z : ℂ) * positiveComplexCurrent g q Q a b p r u v z := by
    funext z
    by_cases hz : z ∈ (extChartAt I a).target
    · simp only [f,chartDensityPush,ContinuousLinearEquiv.symm_apply_apply,
        Set.indicator_of_mem hz,WeakChartTranspose4.modelTestPullback_inverseChart a hz,
        positiveComplexCurrent]
      ring
    · simp only [f,chartDensityPush,ContinuousLinearEquiv.symm_apply_apply,
        Set.indicator_of_notMem hz,positiveComplexCurrent,mul_zero]
  have hi : Integrable (fun z => (φ z : ℂ) * positiveComplexCurrent g q Q a b p r u v z)
      (modelHaar (E := E4)) := by
    rw [← heq]
    exact (ChartWeightedDistribution.integrable_comp_toEuclidean_iff f).mpr hp.1
  have hir : Integrable (fun z => ((φ z : ℂ) * positiveComplexCurrent g q Q a b p r u v z).re)
      (modelHaar (E := E4)) := hi.re
  have hr : (fun z => ((φ z : ℂ) * positiveComplexCurrent g q Q a b p r u v z).re) =
      fun z => φ z * positiveRealCurrent g q Q a b p r u v z := by
    funext z
    simp only [positiveRealCurrent,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hr] at hir
  refine ⟨hir, ?_⟩
  have hre : (∫ z, φ z * positiveRealCurrent g q Q a b p r u v z ∂modelHaar (E := E4)) =
      (∫ z, (φ z : ℂ) * positiveComplexCurrent g q Q a b p r u v z ∂modelHaar (E := E4)).re :=
    (congrArg (fun t : E4 → ℝ => ∫ z, t z ∂modelHaar (E := E4)) hr).symm.trans (integral_re hi)
  have hc := (congrArg (fun t : E4 → ℂ => ∫ z, t z ∂modelHaar (E := E4)) heq).symm.trans
    ((ChartWeightedDistribution.integral_comp_toEuclidean f).trans hp.2.symm)
  exact hre.trans (congrArg Complex.re hc)

include hm hq in
/-- The actual real current is locally integrable; no integrability premise. -/
theorem positive_realCurrent_locallyIntegrable
    (a b p : M) (r : Fin 4) (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    LocallyIntegrableOn (positiveRealCurrent g q Q a b p r u v)
      (modelOverlap (C := C) g Q a b p) (modelHaar (E := E4)) := by
  apply locallyIntegrableOn_of_tests (isOpen_modelOverlap (C := C) g Q a b p)
  intro φ hφ hφc hφs
  exact (positive_real_test_pairing g q hm hq Q a b p r u v φ hφ hφc hφs).1

/-- REAL annihilation by all actual supported real covectors implies vanishing
of the real normalized current in all four directions on one common AE set. -/
theorem positive_realCurrent_ae_zero
    (a b p : M) (u : PositiveL2Space C g) (v : NegativeL2Space C g)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      tsupport (fun x => ‖γ x‖) ⊆ baseOverlap (C := C) g Q a b p →
        (inner ℂ (positiveVariationL2 g q hm hq γ u) v).re = 0) :
    ∀ᵐ z ∂modelHaar (E := E4), z ∈ modelOverlap (C := C) g Q a b p →
      ∀ r : Fin 4, positiveRealCurrent g q Q a b p r u v z = 0 := by
  have hall : ∀ r : Fin 4, ∀ᵐ z ∂modelHaar (E := E4),
      z ∈ modelOverlap (C := C) g Q a b p → positiveRealCurrent g q Q a b p r u v z = 0 := by
    intro r
    apply (isOpen_modelOverlap (C := C) g Q a b p).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (positive_realCurrent_locallyIntegrable g q hm hq Q a b p r u v)
    intro φ hφ hφc hφs
    have hp := positive_real_test_pairing g q hm hq Q a b p r u v φ hφ hφc hφs
    change (∫ z, φ z * positiveRealCurrent g q Q a b p r u v z ∂modelHaar (E := E4)) = 0
    refine hp.2.trans (hann _ ?_)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := testForm_tsupport Q a p r φ hφ hφc _ _ hx
    exact ⟨by simpa only [extChartAt_source] using (extChartAt I a).map_target (hφs hz).1,
      (hφs hz).2⟩
  filter_upwards [ae_all_iff.mpr hall] with z hz hzm r
  exact hz r hzm

/-- Fixed density-weighted complex current; no test function or cutoff occurs. -/
def negativeComplexCurrent (a b p : M) (r : Fin 4)
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) : E4 → ℂ :=
  (extChartAt I a).target.indicator (fun z =>
    (chartDensity g a ((extChartAt I a).symm z) : ℂ) *
      inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolMinus
        (basisCovectorComponents (C := C) g q Q b p r ((extChartAt I a).symm z))
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z)))
      (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm z)))

/-- The selected perturbation annihilator is REAL, not complex. -/
def negativeRealCurrent (a b p : M) (r : Fin 4)
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) (z : E4) : ℝ :=
  (negativeComplexCurrent g q Q a b p r u v z).re

/-- Every compact scalar test has internally derived L1 product and the exact
real pairing with its genuinely constructed original real covector. -/
theorem negative_real_test_pairing
    (a b p : M) (r : Fin 4) (u : NegativeL2Space C g) (v : PositiveL2Space C g)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ modelOverlap (C := C) g Q a b p) :
    Integrable (fun z => φ z * negativeRealCurrent g q Q a b p r u v z) (modelHaar (E := E4)) ∧
    (∫ z, φ z * negativeRealCurrent g q Q a b p r u v z ∂modelHaar (E := E4)) =
      (inner ℂ (negativeVariationL2 g q hm hq
        (testForm Q a p r φ hφ hφc (fun z hz => (hφs hz).1)
          (by rintro x ⟨z,hz,rfl⟩; exact (hφs hz).2.1)) u) v).re := by
  have ht : tsupport φ ⊆ (extChartAt I a).target := fun z hz => (hφs hz).1
  have hQφ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p) := by
    rintro x ⟨z,hz,rfl⟩
    exact (hφs hz).2.1
  have hbφ : (extChartAt I a).symm '' tsupport φ ⊆ C.baseSet (C.indexAt b) := by
    rintro x ⟨z,hz,rfl⟩
    exact (hφs hz).2.2
  let f := chartDensityPush g a (fun x =>
    ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
      ((Complex.I / 2 : ℂ) • chiralSymbolMinus (basisCovectorComponents (C := C) g q Q b p r x)
        (localL2 I (riemannianVolumeMeasure I M g) b u x))
      (localL2 I (riemannianVolumeMeasure I M g) b v x))
  have hp := negative_real_test_integral g q hm hq Q a b p r φ hφ hφc ht hQφ hbφ u v
  have heq : (fun z => f (toEuclidean z)) = fun z =>
      (φ z : ℂ) * negativeComplexCurrent g q Q a b p r u v z := by
    funext z
    by_cases hz : z ∈ (extChartAt I a).target
    · simp only [f,chartDensityPush,ContinuousLinearEquiv.symm_apply_apply,
        Set.indicator_of_mem hz,WeakChartTranspose4.modelTestPullback_inverseChart a hz,
        negativeComplexCurrent]
      ring
    · simp only [f,chartDensityPush,ContinuousLinearEquiv.symm_apply_apply,
        Set.indicator_of_notMem hz,negativeComplexCurrent,mul_zero]
  have hi : Integrable (fun z => (φ z : ℂ) * negativeComplexCurrent g q Q a b p r u v z)
      (modelHaar (E := E4)) := by
    rw [← heq]
    exact (ChartWeightedDistribution.integrable_comp_toEuclidean_iff f).mpr hp.1
  have hir : Integrable (fun z => ((φ z : ℂ) * negativeComplexCurrent g q Q a b p r u v z).re)
      (modelHaar (E := E4)) := hi.re
  have hr : (fun z => ((φ z : ℂ) * negativeComplexCurrent g q Q a b p r u v z).re) =
      fun z => φ z * negativeRealCurrent g q Q a b p r u v z := by
    funext z
    simp only [negativeRealCurrent,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hr] at hir
  refine ⟨hir, ?_⟩
  have hre : (∫ z, φ z * negativeRealCurrent g q Q a b p r u v z ∂modelHaar (E := E4)) =
      (∫ z, (φ z : ℂ) * negativeComplexCurrent g q Q a b p r u v z ∂modelHaar (E := E4)).re :=
    (congrArg (fun t : E4 → ℝ => ∫ z, t z ∂modelHaar (E := E4)) hr).symm.trans (integral_re hi)
  have hc := (congrArg (fun t : E4 → ℂ => ∫ z, t z ∂modelHaar (E := E4)) heq).symm.trans
    ((ChartWeightedDistribution.integral_comp_toEuclidean f).trans hp.2.symm)
  exact hre.trans (congrArg Complex.re hc)

include hm hq in
/-- The actual real current is locally integrable; no integrability premise. -/
theorem negative_realCurrent_locallyIntegrable
    (a b p : M) (r : Fin 4) (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    LocallyIntegrableOn (negativeRealCurrent g q Q a b p r u v)
      (modelOverlap (C := C) g Q a b p) (modelHaar (E := E4)) := by
  apply locallyIntegrableOn_of_tests (isOpen_modelOverlap (C := C) g Q a b p)
  intro φ hφ hφc hφs
  exact (negative_real_test_pairing g q hm hq Q a b p r u v φ hφ hφc hφs).1

/-- REAL annihilation by all actual supported real covectors implies vanishing
of the real normalized current in all four directions on one common AE set. -/
theorem negative_realCurrent_ae_zero
    (a b p : M) (u : NegativeL2Space C g) (v : PositiveL2Space C g)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      tsupport (fun x => ‖γ x‖) ⊆ baseOverlap (C := C) g Q a b p →
        (inner ℂ (negativeVariationL2 g q hm hq γ u) v).re = 0) :
    ∀ᵐ z ∂modelHaar (E := E4), z ∈ modelOverlap (C := C) g Q a b p →
      ∀ r : Fin 4, negativeRealCurrent g q Q a b p r u v z = 0 := by
  have hall : ∀ r : Fin 4, ∀ᵐ z ∂modelHaar (E := E4),
      z ∈ modelOverlap (C := C) g Q a b p → negativeRealCurrent g q Q a b p r u v z = 0 := by
    intro r
    apply (isOpen_modelOverlap (C := C) g Q a b p).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (negative_realCurrent_locallyIntegrable g q hm hq Q a b p r u v)
    intro φ hφ hφc hφs
    have hp := negative_real_test_pairing g q hm hq Q a b p r u v φ hφ hφc hφs
    change (∫ z, φ z * negativeRealCurrent g q Q a b p r u v z ∂modelHaar (E := E4)) = 0
    refine hp.2.trans (hann _ ?_)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := testForm_tsupport Q a p r φ hφ hφc _ _ hx
    exact ⟨by simpa only [extChartAt_source] using (extChartAt I a).map_target (hφs hz).1,
      (hφs hz).2⟩
  filter_upwards [ae_all_iff.mpr hall] with z hz hzm r
  exact hz r hzm

/-- Strict positivity of the genuine chart density removes it without an
extra null set, retaining real normalized Clifford orthogonality in all four directions. -/
theorem positive_normalized_current_ae_zero
    (a b p : M) (u : PositiveL2Space C g) (v : NegativeL2Space C g)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      tsupport (fun x => ‖γ x‖) ⊆ baseOverlap (C := C) g Q a b p →
        (inner ℂ (positiveVariationL2 g q hm hq γ u) v).re = 0) :
    ∀ᵐ z ∂modelHaar (E := E4), z ∈ modelOverlap (C := C) g Q a b p →
      ∀ r : Fin 4, (inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolPlus
        (basisCovectorComponents (C := C) g q Q b p r ((extChartAt I a).symm z))
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z)))
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm z))).re = 0 := by
  filter_upwards [positive_realCurrent_ae_zero g q hm hq Q a b p u v hann] with z hz hzm r
  have hr := hz hzm r
  have ht : z ∈ (extChartAt I a).target := hzm.1
  have hsource : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target ht
  have hpos := chartDensity_pos (I := I) g a hsource
  have hd : chartDensity g a ((extChartAt I a).symm z) *
      (inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolPlus
        (basisCovectorComponents (C := C) g q Q b p r ((extChartAt I a).symm z))
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z)))
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm z))).re = 0 := by
    simpa only [positiveRealCurrent,positiveComplexCurrent,Set.indicator_of_mem ht,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hr
  exact (mul_eq_zero.mp hd).resolve_left (ne_of_gt hpos)

/-- Strict positivity of the genuine chart density removes it without an
extra null set, retaining real normalized Clifford orthogonality in all four directions. -/
theorem negative_normalized_current_ae_zero
    (a b p : M) (u : NegativeL2Space C g) (v : PositiveL2Space C g)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      tsupport (fun x => ‖γ x‖) ⊆ baseOverlap (C := C) g Q a b p →
        (inner ℂ (negativeVariationL2 g q hm hq γ u) v).re = 0) :
    ∀ᵐ z ∂modelHaar (E := E4), z ∈ modelOverlap (C := C) g Q a b p →
      ∀ r : Fin 4, (inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolMinus
        (basisCovectorComponents (C := C) g q Q b p r ((extChartAt I a).symm z))
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z)))
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm z))).re = 0 := by
  filter_upwards [negative_realCurrent_ae_zero g q hm hq Q a b p u v hann] with z hz hzm r
  have hr := hz hzm r
  have ht : z ∈ (extChartAt I a).target := hzm.1
  have hsource : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target ht
  have hpos := chartDensity_pos (I := I) g a hsource
  have hd : chartDensity g a ((extChartAt I a).symm z) *
      (inner ℂ ((Complex.I / 2 : ℂ) • chiralSymbolMinus
        (basisCovectorComponents (C := C) g q Q b p r ((extChartAt I a).symm z))
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z)))
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm z))).re = 0 := by
    simpa only [negativeRealCurrent,negativeComplexCurrent,Set.indicator_of_mem ht,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hr
  exact (mul_eq_zero.mp hd).resolve_left (ne_of_gt hpos)

end IndexTheory.Index.Spin4.RealCurrentVanishing4
