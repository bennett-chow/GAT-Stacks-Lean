import IndexTheory.Index.SpinorChartFormalTranspose4
import IndexTheory.Index.SpinorChartCutoffCompatibility4
import IndexTheory.Index.SpinorChartCoefficientExtension4
import IndexTheory.Index.UnweightedGraphAdapter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.PositiveReferenceAssembly4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianScalarMultiplier
open ChartCoefficients4 ChartCoefficientExtension4 ChartWeightedDistribution4
open ChartCutoffCompatibility4 ChartFormalTranspose4 FirstOrderGraphMollification
open WeightedFirstOrderDistribution CoefficientExtension BundleDiracComposition4 WeakDirac4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance realNegative : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
private local instance realPositive : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual reference chart data produce one common open region, actual smooth
extended opposite coefficients, the local vector equation, and the geometric
smooth-test conjugation law. None of these analytic conclusions is assumed. -/
theorem positive_reference_chart_preparation (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    {u : PositiveL2Space C g} {f : NegativeL2Space C g}
    (huf : (u,f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃ U : Set EuStd, IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧
      ∃ (aT : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors)
        (bT : EuStd → positiveSpinors →L[ℝ] negativeSpinors),
        (∀ j, ContDiff ℝ ∞ (aT j)) ∧ ContDiff ℝ ∞ bT ∧
        WeakEquationOn volume U aT bT dirs
          (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb u y)
          (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb f y) ∧
        ∀ ψ : EuStd → positiveSpinors, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          firstOrder aT bT dirs (fun y => chartWeight g a y • ψ y) =
            fun y => chartWeight g a y • firstOrder (positivePrincipalCoefficient (C := C) g q a b)
              (positiveZerothCoefficient (geometricForms g q hm hq) g q a b) dirs ψ y := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have hKd := hKΩ.trans hΩdom
  let ea := fun j => extendedNegativeCoefficient A g q a b hK hKd (some j)
  let eb := extendedNegativeCoefficient A g q a b hK hKd none
  have hea : ∀ j, ContDiff ℝ ∞ (ea j) := fun j =>
    (extendedNegativeCoefficient_properties A g q R a b hK hKd (some j)).1
  have heb : ContDiff ℝ ∞ eb := (extendedNegativeCoefficient_properties A g q R a b hK hKd none).1
  obtain ⟨U,hU,hKU,hUeq⟩ := eventually_nhdsSet_iff_exists.mp
    (extendedCoefficients_agree_near A g q a b hK hKd)
  let O := U ∩ Ω
  have hO : IsOpen O := hU.inter hΩ
  have hKO : K ⊆ O := subset_inter hKU hKΩ
  have hOd : O ⊆ chartCoefficientDomain (C := C) a b := fun _ hx => hΩdom hx.2
  have hoe : ∀ y ∈ O, η (chartInverse (I := I) a y) = 1 := fun y hy => hone y hy.2
  have heaEq : ∀ j y, y ∈ O → ea j y = negativePrincipalCoefficient (C := C) g q a b j y :=
    fun j y hy => (hUeq y hy.1 (some j)).2.1
  have hebEq : ∀ y, y ∈ O → eb y = negativeZerothCoefficient A g q a b y :=
    fun y hy => (hUeq y hy.1 none).2.1
  refine ⟨O,hO,hKO,inter_subset_right,transposePrincipal ea,transposeZero ea eb dirs,
    contDiff_transposePrincipal hea,contDiff_transposeZero hea heb dirs,?_,?_⟩
  · exact plusTransposeGraph_weighted_weakEquationOn A g q hm R a b hη hηa hηb O hOd hoe
      ea eb (fun j => (hea j).of_le (by simp)) heb.continuous heaEq hebEq huf
  · intro ψ hψ hc hs
    exact CompactTest.positive_compact_test_match g q hm hq a b hη hηa hηb O hO hOd hoe
      ea eb (fun j => (hea j).of_le (by simp)) heb.continuous heaEq hebEq ψ hψ hc hs


open WeakChartTranspose4 ChartGraphReconstruction4
set_option backward.isDefEq.respectTransparency false in
/-- Actual supported Euclidean graph sequences reconstruct to the ORIGINAL
smooth spinor carrier and its ORIGINAL reference Dirac images. -/
theorem positive_original_graph_approximation_of_chart_sequence
    (a b : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    {Ω : Set EuStd} (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    (u : PositiveL2Space C g) (f : NegativeL2Space C g)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) hη u = u)
    (hf : multiplierL2 I (riemannianVolumeMeasure I M g) hη f = f)
    (ψ : ℕ → EuStd → positiveSpinors)
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hc : ∀ n, HasCompactSupport (ψ n))
    (hs : ∀ n, tsupport (ψ n) ⊆ Ω)
    (hlimu : Tendsto (fun n => eLpNorm (ψ n -
      (chartL2 I g a b hη hηa hηb u : EuStd → positiveSpinors)) 2 volume) atTop (𝓝 0))
    (hlimf : Tendsto (fun n => eLpNorm
      (firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient (geometricForms g q hm hq) g q a b) dirs (ψ n) -
          (chartL2 I g a b hη hηa hηb f : EuStd → negativeSpinors)) 2 volume) atTop (𝓝 0)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => negativeSmoothEmbedding C g (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let ψE := fun n => ψ n ∘ toEuclidean
  have hψE (n) : ContDiff ℝ ∞ (ψE n) := (hψ n).comp toEuclidean.contDiff
  have hcE (n) : HasCompactSupport (ψE n) := (hc n).comp_homeomorph toEuclidean.toHomeomorph
  have hsupp (n) := test_support_comp_toEuclidean (C := C) a b ((hs n).trans hΩdom)
  have he (n) : ∀ x ∈ (extChartAt I a).symm '' tsupport (ψE n), η x = 1 := by
    rintro x ⟨z,hz,rfl⟩
    have hz' : toEuclidean z ∈ tsupport (ψ n) := by
      change z ∈ tsupport (ψ n ∘ toEuclidean) at hz
      have hcomp : tsupport (ψ n ∘ toEuclidean) = toEuclidean ⁻¹' tsupport (ψ n) :=
        tsupport_comp_eq_preimage (ψ n) toEuclidean.toHomeomorph
      rw [hcomp] at hz
      exact hz
    simpa only [chartInverse,ContinuousLinearEquiv.symm_apply_apply] using hone _ (hs n hz')
  let s := fun n => positiveChartTest g a b (ψE n) (hψE n) (hcE n) (hsupp n).1 (hsupp n).2
  have hin (n) : (chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g (s n)) : EuStd → positiveSpinors)
      =ᵐ[volume] ψ n := by
    have h := ChartTestReconstruction.chartL2_liftTest_ae (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g a b (ψE n) (hψE n) (hcE n) (hsupp n).1 (hsupp n).2
      hη hηa hηb (he n)
    simpa only [s,positiveSmoothEmbedding,positiveChartTest,ChartTestReconstruction.liftTest,ψE,
      Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using h
  have hout (n) : (chartL2 I g a b hη hηa hηb
      (negativeSmoothEmbedding C g (positiveTestOperator A g q hm R (s n))) : EuStd → negativeSpinors)
      =ᵐ[volume] firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient A g q a b) dirs (ψ n) := by
    have h := positiveChartTest_output_chartL2_ae A g q hm R a b (ψE n)
      (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 hη hηa hηb (he n)
    refine h.trans (Eventually.of_forall fun y => ?_)
    simpa only [ψE,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using
      positiveChartExpression_supported_eq A g q a b (ψ n) ((hs n).trans hΩdom) (toEuclidean.symm y)
  have hfix (n) : multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (positiveSmoothEmbedding C g (s n)) = positiveSmoothEmbedding C g (s n) := by
    exact ChartTestReconstruction.multiplierL2_liftTest (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g a b (ψE n) (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 hη (he n)
  have hinput : Tendsto (fun n => chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g (s n)))
      atTop (𝓝 (chartL2 I g a b hη hηa hηb u)) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm
      (fun n => chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g (s n)))
      _ (Lp.memLp (chartL2 I g a b hη hηa hηb u))).mpr
      (hlimu.congr' (Eventually.of_forall fun n =>
        (eLpNorm_congr_ae ((hin n).sub EventuallyEq.rfl)).symm))
    simpa only [Lp.toLp_coeFn] using h
  have houtput : Tendsto (fun n => chartL2 I g a b hη hηa hηb
      (negativeSmoothEmbedding C g (positiveTestOperator A g q hm R (s n))))
      atTop (𝓝 (chartL2 I g a b hη hηa hηb f)) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm
      (fun n => chartL2 I g a b hη hηa hηb
        (negativeSmoothEmbedding C g (positiveTestOperator A g q hm R (s n))))
      _ (Lp.memLp (chartL2 I g a b hη hηa hηb f))).mpr
      (hlimf.congr' (Eventually.of_forall fun n =>
        (eLpNorm_congr_ae ((hout n).sub EventuallyEq.rfl)).symm))
    simpa only [Lp.toLp_coeFn] using h
  refine ⟨s,?_,?_⟩
  · exact LocalizedReconstruction.tendsto_of_chart_tendsto I g a b hη hηa hηb _ u
      (Eventually.of_forall hfix) hu hinput
  · exact LocalizedReconstruction.tendsto_of_chart_tendsto I g a b hη hηa hηb _ f
      (Eventually.of_forall fun n => positiveChartTest_output_fixed A g q hm R a b (ψE n)
        (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 hη (he n)) hf houtput


set_option backward.isDefEq.respectTransparency false in
/-- On an actual chart-supported reference weak pair, genuine mollification,
Green-derived conjugation, inverse density and original reconstruction yield
an actual sequence of smooth original graph approximants. -/
theorem positive_reference_graph_approximation_on_chart
    (a b : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    (u : PositiveL2Space C g) (f : NegativeL2Space C g)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) hη u = u)
    (hf : multiplierL2 I (riemannianVolumeMeasure I M g) hη f = f)
    (huK : ∀ᵐ y ∂(volume : Measure EuStd), y ∉ K → chartL2 I g a b hη hηa hηb u y = 0)
    (hfK : ∀ᵐ y ∂(volume : Measure EuStd), y ∉ K → chartL2 I g a b hη hηa hηb f y = 0)
    (huf : (u,f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => negativeSmoothEmbedding C g (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  obtain ⟨U,hU,hKU,hUΩ,aT,bT,haT,hbT,hw,hconj⟩ :=
    positive_reference_chart_preparation g q hm hq a b hη hηa hηb hK hΩ hKΩ hΩdom hone huf
  have hUd := hUΩ.trans hΩdom
  obtain ⟨ε₀,hε₀,L,hL,hLU,_,hres⟩ :=
    UnweightedGraphAdapter.exists_unweighted_local_graph_mollification volume
      (positivePrincipalCoefficient (C := C) g q a b)
      (positiveZerothCoefficient (geometricForms g q hm hq) g q a b) aT bT dirs
      hK hU hKU (fun j => (haT j).contDiffOn) hbT.contDiffOn
      ((contDiffOn_chartWeight (C := C) g a b).mono hUd)
      (fun y hy => chartWeight_pos (C := C) g a b (hUd hy)) hconj
      (Lp.memLp (chartL2 I g a b hη hηa hηb u))
      (Lp.memLp (chartL2 I g a b hη hηa hηb f)) huK hfK hw
      DifferentialGeometry.Analysis.Sobolev.mollifier_smooth
      DifferentialGeometry.Analysis.Sobolev.mollifier_compactSupport
      DifferentialGeometry.Analysis.Sobolev.mollifier_nonneg
      DifferentialGeometry.Analysis.Sobolev.mollifier_integral_eq_one
  let ψ := fun ε x => compactExtension hL hU hLU (fun y => (chartWeight g a y)⁻¹) x •
    L2ApproximateIdentity.mollify volume (DifferentialGeometry.Analysis.Sobolev.mollifier
      (d := Module.finrank ℝ E4)) ε
      (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb u y) x
  have hevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε₀ := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε he using ⟨hε,he⟩
  obtain ⟨ε,hε,hεall⟩ := Filter.exists_seq_forall_of_frequently hevent.frequently
  apply positive_original_graph_approximation_of_chart_sequence g q hm hq a b hη hηa hηb
    hUd (fun y hy => hone y (hUΩ hy)) u f hu hf (fun n => ψ (ε n))
  · intro n
    exact (hres.1 (ε n) (hεall n).1 (hεall n).2).1
  · intro n
    exact (hres.1 (ε n) (hεall n).1 (hεall n).2).2.2.1
  · intro n
    exact (hres.1 (ε n) (hεall n).1 (hεall n).2).2.1.trans hLU
  · exact hres.2.1.comp hε
  · exact hres.2.2.comp hε

open WeakLocalization4 CutoffSupport4
set_option backward.isDefEq.respectTransparency false in
/-- Actual local positive reference graph approximation. All chart cutoffs,
compact support buffers, extended coefficients, weighted distribution laws,
and Euclidean approximants are constructed from the original weak graph. -/
theorem positive_reference_localized_graph_approximation
    (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (u : PositiveL2Space C g) (f : NegativeL2Space C g)
    (huf : (u,f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop
        (𝓝 (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u)) ∧
      Tendsto (fun n => negativeSmoothEmbedding C g (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n))) atTop
        (𝓝 (multiplierL2 I (riemannianVolumeMeasure I M g) hχ f +
          positiveCutoffSymbolL2 g q hm hq hχ u)) := by
  obtain ⟨γ,hγ,hγa,hγb,hγχ,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I a b χ hχa hχb
  obtain ⟨η,hη,hηa,hηb,hηγ,hK,Ω,hΩ,hKΩ,hΩdom,hone⟩ :=
    exists_outer_cutoff_chart_region (C := C) a b γ hγa hγb
  have hηχ : ∀ x ∈ tsupport χ, η x = 1 := by
    intro x hx
    apply hηγ x
    apply subset_tsupport
    change γ x ≠ 0
    rw [hγχ.self_of_nhdsSet x hx]
    exact one_ne_zero
  obtain ⟨hu,hf⟩ := positiveLocalizedPair_fixed g q hm hq hχ hη hηχ u f
  have hsupport := positiveLocalizedPair_chart_ae_zero g q hm hq a b hχ hγ hη
    hγa hγb hηa hηb hγχ.self_of_nhdsSet hηγ u f
  apply positive_reference_graph_approximation_on_chart g q hm hq a b hη hηa hηb
    hK hΩ hKΩ hΩdom hone _ _ hu hf
  · exact hsupport.mono fun y hy hn => (hy hn).1
  · exact hsupport.mono fun y hy hn => (hy hn).2
  · exact plusTransposeGraph_cutoff g q hm hq hχ (geometricForms g q hm hq)
      (geometricForms_regularity g q hm hq) u f huf

end IndexTheory.Index.Spin4.PositiveReferenceAssembly4
