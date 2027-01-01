import IndexTheory.Index.SpinorWeightedH4Preparation4
import IndexTheory.Index.SpinorChartH4GraphReconstruction4
import IndexTheory.Index.UnweightedH4GraphAdapter
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceH4ChartComposition4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1ChartDerivatives4 H2ChartDerivatives4 H3ChartDerivatives4 H4ChartDerivatives4 WeightedH4Preparation4 ChartH4GraphReconstruction4
open scoped Manifold ContDiff Topology ENNReal
private theorem exists_positive_sequence_below {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧ ∀ n, 0 < ε n ∧ ε n < r := by
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < r :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)
  exact Filter.exists_seq_forall_of_frequently hevent.frequently

private def firstWeakFamily {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U0 : Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {U1 : Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (_h : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (U1 i x)) (fun x => L (U0 x)) Set.univ) :
    Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := U1

private def secondWeakFamily {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U0 : Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {U1 : Fin n → Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (_h : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U1 i j x)) (fun x => L (U0 i x)) Set.univ) :
    Fin n → Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := U1

private def thirdWeakFamily {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U0 : Fin n → Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {U1 : Fin n → Fin n → Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (_h : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U1 i j k x)) (fun x => L (U0 i j x)) Set.univ) :
    Fin n → Fin n → Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := U1

private def fourthWeakFamily {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U0 : Fin n → Fin n → Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {U1 : Fin n → Fin n → Fin n → Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (_h : ∀ i j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (U1 i j k l x)) (fun x => L (U0 i j k x)) Set.univ) :
    Fin n → Fin n → Fin n → Fin n → Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := U1

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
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
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual reference weak graph on a supported chart admits ONE sequence of
original smooth spinors converging with its actual Dirac image in the SAME
original H4 spaces. All weak first, ordered second, third and fourth jets, density products, compact coefficient
extensions and ten-family approximants are constructed internally. -/
theorem negative_reference_h4_graph_approximation_on_chart
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) = HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    (hf : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) = HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  have hprep := negative_reference_weighted_h4_preparation (C := C)
    g q hm hq ρ a b ha hb c d η hc hd hK hΩ hKΩ hΩdom hone u f huK hfK huf
  have hU := hprep.1
  have prepRest1 := hprep.2
  have hF := prepRest1.1
  have prepRest2 := prepRest1.2
  have hU2 := prepRest2.1
  have prepRest3 := prepRest2.2
  have hF2 := prepRest3.1
  have prepRest4 := prepRest3.2
  have hU3 := prepRest4.1
  have prepRest5 := prepRest4.2
  have hF3 := prepRest5.1
  have prepRest6 := prepRest5.2
  have hU4 := prepRest6.1
  have prepRest7 := prepRest6.2
  have hF4 := prepRest7.1
  have prepRest8 := prepRest7.2
  let WU := prepRest8.choose
  have prepRest9 := prepRest8.choose_spec
  let WUj := prepRest9.choose
  have prepRest10 := prepRest9.choose_spec
  let WUrr := prepRest10.choose
  have prepRest11 := prepRest10.choose_spec
  let WUrrr := prepRest11.choose
  have prepRest12 := prepRest11.choose_spec
  let WUrrrr := prepRest12.choose
  have prepRest13 := prepRest12.choose_spec
  let WF := prepRest13.choose
  have prepRest14 := prepRest13.choose_spec
  let WFj := prepRest14.choose
  have prepRest15 := prepRest14.choose_spec
  let WFrr := prepRest15.choose
  have prepRest16 := prepRest15.choose_spec
  let WFrrr := prepRest16.choose
  have prepRest17 := prepRest16.choose_spec
  let WFrrrr := prepRest17.choose
  have prepRest18 := prepRest17.choose_spec
  have hWUeq := prepRest18.1
  have prepRest19 := prepRest18.2
  have hWFeq := prepRest19.1
  have prepRest20 := prepRest19.2
  have hWUjeq := prepRest20.1
  have prepRest21 := prepRest20.2
  have hWFjeq := prepRest21.1
  have prepRest22 := prepRest21.2
  have hWUrreq := prepRest22.1
  have prepRest23 := prepRest22.2
  have hWFrreq := prepRest23.1
  have prepRest24 := prepRest23.2
  have prepRest25 := prepRest24.2
  have prepRest26 := prepRest25.2
  have prepRest27 := prepRest26.2
  have prepRest28 := prepRest27.2
  have hWU := prepRest28.1
  have prepRest29 := prepRest28.2
  have hWF := prepRest29.1
  have prepRest30 := prepRest29.2
  have hWU2 := prepRest30.1
  have prepRest31 := prepRest30.2
  have hWF2 := prepRest31.1
  have prepRest32 := prepRest31.2
  have hWU3 := prepRest32.1
  have prepRest33 := prepRest32.2
  have hWF3 := prepRest33.1
  have prepRest34 := prepRest33.2
  have hWU4 := prepRest34.1
  have prepRest35 := prepRest34.2
  have hWF4 := prepRest35.1
  have prepRest36 := prepRest35.2
  have prepRest37 := prepRest36.2
  have prepRest38 := prepRest37.2
  have prepRest39 := prepRest38.2
  have prepRest40 := prepRest39.2
  have prepRest41 := prepRest40.2
  have prepRest42 := prepRest41.2
  have prepRest43 := prepRest42.2
  have prepRest44 := prepRest43.2
  have prepRest45 := prepRest44.2
  have prepRest46 := prepRest45.2
  let O := prepRest46.choose
  have prepRest47 := prepRest46.choose_spec
  have hO := prepRest47.1
  have prepRest48 := prepRest47.2
  have hKO := prepRest48.1
  have prepRest49 := prepRest48.2
  have hOΩ := prepRest49.1
  have prepRest50 := prepRest49.2
  let aT := prepRest50.choose
  have prepRest51 := prepRest50.choose_spec
  let bT := prepRest51.choose
  have prepRest52 := prepRest51.choose_spec
  have haT := prepRest52.1
  have prepRest53 := prepRest52.2
  have hbT := prepRest53.1
  have prepRest54 := prepRest53.2
  have hEq := prepRest54.1
  have prepRest55 := prepRest54.2
  have hconj := prepRest55
  have hOdom := hOΩ.trans hΩdom
  have hunweighted := UnweightedH4GraphAdapter.exists_unweighted_local_h4_graph_mollification
      (d := Module.finrank ℝ E4) (V := negativeSpinors) (W := positiveSpinors)
      (w := chartWeight g c) (ρ := DifferentialGeometry.Analysis.Sobolev.mollifier)
      (negativePrincipalCoefficient (C := C) g q c d) aT
      (negativeZerothCoefficient A g q c d) bT hK hO hKO
      (fun j => (haT j).contDiffOn) hbT.contDiffOn
      ((contDiffOn_chartWeight (C := C) g c d).mono hOdom)
      (fun y hy => chartWeight_pos (C := C) g c d (hOdom hy)) hconj
      U WU _ WUj _ WUrr _ WUrrr _ WUrrrr F WF _ WFj _ WFrr _ WFrrr _ WFrrrr
      hU hF hWU hWF hU2 hF2 hWU2 hWF2 hU3 hF3 hWU3 hWF3 hU4 hF4 hWU4 hWF4 huK hfK
      hWUeq hWFeq hWUjeq hWFjeq hWUrreq hWFrreq hEq
      DifferentialGeometry.Analysis.Sobolev.mollifier_smooth
      DifferentialGeometry.Analysis.Sobolev.mollifier_compactSupport
      DifferentialGeometry.Analysis.Sobolev.mollifier_nonneg
      DifferentialGeometry.Analysis.Sobolev.mollifier_integral_eq_one
  let ε₀ := hunweighted.choose
  have unweightRest1 := hunweighted.choose_spec
  have hε₀ := unweightRest1.1
  have unweightRest2 := unweightRest1.2
  let L := unweightRest2.choose
  have unweightRest3 := unweightRest2.choose_spec
  let hL := unweightRest3.choose
  have unweightRest4 := unweightRest3.choose_spec
  let hLO := unweightRest4.choose
  have unweightRest5 := unweightRest4.choose_spec
  have unweightRest6 := unweightRest5.2
  have ht := unweightRest6.1
  have unweightRest7 := unweightRest6.2
  have hv := unweightRest7.1
  have unweightRest8 := unweightRest7.2
  have hvj := unweightRest8.1
  have unweightRest9 := unweightRest8.2
  have hvrr := unweightRest9.1
  have unweightRest10 := unweightRest9.2
  have hvrrr := unweightRest10.1
  have unweightRest11 := unweightRest10.2
  have hvrrrr := unweightRest11.1
  have unweightRest12 := unweightRest11.2
  have hfval := unweightRest12.1
  have unweightRest13 := unweightRest12.2
  have hfj := unweightRest13.1
  have unweightRest14 := unweightRest13.2
  have hfrr := unweightRest14.1
  have unweightRest15 := unweightRest14.2
  have hfrrr := unweightRest15.1
  have unweightRest16 := unweightRest15.2
  have hfrrrr := unweightRest16
  have hseq := exists_positive_sequence_below hε₀
  let ε := hseq.choose
  have hε := hseq.choose_spec.1
  have hεall := hseq.choose_spec.2
  let ψ := fun n x => CoefficientExtension.compactExtension hL hO hLO
      (fun y => (chartWeight g c y)⁻¹) x •
    L2ApproximateIdentity.mollify volume DifferentialGeometry.Analysis.Sobolev.mollifier (ε n) WU x
  have hψ (n) := ht (ε n) (hεall n).1 (hεall n).2
  have hconvert := negative_h4_graph_of_chart_sequence (C := C) A g q hm R hq ρ a b ha hb c d η hc hd
    hOdom (fun y hy => hone y (hOΩ hy)) u f hu hf
  let Uj := firstWeakFamily hU
  let Fj := firstWeakFamily hF
  let Urr := secondWeakFamily hU2
  let Frr := secondWeakFamily hF2
  let Urrr := thirdWeakFamily hU3
  let Frrr := thirdWeakFamily hF3
  let Urrrr := fourthWeakFamily hU4
  let Frrrr := fourthWeakFamily hF4
  have hfinal0 := hconvert Uj Fj Urr Frr Urrr Urrrr Frrr Frrrr ψ
  have hfinal1 := hfinal0 (fun n => (hψ n).1) (fun n => (hψ n).2.1)
    (fun n => (hψ n).2.2.1.trans hLO)
  have hv0 := hv.comp hε
  have hfinal2 := hfinal1 hv0
  have limit3 := fun j => (hvj j).comp hε
  have hfinal3 := hfinal2 limit3
  have limit4 := fun i j => (hvrr i j).comp hε
  have hfinal4 := hfinal3 limit4
  have limit5 := fun i j k => (hvrrr i j k).comp hε
  have hfinal5 := hfinal4 limit5
  have limit6 := fun i j k l => (hvrrrr i j k l).comp hε
  have hfinal6 := hfinal5 limit6
  have limit7 := hfval.comp hε
  have hfinal7 := hfinal6 limit7
  have limit8 := fun j => (hfj j).comp hε
  have hfinal8 := hfinal7 limit8
  have limit9 := fun i j => (hfrr i j).comp hε
  have hfinal9 := hfinal8 limit9
  have limit10 := fun i j k => (hfrrr i j k).comp hε
  have hfinal10 := hfinal9 limit10
  have limit11 := fun i j k l => (hfrrrr i j k l).comp hε
  have hfinal11 := hfinal10 limit11
  exact hfinal11


end IndexTheory.Index.Spin4.ReferenceH4ChartComposition4
