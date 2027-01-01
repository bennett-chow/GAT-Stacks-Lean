import IndexTheory.Index.SpinorWeightedH3Preparation4
import IndexTheory.Index.SpinorChartH3GraphReconstruction4
import IndexTheory.Index.UnweightedH3GraphAdapter
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 700000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceH3ChartComposition4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH3 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1ChartDerivatives4 H2ChartDerivatives4 H3ChartDerivatives4 WeightedH3Preparation4 ChartH3GraphReconstruction4
open scoped Manifold ContDiff Topology ENNReal
private theorem exists_positive_sequence_below {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧ ∀ n, 0 < ε n ∧ ε n < r := by
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < r :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)
  exact Filter.exists_seq_forall_of_frequently hevent.frequently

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
original H3 spaces. All weak first, ordered second and ordered third jets, density products, compact coefficient
extensions and eight-family approximants are constructed internally. -/
theorem positive_reference_h3_graph_approximation_on_chart
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) = HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
    (hf : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) = HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  have hprep := positive_reference_weighted_h3_preparation (C := C)
    g q hm hq ρ a b ha hb c d η hc hd hK hΩ hKΩ hΩdom hone u f huK hfK huf
  obtain ⟨hU,hF,hU2,hF2,hU3,hF3,WU,WUj,WUrr,WUrrr,WF,WFj,WFrr,WFrrr,
    hWUeq,hWFeq,hWUjeq,hWFjeq,hWUrreq,hWFrreq,_,_,hWU,hWF,hWU2,hWF2,hWU3,hWF3,
    _,_,_,_,_,_,_,_,O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ := hprep
  have hOdom := hOΩ.trans hΩdom
  have hunweighted := UnweightedH3GraphAdapter.exists_unweighted_local_h3_graph_mollification
      (d := Module.finrank ℝ E4) (V := positiveSpinors) (W := negativeSpinors)
      (w := chartWeight g c) (ρ := DifferentialGeometry.Analysis.Sobolev.mollifier)
      (positivePrincipalCoefficient (C := C) g q c d) aT
      (positiveZerothCoefficient A g q c d) bT hK hO hKO
      (fun j => (haT j).contDiffOn) hbT.contDiffOn
      ((contDiffOn_chartWeight (C := C) g c d).mono hOdom)
      (fun y hy => chartWeight_pos (C := C) g c d (hOdom hy)) hconj
      U WU _ WUj _ WUrr _ WUrrr F WF _ WFj _ WFrr _ WFrrr
      hU hF hWU hWF hU2 hF2 hWU2 hWF2 hU3 hF3 hWU3 hWF3 huK hfK
      hWUeq hWFeq hWUjeq hWFjeq hWUrreq hWFrreq hEq
      DifferentialGeometry.Analysis.Sobolev.mollifier_smooth
      DifferentialGeometry.Analysis.Sobolev.mollifier_compactSupport
      DifferentialGeometry.Analysis.Sobolev.mollifier_nonneg
      DifferentialGeometry.Analysis.Sobolev.mollifier_integral_eq_one
  obtain ⟨ε₀,hε₀,L,hL,hLO,_,ht,hv,hvj,hvrr,hvrrr,hfval,hfj,hfrr,hfrrr⟩ := hunweighted
  have hseq := exists_positive_sequence_below hε₀
  let ε := hseq.choose
  have hε := hseq.choose_spec.1
  have hεall := hseq.choose_spec.2
  let ψ := fun n x => CoefficientExtension.compactExtension hL hO hLO
      (fun y => (chartWeight g c y)⁻¹) x •
    L2ApproximateIdentity.mollify volume DifferentialGeometry.Analysis.Sobolev.mollifier (ε n) WU x
  have hψ (n) := ht (ε n) (hεall n).1 (hεall n).2
  exact positive_h3_graph_of_chart_sequence A g q hm R hq ρ a b ha hb c d η hc hd
    hOdom (fun y hy => hone y (hOΩ hy)) u f hu hf _ _ _ _ _ _ ψ
    (fun n => (hψ n).1) (fun n => (hψ n).2.1)
    (fun n => (hψ n).2.2.1.trans hLO)
    (hv.comp hε) (fun j => (hvj j).comp hε) (fun i j => (hvrr i j).comp hε)
    (fun i j k => (hvrrr i j k).comp hε) (hfval.comp hε)
    (fun j => (hfj j).comp hε) (fun i j => (hfrr i j).comp hε)
    (fun i j k => (hfrrr i j k).comp hε)

/-- Actual reference weak graph on a supported chart admits ONE sequence of
original smooth spinors converging with its actual Dirac image in the SAME
original H3 spaces. All weak first, ordered second and ordered third jets, density products, compact coefficient
extensions and eight-family approximants are constructed internally. -/
theorem negative_reference_h3_graph_approximation_on_chart
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) = HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    (hf : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) = HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u, HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  have hprep := negative_reference_weighted_h3_preparation (C := C)
    g q hm hq ρ a b ha hb c d η hc hd hK hΩ hKΩ hΩdom hone u f huK hfK huf
  obtain ⟨hU,hF,hU2,hF2,hU3,hF3,WU,WUj,WUrr,WUrrr,WF,WFj,WFrr,WFrrr,
    hWUeq,hWFeq,hWUjeq,hWFjeq,hWUrreq,hWFrreq,_,_,hWU,hWF,hWU2,hWF2,hWU3,hWF3,
    _,_,_,_,_,_,_,_,O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ := hprep
  have hOdom := hOΩ.trans hΩdom
  have hunweighted := UnweightedH3GraphAdapter.exists_unweighted_local_h3_graph_mollification
      (d := Module.finrank ℝ E4) (V := negativeSpinors) (W := positiveSpinors)
      (w := chartWeight g c) (ρ := DifferentialGeometry.Analysis.Sobolev.mollifier)
      (negativePrincipalCoefficient (C := C) g q c d) aT
      (negativeZerothCoefficient A g q c d) bT hK hO hKO
      (fun j => (haT j).contDiffOn) hbT.contDiffOn
      ((contDiffOn_chartWeight (C := C) g c d).mono hOdom)
      (fun y hy => chartWeight_pos (C := C) g c d (hOdom hy)) hconj
      U WU _ WUj _ WUrr _ WUrrr F WF _ WFj _ WFrr _ WFrrr
      hU hF hWU hWF hU2 hF2 hWU2 hWF2 hU3 hF3 hWU3 hWF3 huK hfK
      hWUeq hWFeq hWUjeq hWFjeq hWUrreq hWFrreq hEq
      DifferentialGeometry.Analysis.Sobolev.mollifier_smooth
      DifferentialGeometry.Analysis.Sobolev.mollifier_compactSupport
      DifferentialGeometry.Analysis.Sobolev.mollifier_nonneg
      DifferentialGeometry.Analysis.Sobolev.mollifier_integral_eq_one
  obtain ⟨ε₀,hε₀,L,hL,hLO,_,ht,hv,hvj,hvrr,hvrrr,hfval,hfj,hfrr,hfrrr⟩ := hunweighted
  have hseq := exists_positive_sequence_below hε₀
  let ε := hseq.choose
  have hε := hseq.choose_spec.1
  have hεall := hseq.choose_spec.2
  let ψ := fun n x => CoefficientExtension.compactExtension hL hO hLO
      (fun y => (chartWeight g c y)⁻¹) x •
    L2ApproximateIdentity.mollify volume DifferentialGeometry.Analysis.Sobolev.mollifier (ε n) WU x
  have hψ (n) := ht (ε n) (hεall n).1 (hεall n).2
  exact negative_h3_graph_of_chart_sequence A g q hm R hq ρ a b ha hb c d η hc hd
    hOdom (fun y hy => hone y (hOΩ hy)) u f hu hf _ _ _ _ _ _ ψ
    (fun n => (hψ n).1) (fun n => (hψ n).2.1)
    (fun n => (hψ n).2.2.1.trans hLO)
    (hv.comp hε) (fun j => (hvj j).comp hε) (fun i j => (hvrr i j).comp hε)
    (fun i j k => (hvrrr i j k).comp hε) (hfval.comp hε)
    (fun j => (hfj j).comp hε) (fun i j => (hfrr i j).comp hε)
    (fun i j k => (hfrrr i j k).comp hε)

end IndexTheory.Index.Spin4.ReferenceH3ChartComposition4

#lint- only unusedArguments simpNF synTaut
