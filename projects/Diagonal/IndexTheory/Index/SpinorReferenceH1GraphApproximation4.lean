import IndexTheory.Index.SpinorWeightedH1Preparation4
import IndexTheory.Index.SpinorChartH1GraphReconstruction4
import IndexTheory.Index.UnweightedH1GraphAdapter
import IndexTheory.Index.SpinorZeroOrderH1Bound4

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceH1GraphApproximation4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1ChartDerivatives4 WeightedH1Preparation4 ChartH1GraphReconstruction4
open scoped Manifold ContDiff Topology ENNReal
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
original H1 spaces. All weak first jets, density products, compact coefficient
extensions and four-family approximants are constructed internally. -/
theorem positive_reference_h1_graph_approximation_on_chart
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (inclusion I g ρ a b ha hb u) = inclusion I g ρ a b ha hb u)
    (hf : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (inclusion I g ρ a b ha hb f) = inclusion I g ρ a b ha hb f)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f) y = 0)
    (huf : (inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) u
  let Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) f
  obtain ⟨hU,hF,WU,WUj,WF,WFj,hWUeq,hWFeq,hWUjeq,hWFjeq,hWU,hWF,
      _,_,_,_,O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ :=
    positive_reference_weighted_h1_preparation g q hm hq ρ a b ha hb c d η hc hd
      hK hΩ hKΩ hΩdom hone u f huK hfK huf
  have hOdom := hOΩ.trans hΩdom
  obtain ⟨L,hL,hLO,_,ψ,hψ,hv,hvj,hfval,hfj⟩ :=
    UnweightedH1GraphAdapter.exists_unweighted_local_h1_graph_sequence
      (positivePrincipalCoefficient (C := C) g q c d) aT
      (positiveZerothCoefficient A g q c d) bT hK hO hKO
      (fun j => (haT j).contDiffOn) hbT.contDiffOn
      ((contDiffOn_chartWeight (C := C) g c d).mono hOdom)
      (fun y hy => chartWeight_pos (C := C) g c d (hOdom hy)) hconj
      U WU Uj WUj F WF Fj WFj hU hF hWU hWF huK hfK
      hWUeq hWFeq hWUjeq hWFjeq hEq
      DifferentialGeometry.Analysis.Sobolev.mollifier_smooth
      DifferentialGeometry.Analysis.Sobolev.mollifier_compactSupport
      DifferentialGeometry.Analysis.Sobolev.mollifier_nonneg
      DifferentialGeometry.Analysis.Sobolev.mollifier_integral_eq_one
  exact positive_h1_graph_of_chart_sequence A g q hm R ρ a b ha hb c d η hc hd
    hOdom (fun y hy => hone y (hOΩ hy)) u f hu hf Uj Fj ψ
    (fun n => (hψ n).1) (fun n => (hψ n).2.1)
    (fun n => (hψ n).2.2.1.trans hLO) hv hvj hfval hfj

/-- Actual reference weak graph on a supported chart admits ONE sequence of
original smooth spinors converging with its actual Dirac image in the SAME
original H1 spaces. All weak first jets, density products, compact coefficient
extensions and four-family approximants are constructed internally. -/
theorem negative_reference_h1_graph_approximation_on_chart
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (inclusion I g ρ a b ha hb u) = inclusion I g ρ a b ha hb u)
    (hf : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (inclusion I g ρ a b ha hb f) = inclusion I g ρ a b ha hb f)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f) y = 0)
    (huf : (inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) u
  let Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) f
  obtain ⟨hU,hF,WU,WUj,WF,WFj,hWUeq,hWFeq,hWUjeq,hWFjeq,hWU,hWF,
      _,_,_,_,O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ :=
    negative_reference_weighted_h1_preparation g q hm hq ρ a b ha hb c d η hc hd
      hK hΩ hKΩ hΩdom hone u f huK hfK huf
  have hOdom := hOΩ.trans hΩdom
  obtain ⟨L,hL,hLO,_,ψ,hψ,hv,hvj,hfval,hfj⟩ :=
    UnweightedH1GraphAdapter.exists_unweighted_local_h1_graph_sequence
      (negativePrincipalCoefficient (C := C) g q c d) aT
      (negativeZerothCoefficient A g q c d) bT hK hO hKO
      (fun j => (haT j).contDiffOn) hbT.contDiffOn
      ((contDiffOn_chartWeight (C := C) g c d).mono hOdom)
      (fun y hy => chartWeight_pos (C := C) g c d (hOdom hy)) hconj
      U WU Uj WUj F WF Fj WFj hU hF hWU hWF huK hfK
      hWUeq hWFeq hWUjeq hWFjeq hEq
      DifferentialGeometry.Analysis.Sobolev.mollifier_smooth
      DifferentialGeometry.Analysis.Sobolev.mollifier_compactSupport
      DifferentialGeometry.Analysis.Sobolev.mollifier_nonneg
      DifferentialGeometry.Analysis.Sobolev.mollifier_integral_eq_one
  exact negative_h1_graph_of_chart_sequence A g q hm R ρ a b ha hb c d η hc hd
    hOdom (fun y hy => hone y (hOΩ hy)) u f hu hf Uj Fj ψ
    (fun n => (hψ n).1) (fun n => (hψ n).2.1)
    (fun n => (hψ n).2.2.1.trans hLO) hv hvj hfval hfj

open ZeroOrderH1Four WeakLocalization4 CutoffSupport4 HermitianScalarMultiplier ChartCutoffCompatibility4

set_option maxHeartbeats 12000000 in
/-- Localize BOTH original H1 graph entries using the constructed completed
scalar and Clifford maps, then produce one original smooth H1 graph sequence.
The original L2 commuting laws determine the localized entries exactly. -/
theorem positive_reference_localized_h1_graph_approximation
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fχ : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      inclusion I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb u) ∧
      inclusion I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb f) +
          positiveCutoffSymbolL2 g q hm hq hχ (inclusion I g ρ a b ha hb u) ∧
      ∃ s : ℕ → PositiveSmoothL2 C g,
        Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 uχ) ∧
        Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator
          (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
            atTop (𝓝 fχ) := by
  obtain ⟨_,_,T,⟨_,hTi,_⟩,_⟩ := exists_unique_positiveScalarH1 g q hm hq ρ a b ha hb hχ
  obtain ⟨_,_,S,⟨_,hSi,_⟩,_⟩ := exists_unique_negativeScalarH1 g q hm hq ρ a b ha hb hχ
  obtain ⟨_,_,B,⟨_,hBi,_⟩,_⟩ := exists_unique_positiveCutoffSymbolH1 g q hm hq ρ a b ha hb hχ
  let uχ := T u
  let fχ := S f + B u
  have hui : inclusion I g ρ a b ha hb uχ =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb u) := hTi u
  have hfi : inclusion I g ρ a b ha hb fχ =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb f) +
        positiveCutoffSymbolL2 g q hm hq hχ (inclusion I g ρ a b ha hb u) := by
    exact ((inclusion I g ρ a b ha hb).map_add (S f) (B u)).trans
      (congrArg₂ (· + ·) (hSi f) (hBi u))
  refine ⟨uχ,fχ,hui,hfi,?_⟩
  obtain ⟨γ,hγ,hγc,hγd,hγχ,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ hχc hχd
  obtain ⟨η,hη,hηc,hηd,hηγ,hK,Ω,hΩ,hKΩ,hΩdom,hone⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d γ hγc hγd
  have hηχ : ∀ x ∈ tsupport χ, η x = 1 := by
    intro x hx
    apply hηγ x
    apply subset_tsupport
    change γ x ≠ 0
    rw [hγχ.self_of_nhdsSet x hx]
    exact one_ne_zero
  obtain ⟨hu,hf⟩ := positiveLocalizedPair_fixed g q hm hq hχ hη hηχ
    (inclusion I g ρ a b ha hb u) (inclusion I g ρ a b ha hb f)
  have hs := positiveLocalizedPair_chart_ae_zero g q hm hq c d hχ hγ hη
    hγc hγd hηc hηd hγχ.self_of_nhdsSet hηγ
    (inclusion I g ρ a b ha hb u) (inclusion I g ρ a b ha hb f)
  apply positive_reference_h1_graph_approximation_on_chart g q hm hq ρ a b ha hb
    c d ⟨η,hη⟩ hηc hηd hK hΩ hKΩ hΩdom hone uχ fχ
  · simpa only [hui] using hu
  · simpa only [hfi] using hf
  · simpa only [hui] using hs.mono (fun y hy hn => (hy hn).1)
  · simpa only [hfi] using hs.mono (fun y hy hn => (hy hn).2)
  · rw [hui,hfi]
    exact plusTransposeGraph_cutoff g q hm hq hχ (geometricForms g q hm hq)
      (geometricForms_regularity g q hm hq) _ _ huf

set_option maxHeartbeats 12000000 in
/-- Localize BOTH original H1 graph entries using the constructed completed
scalar and Clifford maps, then produce one original smooth H1 graph sequence.
The original L2 commuting laws determine the localized entries exactly. -/
theorem negative_reference_localized_h1_graph_approximation
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fχ : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      inclusion I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb u) ∧
      inclusion I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb f) +
          negativeCutoffSymbolL2 g q hm hq hχ (inclusion I g ρ a b ha hb u) ∧
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 uχ) ∧
        Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator
          (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
            atTop (𝓝 fχ) := by
  obtain ⟨_,_,T,⟨_,hTi,_⟩,_⟩ := exists_unique_negativeScalarH1 g q hm hq ρ a b ha hb hχ
  obtain ⟨_,_,S,⟨_,hSi,_⟩,_⟩ := exists_unique_positiveScalarH1 g q hm hq ρ a b ha hb hχ
  obtain ⟨_,_,B,⟨_,hBi,_⟩,_⟩ := exists_unique_negativeCutoffSymbolH1 g q hm hq ρ a b ha hb hχ
  let uχ := T u
  let fχ := S f + B u
  have hui : inclusion I g ρ a b ha hb uχ =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb u) := hTi u
  have hfi : inclusion I g ρ a b ha hb fχ =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb f) +
        negativeCutoffSymbolL2 g q hm hq hχ (inclusion I g ρ a b ha hb u) := by
    exact ((inclusion I g ρ a b ha hb).map_add (S f) (B u)).trans
      (congrArg₂ (· + ·) (hSi f) (hBi u))
  refine ⟨uχ,fχ,hui,hfi,?_⟩
  obtain ⟨γ,hγ,hγc,hγd,hγχ,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ hχc hχd
  obtain ⟨η,hη,hηc,hηd,hηγ,hK,Ω,hΩ,hKΩ,hΩdom,hone⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d γ hγc hγd
  have hηχ : ∀ x ∈ tsupport χ, η x = 1 := by
    intro x hx
    apply hηγ x
    apply subset_tsupport
    change γ x ≠ 0
    rw [hγχ.self_of_nhdsSet x hx]
    exact one_ne_zero
  obtain ⟨hu,hf⟩ := negativeLocalizedPair_fixed g q hm hq hχ hη hηχ
    (inclusion I g ρ a b ha hb u) (inclusion I g ρ a b ha hb f)
  have hs := negativeLocalizedPair_chart_ae_zero g q hm hq c d hχ hγ hη
    hγc hγd hηc hηd hγχ.self_of_nhdsSet hηγ
    (inclusion I g ρ a b ha hb u) (inclusion I g ρ a b ha hb f)
  apply negative_reference_h1_graph_approximation_on_chart g q hm hq ρ a b ha hb
    c d ⟨η,hη⟩ hηc hηd hK hΩ hKΩ hΩdom hone uχ fχ
  · simpa only [hui] using hu
  · simpa only [hfi] using hf
  · simpa only [hui] using hs.mono (fun y hy hn => (hy hn).1)
  · simpa only [hfi] using hs.mono (fun y hy hn => (hy hn).2)
  · rw [hui,hfi]
    exact minusTransposeGraph_cutoff g q hm hq hχ (geometricForms g q hm hq)
      (geometricForms_regularity g q hm hq) _ _ huf

/-- Every reference weak pair with BOTH entries in the unchanged original
H1 spaces admits a single original smooth graph sequence converging in H1 on
both sides. Local H1 membership, supports, weak jets and all approximants are
constructed; the actual partition cancels every Clifford correction. -/
theorem positive_reference_h1_graph_approximation
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  classical
  have hsum (x : M) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  choose uj fj hui hfi s hs hDs using fun j =>
    positive_reference_localized_h1_graph_approximation g q hm hq ρ a b ha hb
      (a j) (b j) (ρ j).contMDiff (ha j) (hb j) u f huf
  have hsu : ∑ j, uj j = u := by
    apply inclusion_injective I g ρ a b ha hb
    rw [map_sum]
    simp_rw [hui]
    exact sum_multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I
      (riemannianVolumeMeasure I M g) (fun j => ρ j) (fun j => (ρ j).contMDiff) hsum _
  have hsf : ∑ j, fj j = f := by
    apply inclusion_injective I g ρ a b ha hb
    rw [map_sum]
    simp_rw [hfi]
    exact plusTransposeGraph_partition_sum g q hm hq (geometricForms g q hm hq)
      (geometricForms_regularity g q hm hq) (fun j => ρ j) (fun j => (ρ j).contMDiff)
      hsum _ _ huf
  refine ⟨fun n => ∑ j, s j n,?_,?_⟩
  · have hh := tendsto_finsetSum Finset.univ (fun j _ => hs j)
    rw [hsu] at hh
    simpa only [map_sum] using hh
  · have hh := tendsto_finsetSum Finset.univ (fun j _ => hDs j)
    rw [hsf] at hh
    simpa only [map_sum] using hh

/-- Every reference weak pair with BOTH entries in the unchanged original
H1 spaces admits a single original smooth graph sequence converging in H1 on
both sides. Local H1 membership, supports, weak jets and all approximants are
constructed; the actual partition cancels every Clifford correction. -/
theorem negative_reference_h1_graph_approximation
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  classical
  have hsum (x : M) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  choose uj fj hui hfi s hs hDs using fun j =>
    negative_reference_localized_h1_graph_approximation g q hm hq ρ a b ha hb
      (a j) (b j) (ρ j).contMDiff (ha j) (hb j) u f huf
  have hsu : ∑ j, uj j = u := by
    apply inclusion_injective I g ρ a b ha hb
    rw [map_sum]
    simp_rw [hui]
    exact sum_multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I
      (riemannianVolumeMeasure I M g) (fun j => ρ j) (fun j => (ρ j).contMDiff) hsum _
  have hsf : ∑ j, fj j = f := by
    apply inclusion_injective I g ρ a b ha hb
    rw [map_sum]
    simp_rw [hfi]
    exact minusTransposeGraph_partition_sum g q hm hq (geometricForms g q hm hq)
      (geometricForms_regularity g q hm hq) (fun j => ρ j) (fun j => (ρ j).contMDiff)
      hsum _ _ huf
  refine ⟨fun n => ∑ j, s j n,?_,?_⟩
  · have hh := tendsto_finsetSum Finset.univ (fun j _ => hs j)
    rw [hsu] at hh
    simpa only [map_sum] using hh
  · have hh := tendsto_finsetSum Finset.univ (fun j _ => hDs j)
    rw [hsf] at hh
    simpa only [map_sum] using hh

end IndexTheory.Index.Spin4.ReferenceH1GraphApproximation4
