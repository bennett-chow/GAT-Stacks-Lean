import IndexTheory.Index.SpinorWeightedH2Preparation4
import IndexTheory.Index.SpinorChartH2GraphReconstruction4
import IndexTheory.Index.UnweightedH2GraphAdapter
import IndexTheory.Index.SpinorReferenceH2Localization4
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceH2GraphApproximation4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1ChartDerivatives4 H2ChartDerivatives4 WeightedH2Preparation4 ChartH2GraphReconstruction4
open ReferenceH2Localization4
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
original H2 spaces. All weak first and ordered second jets, density products, compact coefficient
extensions and six-family approximants are constructed internally. -/
theorem positive_reference_h2_graph_approximation_on_chart
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH2.inclusion I g ρ a b ha hb u) = HermitianSectionH2.inclusion I g ρ a b ha hb u)
    (hf : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH2.inclusion I g ρ a b ha hb f) = HermitianSectionH2.inclusion I g ρ a b ha hb f)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH2.inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 I g ρ a b ha hb u)
  let Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 I g ρ a b ha hb f)
  let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) u
  let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) f
  have hprep := positive_reference_weighted_h2_preparation (C := C)
    g q hm hq ρ a b ha hb c d η hc hd hK hΩ hKΩ hΩdom hone u f huK hfK huf
  obtain ⟨hU,hF,hU2,hF2,WU,WUj,WUrr,WF,WFj,WFrr,hWUeq,hWFeq,hWUjeq,hWFjeq,
    hWUrreq,hWFrreq,hWU,hWF,hWU2,hWF2,_,_,_,_,_,_,O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ := hprep
  have hOdom := hOΩ.trans hΩdom
  obtain ⟨L,hL,hLO,_,ψ,hψ,hv,hvj,hvrr,hfval,hfj,hfrr⟩ :=
    UnweightedH2GraphAdapter.exists_unweighted_local_h2_graph_sequence
      (positivePrincipalCoefficient (C := C) g q c d) aT
      (positiveZerothCoefficient A g q c d) bT hK hO hKO
      (fun j => (haT j).contDiffOn) hbT.contDiffOn
      ((contDiffOn_chartWeight (C := C) g c d).mono hOdom)
      (fun y hy => chartWeight_pos (C := C) g c d (hOdom hy)) hconj
      U WU Uj WUj Urr WUrr F WF Fj WFj Frr WFrr
      hU hF hWU hWF hU2 hF2 hWU2 hWF2 huK hfK
      hWUeq hWFeq hWUjeq hWFjeq hWUrreq hWFrreq hEq
      DifferentialGeometry.Analysis.Sobolev.mollifier_smooth
      DifferentialGeometry.Analysis.Sobolev.mollifier_compactSupport
      DifferentialGeometry.Analysis.Sobolev.mollifier_nonneg
      DifferentialGeometry.Analysis.Sobolev.mollifier_integral_eq_one
  exact positive_h2_graph_of_chart_sequence A g q hm R hq ρ a b ha hb c d η hc hd
    hOdom (fun y hy => hone y (hOΩ hy)) u f hu hf Uj Fj Urr Frr ψ
    (fun n => (hψ n).1) (fun n => (hψ n).2.1)
    (fun n => (hψ n).2.2.1.trans hLO) hv hvj hvrr hfval hfj hfrr

/-- Actual reference weak graph on a supported chart admits ONE sequence of
original smooth spinors converging with its actual Dirac image in the SAME
original H2 spaces. All weak first and ordered second jets, density products, compact coefficient
extensions and six-family approximants are constructed internally. -/
theorem negative_reference_h2_graph_approximation_on_chart
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH2.inclusion I g ρ a b ha hb u) = HermitianSectionH2.inclusion I g ρ a b ha hb u)
    (hf : HermitianScalarMultiplier.multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
      (HermitianSectionH2.inclusion I g ρ a b ha hb f) = HermitianSectionH2.inclusion I g ρ a b ha hb f)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH2.inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 I g ρ a b ha hb u)
  let Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 I g ρ a b ha hb f)
  let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) u
  let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) f
  have hprep := negative_reference_weighted_h2_preparation (C := C)
    g q hm hq ρ a b ha hb c d η hc hd hK hΩ hKΩ hΩdom hone u f huK hfK huf
  obtain ⟨hU,hF,hU2,hF2,WU,WUj,WUrr,WF,WFj,WFrr,hWUeq,hWFeq,hWUjeq,hWFjeq,
    hWUrreq,hWFrreq,hWU,hWF,hWU2,hWF2,_,_,_,_,_,_,O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ := hprep
  have hOdom := hOΩ.trans hΩdom
  obtain ⟨L,hL,hLO,_,ψ,hψ,hv,hvj,hvrr,hfval,hfj,hfrr⟩ :=
    UnweightedH2GraphAdapter.exists_unweighted_local_h2_graph_sequence
      (negativePrincipalCoefficient (C := C) g q c d) aT
      (negativeZerothCoefficient A g q c d) bT hK hO hKO
      (fun j => (haT j).contDiffOn) hbT.contDiffOn
      ((contDiffOn_chartWeight (C := C) g c d).mono hOdom)
      (fun y hy => chartWeight_pos (C := C) g c d (hOdom hy)) hconj
      U WU Uj WUj Urr WUrr F WF Fj WFj Frr WFrr
      hU hF hWU hWF hU2 hF2 hWU2 hWF2 huK hfK
      hWUeq hWFeq hWUjeq hWFjeq hWUrreq hWFrreq hEq
      DifferentialGeometry.Analysis.Sobolev.mollifier_smooth
      DifferentialGeometry.Analysis.Sobolev.mollifier_compactSupport
      DifferentialGeometry.Analysis.Sobolev.mollifier_nonneg
      DifferentialGeometry.Analysis.Sobolev.mollifier_integral_eq_one
  exact negative_h2_graph_of_chart_sequence A g q hm R hq ρ a b ha hb c d η hc hd
    hOdom (fun y hy => hone y (hOΩ hy)) u f hu hf Uj Fj Urr Frr ψ
    (fun n => (hψ n).1) (fun n => (hψ n).2.1)
    (fun n => (hψ n).2.2.1.trans hLO) hv hvj hvrr hfval hfj hfrr

open ZeroOrderH2Four WeakLocalization4 CutoffSupport4 HermitianScalarMultiplier ChartCutoffCompatibility4

set_option maxHeartbeats 12000000 in
/-- Localize BOTH original H2 graph entries using the constructed completed
scalar and Clifford maps, then produce one original smooth H2 graph sequence.
The original L2 commuting laws determine the localized entries exactly. -/
theorem positive_reference_localized_h2_graph_approximation
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u, HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fχ : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
      HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) +
          positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
      ∃ s : ℕ → PositiveSmoothL2 C g,
        Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 uχ) ∧
        Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator
          (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
            atTop (𝓝 fχ) := by
  have hp := exists_positive_localized_H2_pair (C := C) g q hm hq ρ a b ha hb hχ u f huf
  obtain ⟨uχ,fχ,hui,hfi,hlocal⟩ := hp
  refine ⟨uχ,fχ,hui,hfi,?_⟩
  have hnested := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ hχc hχd
  obtain ⟨γ,hγ,hγc,hγd,hγχ,_⟩ := hnested
  have houter := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d γ hγc hγd
  obtain ⟨η,hη,hηc,hηd,hηγ,hK,Ω,hΩ,hKΩ,hΩdom,hone⟩ := houter
  have hηχ : ∀ x ∈ tsupport χ, η x = 1 := by
    intro x hx
    apply hηγ x
    apply subset_tsupport
    change γ x ≠ 0
    rw [hγχ.self_of_nhdsSet x hx]
    exact one_ne_zero
  obtain ⟨hu,hf⟩ := positiveLocalizedPair_fixed g q hm hq hχ hη hηχ
    (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  have hs := positiveLocalizedPair_chart_ae_zero g q hm hq c d hχ hγ hη
    hγc hγd hηc hηd hγχ.self_of_nhdsSet hηγ
    (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  apply positive_reference_h2_graph_approximation_on_chart g q hm hq ρ a b ha hb
    c d ⟨η,hη⟩ hηc hηd hK hΩ hKΩ hΩdom hone uχ fχ
  · simpa only [hui] using hu
  · simpa only [hfi] using hf
  · simpa only [hui] using hs.mono (fun y hy hn => (hy hn).1)
  · simpa only [hfi] using hs.mono (fun y hy hn => (hy hn).2)
  · exact hlocal

set_option maxHeartbeats 12000000 in
/-- Localize BOTH original H2 graph entries using the constructed completed
scalar and Clifford maps, then produce one original smooth H2 graph sequence.
The original L2 commuting laws determine the localized entries exactly. -/
theorem negative_reference_localized_h2_graph_approximation
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u, HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fχ : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
      HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) +
          negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 uχ) ∧
        Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator
          (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
            atTop (𝓝 fχ) := by
  have hp := exists_negative_localized_H2_pair (C := C) g q hm hq ρ a b ha hb hχ u f huf
  obtain ⟨uχ,fχ,hui,hfi,hlocal⟩ := hp
  refine ⟨uχ,fχ,hui,hfi,?_⟩
  have hnested := NestedChartCutoff.exists_nested_chart_cutoff
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ hχc hχd
  obtain ⟨γ,hγ,hγc,hγd,hγχ,_⟩ := hnested
  have houter := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d γ hγc hγd
  obtain ⟨η,hη,hηc,hηd,hηγ,hK,Ω,hΩ,hKΩ,hΩdom,hone⟩ := houter
  have hηχ : ∀ x ∈ tsupport χ, η x = 1 := by
    intro x hx
    apply hηγ x
    apply subset_tsupport
    change γ x ≠ 0
    rw [hγχ.self_of_nhdsSet x hx]
    exact one_ne_zero
  obtain ⟨hu,hf⟩ := negativeLocalizedPair_fixed g q hm hq hχ hη hηχ
    (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  have hs := negativeLocalizedPair_chart_ae_zero g q hm hq c d hχ hγ hη
    hγc hγd hηc hηd hγχ.self_of_nhdsSet hηγ
    (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  apply negative_reference_h2_graph_approximation_on_chart g q hm hq ρ a b ha hb
    c d ⟨η,hη⟩ hηc hηd hK hΩ hKΩ hΩdom hone uχ fχ
  · simpa only [hui] using hu
  · simpa only [hfi] using hf
  · simpa only [hui] using hs.mono (fun y hy hn => (hy hn).1)
  · simpa only [hfi] using hs.mono (fun y hy hn => (hy hn).2)
  · exact hlocal

/-- Every reference weak pair with BOTH entries in the unchanged original
H2 spaces admits a single original smooth graph sequence converging in H2 on
both sides. Local H2 membership, supports, weak jets and all approximants are
constructed; the actual partition cancels every Clifford correction. -/
theorem positive_reference_h2_graph_approximation
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH2.inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  apply positive_finite_H2_graph_assembly g q hm hq ρ a b ha hb u f huf
  intro j
  exact positive_reference_localized_h2_graph_approximation g q hm hq ρ a b ha hb
    (a j) (b j) (ρ j).contMDiff (ha j) (hb j) u f huf

/-- Every reference weak pair with BOTH entries in the unchanged original
H2 spaces admits a single original smooth graph sequence converging in H2 on
both sides. Local H2 membership, supports, weak jets and all approximants are
constructed; the actual partition cancels every Clifford correction. -/
theorem negative_reference_h2_graph_approximation
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH2.inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  apply negative_finite_H2_graph_assembly g q hm hq ρ a b ha hb u f huf
  intro j
  exact negative_reference_localized_h2_graph_approximation g q hm hq ρ a b ha hb
    (a j) (b j) (ρ j).contMDiff (ha j) (hb j) u f huf

end IndexTheory.Index.Spin4.ReferenceH2GraphApproximation4

#lint- only unusedArguments simpNF synTaut
