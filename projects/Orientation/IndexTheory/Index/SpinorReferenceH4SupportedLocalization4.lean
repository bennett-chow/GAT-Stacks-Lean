import IndexTheory.Index.SpinorReferenceH4Localization4
import Mathlib.Tactic.Linter

set_option Elab.async false
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.ReferenceH4SupportedLocalization4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4
open BundleDiracComposition4
open ReferenceH4Localization4 ZeroOrderH4Four WeakLocalization4 CutoffSupport4 HermitianScalarMultiplier ChartCutoffCompatibility4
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
private theorem add_pair_property {P Q X Y : Type*}
    (ip : P → X) (iq : Q → Y) (x : X) (y : Y)
    (G S : X → Y → Prop)
    (hp : ∃ p q, ip p = x ∧ iq q = y ∧ G (ip p) (iq q)) (hs : S x y) :
    ∃ p q, ip p = x ∧ iq q = y ∧ G (ip p) (iq q) ∧ S (ip p) (iq q) := by
  obtain ⟨p,q,hp,hq,hG⟩ := hp
  refine ⟨p,q,hp,hq,hG,?_⟩
  exact (congrArg₂ S hp hq).mpr hs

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

/-- Select actual nested cutoffs and one common compact AE chart support for both localized original L2 entries. -/
private theorem exists_positive_L2_pair_support
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    ∃ (η : C^∞⟮I, M; ℝ⟯)
        (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
        (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
        (K Ω : Set EuStd),
        IsCompact K ∧ IsOpen Ω ∧ K ⊆ Ω ∧
        Ω ⊆ chartCoefficientDomain (C := C) c d ∧
        (∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1) ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) = multiplierL2 I (riemannianVolumeMeasure I M g) hχ u ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          ((multiplierL2 I (riemannianVolumeMeasure I M g) hχ f + positiveCutoffSymbolL2 g q hm hq hχ u)) = (multiplierL2 I (riemannianVolumeMeasure I M g) hχ f + positiveCutoffSymbolL2 g q hm hq hχ u) ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) y = 0) ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          ((multiplierL2 I (riemannianVolumeMeasure I M g) hχ f + positiveCutoffSymbolL2 g q hm hq hχ u)) y = 0) := by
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
    (u) (f)
  have hs := positiveLocalizedPair_chart_ae_zero g q hm hq c d hχ hγ hη
    hγc hγd hηc hηd hγχ.self_of_nhdsSet hηγ
    (u) (f)
  exact ⟨⟨η,hη⟩,hηc,hηd,_,Ω,hK,hΩ,hKΩ,hΩdom,hone,hu,hf,
    hs.mono (fun y hy hn => (hy hn).1),hs.mono (fun y hy hn => (hy hn).2)⟩



/-- Select actual nested cutoffs and one common compact AE chart support for both localized original L2 entries. -/
private theorem exists_negative_L2_pair_support
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    ∃ (η : C^∞⟮I, M; ℝ⟯)
        (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
        (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
        (K Ω : Set EuStd),
        IsCompact K ∧ IsOpen Ω ∧ K ⊆ Ω ∧
        Ω ⊆ chartCoefficientDomain (C := C) c d ∧
        (∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1) ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) = multiplierL2 I (riemannianVolumeMeasure I M g) hχ u ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          ((multiplierL2 I (riemannianVolumeMeasure I M g) hχ f + negativeCutoffSymbolL2 g q hm hq hχ u)) = (multiplierL2 I (riemannianVolumeMeasure I M g) hχ f + negativeCutoffSymbolL2 g q hm hq hχ u) ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) y = 0) ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          ((multiplierL2 I (riemannianVolumeMeasure I M g) hχ f + negativeCutoffSymbolL2 g q hm hq hχ u)) y = 0) := by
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
    (u) (f)
  have hs := negativeLocalizedPair_chart_ae_zero g q hm hq c d hχ hγ hη
    hγc hγd hηc hηd hγχ.self_of_nhdsSet hηγ
    (u) (f)
  exact ⟨⟨η,hη⟩,hηc,hηd,_,Ω,hK,hΩ,hKΩ,hΩdom,hone,hu,hf,
    hs.mono (fun y hy hn => (hy hn).1),hs.mono (fun y hy hn => (hy hn).2)⟩



/-- Construct the actual localized H4 pair and all common support data required by the on-chart graph theorem. No approximation or higher weak gain is assumed. -/
theorem exists_positive_supported_localized_H4_pair
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fχ : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) +
          positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
      (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ, HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ) ∈
        plusTransposeGraph (geometricForms g q hm hq) g q hm
          (geometricForms_regularity g q hm hq) ∧
      ∃ (η : C^∞⟮I, M; ℝ⟯)
        (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
        (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
        (K Ω : Set EuStd),
        IsCompact K ∧ IsOpen Ω ∧ K ⊆ Ω ∧
        Ω ⊆ chartCoefficientDomain (C := C) c d ∧
        (∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1) ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ) = HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ) = HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ) y = 0) ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ) y = 0) := by
  let ip := HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let iq := HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let S : PositiveL2Space C g → NegativeL2Space C g → Prop := fun u' f' =>
    ∃ (η : C^∞⟮I, M; ℝ⟯)
        (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
        (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
        (K Ω : Set EuStd),
        IsCompact K ∧ IsOpen Ω ∧ K ⊆ Ω ∧
        Ω ⊆ chartCoefficientDomain (C := C) c d ∧
        (∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1) ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (u') = u' ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (f') = f' ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (u') y = 0) ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (f') y = 0)
  exact add_pair_property ip iq
    (multiplierL2 I (riemannianVolumeMeasure I M g) hχ (ip u))
    (multiplierL2 I (riemannianVolumeMeasure I M g) hχ (iq f) + positiveCutoffSymbolL2 g q hm hq hχ (ip u))
    (fun x y => (x,y) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) S
    (exists_positive_localized_H4_pair (C := C) g q hm hq ρ a b ha hb hχ u f huf)
    (exists_positive_L2_pair_support g q hm hq c d hχ hχc hχd (ip u) (iq f))

/-- Construct the actual localized H4 pair and all common support data required by the on-chart graph theorem. No approximation or higher weak gain is assumed. -/
theorem exists_negative_supported_localized_H4_pair
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fχ : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) +
          negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
      (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ) ∈
        minusTransposeGraph (geometricForms g q hm hq) g q hm
          (geometricForms_regularity g q hm hq) ∧
      ∃ (η : C^∞⟮I, M; ℝ⟯)
        (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
        (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
        (K Ω : Set EuStd),
        IsCompact K ∧ IsOpen Ω ∧ K ⊆ Ω ∧
        Ω ⊆ chartCoefficientDomain (C := C) c d ∧
        (∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1) ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ) = HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ) = HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ) y = 0) ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ) y = 0) := by
  let ip := HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let iq := HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let S : NegativeL2Space C g → PositiveL2Space C g → Prop := fun u' f' =>
    ∃ (η : C^∞⟮I, M; ℝ⟯)
        (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
        (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
        (K Ω : Set EuStd),
        IsCompact K ∧ IsOpen Ω ∧ K ⊆ Ω ∧
        Ω ⊆ chartCoefficientDomain (C := C) c d ∧
        (∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1) ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (u') = u' ∧
        multiplierL2 I (riemannianVolumeMeasure I M g) η.contMDiff
          (f') = f' ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (u') y = 0) ∧
        (∀ᵐ y ∂volume, y ∉ K → chartL2 I g c d η.contMDiff hc hd
          (f') y = 0)
  exact add_pair_property ip iq
    (multiplierL2 I (riemannianVolumeMeasure I M g) hχ (ip u))
    (multiplierL2 I (riemannianVolumeMeasure I M g) hχ (iq f) + negativeCutoffSymbolL2 g q hm hq hχ (ip u))
    (fun x y => (x,y) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) S
    (exists_negative_localized_H4_pair (C := C) g q hm hq ρ a b ha hb hχ u f huf)
    (exists_negative_L2_pair_support g q hm hq c d hχ hχc hχd (ip u) (iq f))

end IndexTheory.Index.Spin4.ReferenceH4SupportedLocalization4

#lint- only unusedArguments simpNF synTaut
