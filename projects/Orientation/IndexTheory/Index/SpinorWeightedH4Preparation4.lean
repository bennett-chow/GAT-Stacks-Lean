import IndexTheory.Index.SpinorH4ChartDerivatives4
import IndexTheory.Index.LocalWeightFourthJets
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256

namespace IndexTheory.Index.WeightedFourthJetAssembly
open MeasureTheory Filter Set
open FirstOrderGraphMollification WeightedFirstOrderDistribution
open scoped ContDiff Topology ENNReal
variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "dirs" => (fun j : Fin n => EuclideanSpace.single j (1 : ℝ))
/-- Assemble compatible actual ordinary Lp weighted jets through order four
for both sides of the SAME local first-order equation. The given weight is only
locally smooth; the actual weak equation is transported along the chosen AE
value representatives, and the compact-test conjugation is unchanged. -/
theorem assemble
    (a : Fin n → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin n → Lp V 2 (volume : Measure E))
    (Urr : Fin n → Fin n → Lp V 2 (volume : Measure E))
    (Urrr : Fin n → Fin n → Fin n → Lp V 2 (volume : Measure E))
    (Urrrr : Fin n → Fin n → Fin n → Fin n → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E)) (Fj : Fin n → Lp W 2 (volume : Measure E))
    (Frr : Fin n → Fin n → Lp W 2 (volume : Measure E))
    (Frrr : Fin n → Fin n → Fin n → Lp W 2 (volume : Measure E))
    (Frrrr : Fin n → Fin n → Fin n → Fin n → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ)
    (hU2 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ)
    (hF2 : ∀ i j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ)
    (hU3 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Urrr i j k y)) (fun y => L (Urr i j y)) Set.univ)
    (hF3 : ∀ i j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Frrr i j k y)) (fun y => L (Frr i j y)) Set.univ)
    (hU4 : ∀ i j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Urrrr i j k l y)) (fun y => L (Urrr i j k y)) Set.univ)
    (hF4 : ∀ i j k l (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Frrrr i j k l y)) (fun y => L (Frrr i j k y)) Set.univ)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (huK : ∀ᵐ y ∂volume, y ∉ K → U y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K → F y = 0)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hprep :
      ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
        ∃ (aT : Fin n → E → V →L[ℝ] W)
          (bT : E → V →L[ℝ] W),
          (∀ j, ContDiff ℝ ∞ (aT j)) ∧ ContDiff ℝ ∞ bT ∧
          WeakEquationOn volume O aT bT dirs (fun y => w y • U y) (fun y => w y • F y) ∧
          ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
            firstOrder aT bT dirs (fun y => w y • ψ y) =
              fun y => w y • firstOrder a
                b dirs ψ y) :
    (∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ) ∧
    (∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ) ∧
    (∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ) ∧
    (∀ i j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ) ∧
    (∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Urrr i j k y)) (fun y => L (Urr i j y)) Set.univ) ∧
    (∀ i j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Frrr i j k y)) (fun y => L (Frr i j y)) Set.univ) ∧
    (∀ i j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Urrrr i j k l y)) (fun y => L (Urrr i j k y)) Set.univ) ∧
    (∀ i j k l (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Frrrr i j k l y)) (fun y => L (Frrr i j k y)) Set.univ) ∧
    ∃ (WU : Lp V 2 (volume : Measure E))
      (WUj : Fin n → Lp V 2 (volume : Measure E))
      (WUrr : Fin n → Fin n → Lp V 2 (volume : Measure E))
      (WUrrr : Fin n → Fin n → Fin n → Lp V 2 (volume : Measure E))
      (WUrrrr : Fin n → Fin n → Fin n → Fin n → Lp V 2 (volume : Measure E))
      (WF : Lp W 2 (volume : Measure E))
      (WFj : Fin n → Lp W 2 (volume : Measure E))
      (WFrr : Fin n → Fin n → Lp W 2 (volume : Measure E))
      (WFrrr : Fin n → Fin n → Fin n → Lp W 2 (volume : Measure E))
      (WFrrrr : Fin n → Fin n → Fin n → Fin n → Lp W 2 (volume : Measure E)),
      (⇑WU : E → V) =ᵐ[volume] (fun y => w y • U y) ∧
      (⇑WF : E → W) =ᵐ[volume] (fun y => w y • F y) ∧
      (∀ j, (⇑(WUj j) : E → V) =ᵐ[volume]
        fun y => fderiv ℝ w y (dirs j) • U y + w y • Uj j y) ∧
      (∀ j, (⇑(WFj j) : E → W) =ᵐ[volume]
        fun y => fderiv ℝ w y (dirs j) • F y + w y • Fj j y) ∧
      (∀ i j, (⇑(WUrr i j) : E → V) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ w z (dirs i)) y (dirs j) • U y
          + fderiv ℝ w y (dirs i) • Uj j y
          + fderiv ℝ w y (dirs j) • Uj i y
          + w y • Urr i j y) ∧
      (∀ i j, (⇑(WFrr i j) : E → W) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ w z (dirs i)) y (dirs j) • F y
          + fderiv ℝ w y (dirs i) • Fj j y
          + fderiv ℝ w y (dirs j) • Fj i y
          + w y • Frr i j y) ∧
      (∀ i j k, (⇑(WUrrr i j k) : E → V) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (fun x => fderiv ℝ w x (dirs i)) z (dirs j)) y (dirs k) • U y
          + fderiv ℝ (fun z => fderiv ℝ w z (dirs i)) y (dirs j) • Uj k y
          + fderiv ℝ (fun z => fderiv ℝ w z (dirs i)) y (dirs k) • Uj j y
          + fderiv ℝ w y (dirs i) • Urr j k y
          + fderiv ℝ (fun z => fderiv ℝ w z (dirs j)) y (dirs k) • Uj i y
          + fderiv ℝ w y (dirs j) • Urr i k y
          + fderiv ℝ w y (dirs k) • Urr i j y + w y • Urrr i j k y) ∧
      (∀ i j k, (⇑(WFrrr i j k) : E → W) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (fun x => fderiv ℝ w x (dirs i)) z (dirs j)) y (dirs k) • F y
          + fderiv ℝ (fun z => fderiv ℝ w z (dirs i)) y (dirs j) • Fj k y
          + fderiv ℝ (fun z => fderiv ℝ w z (dirs i)) y (dirs k) • Fj j y
          + fderiv ℝ w y (dirs i) • Frr j k y
          + fderiv ℝ (fun z => fderiv ℝ w z (dirs j)) y (dirs k) • Fj i y
          + fderiv ℝ w y (dirs j) • Frr i k y
          + fderiv ℝ w y (dirs k) • Frr i j y + w y • Frrr i j k y) ∧
      (∀ i j k l, (⇑(WUrrrr i j k l) : E → V) =ᵐ[volume]
        LocalWeightFourthJets.fourthProduct i j k l w U Uj Urr Urrr Urrrr) ∧
      (∀ i j k l, (⇑(WFrrrr i j k l) : E → W) =ᵐ[volume]
        LocalWeightFourthJets.fourthProduct i j k l w F Fj Frr Frrr Frrrr) ∧
      (∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUj j y)) (fun y => L (WU y)) Set.univ) ∧
      (∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFj j y)) (fun y => L (WF y)) Set.univ) ∧
      (∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUrr i j y)) (fun y => L (WUj i y)) Set.univ) ∧
      (∀ i j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFrr i j y)) (fun y => L (WFj i y)) Set.univ) ∧
      (∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun y => L (WUrrr i j k y)) (fun y => L (WUrr i j y)) Set.univ) ∧
      (∀ i j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun y => L (WFrrr i j k y)) (fun y => L (WFrr i j y)) Set.univ) ∧
      (∀ i j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
        (fun y => L (WUrrrr i j k l y)) (fun y => L (WUrrr i j k y)) Set.univ) ∧
      (∀ i j k l (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
        (fun y => L (WFrrrr i j k l y)) (fun y => L (WFrrr i j k y)) Set.univ) ∧
      (∀ᵐ y ∂volume, y ∉ K → WU y = 0) ∧
      (∀ᵐ y ∂volume, y ∉ K → WF y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WUj j y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WFj j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WUrr i j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WFrr i j y = 0) ∧
      (∀ i j k, ∀ᵐ y ∂volume, y ∉ K → WUrrr i j k y = 0) ∧
      (∀ i j k, ∀ᵐ y ∂volume, y ∉ K → WFrrr i j k y = 0) ∧
      (∀ i j k l, ∀ᵐ y ∂volume, y ∉ K → WUrrrr i j k l y = 0) ∧
      (∀ i j k l, ∀ᵐ y ∂volume, y ∉ K → WFrrrr i j k l y = 0) ∧
      ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
        ∃ (aT : Fin n → E → V →L[ℝ] W)
          (bT : E → V →L[ℝ] W),
          (∀ j, ContDiff ℝ ∞ (aT j)) ∧ ContDiff ℝ ∞ bT ∧
          WeakEquationOn volume O aT bT dirs WU WF ∧
          ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
            firstOrder aT bT dirs (fun y => w y • ψ y) =
              fun y => w y • firstOrder a
                b dirs ψ y := by
  have hUweighted := LocalWeightFourthJets.exists_weighted_fourth_jets
    U Uj Urr Urrr Urrrr hU hU2 hU3 hU4 hK hΩ hKΩ huK hw
  obtain ⟨WU,WUj,WUrr,WUrrr,WUrrrr,hWUeq,hWUjeq,hWUrreq,hWUrrreq,hWUrrrreq,
    hWU,hWU2,hWU3,hWU4,hWUK,hWUjK,hWUrrK,hWUrrrK,hWUrrrrK⟩ := hUweighted
  have hFweighted := LocalWeightFourthJets.exists_weighted_fourth_jets
    F Fj Frr Frrr Frrrr hF hF2 hF3 hF4 hK hΩ hKΩ hfK hw
  obtain ⟨WF,WFj,WFrr,WFrrr,WFrrrr,hWFeq,hWFjeq,hWFrreq,hWFrrreq,hWFrrrreq,
    hWF,hWF2,hWF3,hWF4,hWFK,hWFjK,hWFrrK,hWFrrrK,hWFrrrrK⟩ := hFweighted
  obtain ⟨O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ := hprep
  exact ⟨hU,hF,hU2,hF2,hU3,hF3,hU4,hF4,
    WU,WUj,WUrr,WUrrr,WUrrrr,WF,WFj,WFrr,WFrrr,WFrrrr,
    hWUeq,hWFeq,hWUjeq,hWFjeq,hWUrreq,hWFrreq,hWUrrreq,hWFrrreq,hWUrrrreq,hWFrrrreq,
    hWU,hWF,hWU2,hWF2,hWU3,hWF3,hWU4,hWF4,
    hWUK,hWFK,hWUjK,hWFjK,hWUrrK,hWFrrK,hWUrrrK,hWFrrrK,hWUrrrrK,hWFrrrrK,
    O,hO,hKO,hOΩ,aT,bT,haT,hbT,
    WeakEquationAETransport.weakEquationOn_congr_ae volume O aT bT dirs
      hWUeq.symm hWFeq.symm hEq,hconj⟩
end IndexTheory.Index.WeightedFourthJetAssembly


noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.WeightedH4Preparation4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1ChartDerivatives4 H2ChartDerivatives4 H3ChartDerivatives4 H4ChartDerivatives4
open HermitianSectionH2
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

theorem positive_reference_weighted_h4_preparation
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
    let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
    let Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
    let Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
    let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))
    let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f))
    let Urrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j k => positiveThirdDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
    let Frrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j k => negativeThirdDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
    let Urrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j k l => positiveFourthDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (dirs l) u
    let Frrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j k l => negativeFourthDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (dirs l) f
    (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ) ∧
    (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ) ∧
    (∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ) ∧
    (∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ) ∧
    (∀ i j k (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Urrr i j k y)) (fun y => L (Urr i j y)) Set.univ) ∧
    (∀ i j k (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Frrr i j k y)) (fun y => L (Frr i j y)) Set.univ) ∧
    (∀ i j k l (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Urrrr i j k l y)) (fun y => L (Urrr i j k y)) Set.univ) ∧
    (∀ i j k l (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Frrrr i j k l y)) (fun y => L (Frrr i j k y)) Set.univ) ∧
    ∃ (WU : Lp positiveSpinors 2 (volume : Measure EuStd))
      (WUj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WUrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WUrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WUrrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WF : Lp negativeSpinors 2 (volume : Measure EuStd))
      (WFj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WFrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WFrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WFrrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd)),
      (⇑WU : EuStd → positiveSpinors) =ᵐ[volume] (fun y => (chartWeight g c) y • U y) ∧
      (⇑WF : EuStd → negativeSpinors) =ᵐ[volume] (fun y => (chartWeight g c) y • F y) ∧
      (∀ j, (⇑(WUj j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • U y + (chartWeight g c) y • Uj j y) ∧
      (∀ j, (⇑(WFj j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • F y + (chartWeight g c) y • Fj j y) ∧
      (∀ i j, (⇑(WUrr i j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • U y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Uj j y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Uj i y
          + (chartWeight g c) y • Urr i j y) ∧
      (∀ i j, (⇑(WFrr i j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • F y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Fj j y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Fj i y
          + (chartWeight g c) y • Frr i j y) ∧
      (∀ i j k, (⇑(WUrrr i j k) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (fun x => fderiv ℝ (chartWeight g c) x (dirs i)) z (dirs j)) y (dirs k) • U y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • Uj k y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs k) • Uj j y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Urr j k y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs j)) y (dirs k) • Uj i y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Urr i k y
          + fderiv ℝ (chartWeight g c) y (dirs k) • Urr i j y + (chartWeight g c) y • Urrr i j k y) ∧
      (∀ i j k, (⇑(WFrrr i j k) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (fun x => fderiv ℝ (chartWeight g c) x (dirs i)) z (dirs j)) y (dirs k) • F y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • Fj k y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs k) • Fj j y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Frr j k y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs j)) y (dirs k) • Fj i y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Frr i k y
          + fderiv ℝ (chartWeight g c) y (dirs k) • Frr i j y + (chartWeight g c) y • Frrr i j k y) ∧
      (∀ i j k l, (⇑(WUrrrr i j k l) : EuStd → positiveSpinors) =ᵐ[volume]
        LocalWeightFourthJets.fourthProduct i j k l (chartWeight g c) U Uj Urr Urrr Urrrr) ∧
      (∀ i j k l, (⇑(WFrrrr i j k l) : EuStd → negativeSpinors) =ᵐ[volume]
        LocalWeightFourthJets.fourthProduct i j k l (chartWeight g c) F Fj Frr Frrr Frrrr) ∧
      (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUj j y)) (fun y => L (WU y)) Set.univ) ∧
      (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFj j y)) (fun y => L (WF y)) Set.univ) ∧
      (∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUrr i j y)) (fun y => L (WUj i y)) Set.univ) ∧
      (∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFrr i j y)) (fun y => L (WFj i y)) Set.univ) ∧
      (∀ i j k (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun y => L (WUrrr i j k y)) (fun y => L (WUrr i j y)) Set.univ) ∧
      (∀ i j k (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun y => L (WFrrr i j k y)) (fun y => L (WFrr i j y)) Set.univ) ∧
      (∀ i j k l (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
        (fun y => L (WUrrrr i j k l y)) (fun y => L (WUrrr i j k y)) Set.univ) ∧
      (∀ i j k l (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
        (fun y => L (WFrrrr i j k l y)) (fun y => L (WFrrr i j k y)) Set.univ) ∧
      (∀ᵐ y ∂volume, y ∉ K → WU y = 0) ∧
      (∀ᵐ y ∂volume, y ∉ K → WF y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WUj j y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WFj j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WUrr i j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WFrr i j y = 0) ∧
      (∀ i j k, ∀ᵐ y ∂volume, y ∉ K → WUrrr i j k y = 0) ∧
      (∀ i j k, ∀ᵐ y ∂volume, y ∉ K → WFrrr i j k y = 0) ∧
      (∀ i j k l, ∀ᵐ y ∂volume, y ∉ K → WUrrrr i j k l y = 0) ∧
      (∀ i j k l, ∀ᵐ y ∂volume, y ∉ K → WFrrrr i j k l y = 0) ∧
      ∃ O : Set EuStd, IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
        ∃ (aT : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors)
          (bT : EuStd → positiveSpinors →L[ℝ] negativeSpinors),
          (∀ j, ContDiff ℝ ∞ (aT j)) ∧ ContDiff ℝ ∞ bT ∧
          WeakEquationOn volume O aT bT dirs WU WF ∧
          ∀ ψ : EuStd → positiveSpinors, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
            firstOrder aT bT dirs (fun y => (chartWeight g c) y • ψ y) =
              fun y => (chartWeight g c) y • firstOrder (positivePrincipalCoefficient (C := C) g q c d)
                (positiveZerothCoefficient A g q c d) dirs ψ y := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  let Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))
  let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f))
  let Urrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j k => positiveThirdDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  let Frrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j k => negativeThirdDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  let Urrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fun i j k l => positiveFourthDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (dirs l) u
  let Frrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fun i j k l => negativeFourthDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (dirs l) f
  have hU : ∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ :=
    fun j => positiveDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  have hF : ∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ :=
    fun j => negativeDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  have hU2 : ∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ :=
    fun i j => positiveSecondDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) A R j (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))
  have hF2 : ∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ :=
    fun i j => negativeSecondDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) A R j (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f))
  have hU3 : ∀ i j k (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Urrr i j k y)) (fun y => L (Urr i j y)) Set.univ :=
    fun i j k => positiveThirdDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) k (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  have hF3 : ∀ i j k (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Frrr i j k y)) (fun y => L (Frr i j y)) Set.univ :=
    fun i j k => negativeThirdDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) k (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  have hU4 : ∀ i j k l (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Urrrr i j k l y)) (fun y => L (Urrr i j k y)) Set.univ :=
    fun i j k l => positiveFourthDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) l u
  have hF4 : ∀ i j k l (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Frrrr i j k l y)) (fun y => L (Frrr i j k y)) Set.univ :=
    fun i j k l => negativeFourthDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) l f
  have hw : ContDiffOn ℝ ∞ (chartWeight g c) Ω :=
    (contDiffOn_chartWeight (C := C) g c d).mono hΩdom
  have hprep :=
    PositiveReferenceAssembly4.positive_reference_chart_preparation (C := C) g q hm hq c d η.contMDiff hc hd
      hK hΩ hKΩ hΩdom hone huf
  exact WeightedFourthJetAssembly.assemble
    (positivePrincipalCoefficient (C := C) g q c d) (positiveZerothCoefficient A g q c d)
    U Uj Urr Urrr Urrrr F Fj Frr Frrr Frrrr hU hF hU2 hF2 hU3 hF3 hU4 hF4 hK hΩ hKΩ huK hfK hw hprep


theorem negative_reference_weighted_h4_preparation
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
    let Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    let Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
    let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))
    let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f))
    let Urrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j k => negativeThirdDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    let Frrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j k => positiveThirdDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
    let Urrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j k l => negativeFourthDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (dirs l) u
    let Frrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j k l => positiveFourthDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (dirs l) f
    (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ) ∧
    (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ) ∧
    (∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ) ∧
    (∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ) ∧
    (∀ i j k (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Urrr i j k y)) (fun y => L (Urr i j y)) Set.univ) ∧
    (∀ i j k (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Frrr i j k y)) (fun y => L (Frr i j y)) Set.univ) ∧
    (∀ i j k l (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Urrrr i j k l y)) (fun y => L (Urrr i j k y)) Set.univ) ∧
    (∀ i j k l (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Frrrr i j k l y)) (fun y => L (Frrr i j k y)) Set.univ) ∧
    ∃ (WU : Lp negativeSpinors 2 (volume : Measure EuStd))
      (WUj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WUrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WUrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WUrrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WF : Lp positiveSpinors 2 (volume : Measure EuStd))
      (WFj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WFrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WFrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WFrrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd)),
      (⇑WU : EuStd → negativeSpinors) =ᵐ[volume] (fun y => (chartWeight g c) y • U y) ∧
      (⇑WF : EuStd → positiveSpinors) =ᵐ[volume] (fun y => (chartWeight g c) y • F y) ∧
      (∀ j, (⇑(WUj j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • U y + (chartWeight g c) y • Uj j y) ∧
      (∀ j, (⇑(WFj j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • F y + (chartWeight g c) y • Fj j y) ∧
      (∀ i j, (⇑(WUrr i j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • U y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Uj j y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Uj i y
          + (chartWeight g c) y • Urr i j y) ∧
      (∀ i j, (⇑(WFrr i j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • F y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Fj j y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Fj i y
          + (chartWeight g c) y • Frr i j y) ∧
      (∀ i j k, (⇑(WUrrr i j k) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (fun x => fderiv ℝ (chartWeight g c) x (dirs i)) z (dirs j)) y (dirs k) • U y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • Uj k y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs k) • Uj j y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Urr j k y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs j)) y (dirs k) • Uj i y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Urr i k y
          + fderiv ℝ (chartWeight g c) y (dirs k) • Urr i j y + (chartWeight g c) y • Urrr i j k y) ∧
      (∀ i j k, (⇑(WFrrr i j k) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (fun x => fderiv ℝ (chartWeight g c) x (dirs i)) z (dirs j)) y (dirs k) • F y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • Fj k y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs k) • Fj j y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Frr j k y
          + fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs j)) y (dirs k) • Fj i y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Frr i k y
          + fderiv ℝ (chartWeight g c) y (dirs k) • Frr i j y + (chartWeight g c) y • Frrr i j k y) ∧
      (∀ i j k l, (⇑(WUrrrr i j k l) : EuStd → negativeSpinors) =ᵐ[volume]
        LocalWeightFourthJets.fourthProduct i j k l (chartWeight g c) U Uj Urr Urrr Urrrr) ∧
      (∀ i j k l, (⇑(WFrrrr i j k l) : EuStd → positiveSpinors) =ᵐ[volume]
        LocalWeightFourthJets.fourthProduct i j k l (chartWeight g c) F Fj Frr Frrr Frrrr) ∧
      (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUj j y)) (fun y => L (WU y)) Set.univ) ∧
      (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFj j y)) (fun y => L (WF y)) Set.univ) ∧
      (∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUrr i j y)) (fun y => L (WUj i y)) Set.univ) ∧
      (∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFrr i j y)) (fun y => L (WFj i y)) Set.univ) ∧
      (∀ i j k (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun y => L (WUrrr i j k y)) (fun y => L (WUrr i j y)) Set.univ) ∧
      (∀ i j k (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun y => L (WFrrr i j k y)) (fun y => L (WFrr i j y)) Set.univ) ∧
      (∀ i j k l (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
        (fun y => L (WUrrrr i j k l y)) (fun y => L (WUrrr i j k y)) Set.univ) ∧
      (∀ i j k l (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
        (fun y => L (WFrrrr i j k l y)) (fun y => L (WFrrr i j k y)) Set.univ) ∧
      (∀ᵐ y ∂volume, y ∉ K → WU y = 0) ∧
      (∀ᵐ y ∂volume, y ∉ K → WF y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WUj j y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WFj j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WUrr i j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WFrr i j y = 0) ∧
      (∀ i j k, ∀ᵐ y ∂volume, y ∉ K → WUrrr i j k y = 0) ∧
      (∀ i j k, ∀ᵐ y ∂volume, y ∉ K → WFrrr i j k y = 0) ∧
      (∀ i j k l, ∀ᵐ y ∂volume, y ∉ K → WUrrrr i j k l y = 0) ∧
      (∀ i j k l, ∀ᵐ y ∂volume, y ∉ K → WFrrrr i j k l y = 0) ∧
      ∃ O : Set EuStd, IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
        ∃ (aT : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors)
          (bT : EuStd → negativeSpinors →L[ℝ] positiveSpinors),
          (∀ j, ContDiff ℝ ∞ (aT j)) ∧ ContDiff ℝ ∞ bT ∧
          WeakEquationOn volume O aT bT dirs WU WF ∧
          ∀ ψ : EuStd → negativeSpinors, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
            firstOrder aT bT dirs (fun y => (chartWeight g c) y • ψ y) =
              fun y => (chartWeight g c) y • firstOrder (negativePrincipalCoefficient (C := C) g q c d)
                (negativeZerothCoefficient A g q c d) dirs ψ y := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  let Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))
  let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f))
  let Urrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j k => negativeThirdDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  let Frrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j k => positiveThirdDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  let Urrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fun i j k l => negativeFourthDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (dirs l) u
  let Frrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fun i j k l => positiveFourthDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) (dirs l) f
  have hU : ∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ :=
    fun j => negativeDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  have hF : ∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ :=
    fun j => positiveDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  have hU2 : ∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ :=
    fun i j => negativeSecondDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) A R j (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))
  have hF2 : ∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ :=
    fun i j => positiveSecondDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) A R j (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f))
  have hU3 : ∀ i j k (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Urrr i j k y)) (fun y => L (Urr i j y)) Set.univ :=
    fun i j k => negativeThirdDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) k (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  have hF3 : ∀ i j k (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (Frrr i j k y)) (fun y => L (Frr i j y)) Set.univ :=
    fun i j k => positiveThirdDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) k (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  have hU4 : ∀ i j k l (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Urrrr i j k l y)) (fun y => L (Urrr i j k y)) Set.univ :=
    fun i j k l => negativeFourthDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) l u
  have hF4 : ∀ i j k l (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (Frrrr i j k l y)) (fun y => L (Frrr i j k y)) Set.univ :=
    fun i j k l => positiveFourthDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) (dirs k) l f
  have hw : ContDiffOn ℝ ∞ (chartWeight g c) Ω :=
    (contDiffOn_chartWeight (C := C) g c d).mono hΩdom
  have hprep :=
    LocalReferenceAssembly4.negative_reference_chart_preparation (C := C) g q hm hq c d η.contMDiff hc hd
      hK hΩ hKΩ hΩdom hone huf
  exact WeightedFourthJetAssembly.assemble
    (negativePrincipalCoefficient (C := C) g q c d) (negativeZerothCoefficient A g q c d)
    U Uj Urr Urrr Urrrr F Fj Frr Frrr Frrrr hU hF hU2 hF2 hU3 hF3 hU4 hF4 hK hΩ hKΩ huK hfK hw hprep

end IndexTheory.Index.Spin4.WeightedH4Preparation4
