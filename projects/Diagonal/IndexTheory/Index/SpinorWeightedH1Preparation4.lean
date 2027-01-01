import IndexTheory.Index.WeakCoefficientProduct
import IndexTheory.Index.WeakPartialSupport
import IndexTheory.Index.SpinorChartCoefficientExtension4
import IndexTheory.Index.SpinorH1ChartDerivatives4
import IndexTheory.Index.SpinorLocalReferenceGraphApproximation4
import IndexTheory.Index.SpinorPositiveLocalReferenceGraphApproximation4

/-! One actual weighted L2 value and all its actual first weak partials,
for a locally smooth real weight and a compactly AE-supported L2 value.
The original weight and its genuine derivative occur in the final AE formulas. -/

noncomputable section
namespace IndexTheory.Index.LocalWeightFirstJets
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open CoefficientExtension

variable {d : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- A single actual weighted value works for every first weak partial.
All weighted values and partials inherit the original compact AE support.
The weight need only be smooth on the supplied open neighborhood. -/
theorem exists_weighted_first_jets
    (U : Lp V 2 (volume : Measure E))
    (Ui : Fin d → Lp V 2 (volume : Measure E))
    (hweak : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui i x)) (fun x => L (U x)) Set.univ)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) :
    ∃ P : Lp V 2 (volume : Measure E), ∃ Q : Fin d → Lp V 2 (volume : Measure E),
      (⇑P =ᵐ[volume] fun x => w x • U x) ∧
      (∀ i, ⇑(Q i) =ᵐ[volume] fun x =>
        fderiv ℝ w x (dirs i) • U x + w x • Ui i x) ∧
      (∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
        (fun x => L (Q i x)) (fun x => L (P x)) Set.univ) ∧
      (∀ᵐ x ∂volume, x ∉ K → P x = 0) ∧
      (∀ i, ∀ᵐ x ∂volume, x ∉ K → Q i x = 0) := by
  let we := compactExtension hK hΩ hKΩ w
  have hwe : ContDiff ℝ ∞ we := contDiff_compactExtension hK hΩ hKΩ hw
  have hwec : HasCompactSupport we := hasCompactSupport_compactExtension hK hΩ hKΩ w
  let S : ℝ →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.lsmul ℝ ℝ
  let a : E → V →L[ℝ] V := S ∘ we
  have ha : ContDiff ℝ ∞ a := S.contDiff.comp hwe
  have hac : HasCompactSupport a := hwec.comp_left S.map_zero
  have hda (x v : E) : fderiv ℝ a x v = S (fderiv ℝ we x v) := by
    have h := (S.hasFDerivAt.comp x
      (hwe.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun T : E →L[ℝ] (V →L[ℝ] V) => T v) h
  have hUis (i : Fin d) : ∀ᵐ x ∂volume, x ∉ K → Ui i x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial i U (Ui i) (hweak i) hK.isClosed hUs
  have hval : (fun x => a x (U x)) =ᵐ[volume] fun x => w x • U x := by
    filter_upwards [hUs] with x hx
    change we x • U x = w x • U x
    by_cases hxK : x ∈ K
    · have he : we x = w x :=
        (compactExtension_eventuallyEq hK hΩ hKΩ w).self_of_nhdsSet hxK
      rw [he]
    · rw [hx hxK]
      simp
  have hderiv (i : Fin d) :
      (fun x => (fderiv ℝ a x (dirs i)) (U x) + a x (Ui i x)) =ᵐ[volume]
        fun x => fderiv ℝ w x (dirs i) • U x + w x • Ui i x := by
    filter_upwards [hUs, hUis i] with x hx hix
    rw [hda]
    change fderiv ℝ we x (dirs i) • U x + we x • Ui i x = _
    by_cases hxK : x ∈ K
    · have hd : fderiv ℝ we x = fderiv ℝ w x :=
        (fderiv_compactExtension_eventuallyEq hK hΩ hKΩ w).self_of_nhdsSet hxK
      have he : we x = w x :=
        (compactExtension_eventuallyEq hK hΩ hKΩ w).self_of_nhdsSet hxK
      rw [hd, he]
    · rw [hx hxK, hix hxK]
      simp
  have hp := FirstOrderWeakPartials.memLp_compact_coefficient_apply ha.continuous hac (Lp.memLp U)
  let P := hp.toLp (fun x => a x (U x))
  choose Pi Q hPi hQ hQi using fun i =>
    WeakCoefficientProduct.exists_coefficient_product_Lp i U (Ui i) (hweak i) ha hac
  have hPiP (i : Fin d) : Pi i = P := by
    apply Lp.ext
    exact (hPi i).trans hp.coeFn_toLp.symm
  have hPraw : ⇑P =ᵐ[volume] fun x => w x • U x := hp.coeFn_toLp.trans hval
  have hQraw (i : Fin d) : ⇑(Q i) =ᵐ[volume] fun x =>
      fderiv ℝ w x (dirs i) • U x + w x • Ui i x := (hQ i).trans (hderiv i)
  refine ⟨P, Q, hPraw, hQraw, ?_, ?_, ?_⟩
  · intro i
    simpa only [hPiP i] using hQi i
  · filter_upwards [hPraw, hUs] with x hx hu
    intro hxK
    rw [hx, hu hxK, smul_zero]
  · intro i
    filter_upwards [hQraw i, hUs, hUis i] with x hx hu hui
    intro hxK
    rw [hx, hu hxK, hui hxK]
    simp

end IndexTheory.Index.LocalWeightFirstJets

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.WeightedH1Preparation4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1ChartDerivatives4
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

/-- Original positive H1 graph entries yield the actual reference weighted chart
first jets, local weak equation, and smooth-test conjugation on one common
region. Weak derivatives and weighted L2 classes are constructed, not supplied.
The only support inputs concern the existing unweighted chartL2 values. -/
theorem positive_reference_weighted_h1_preparation
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f) y = 0)
    (huf : (inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    let U := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u)
    let F := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f)
    let Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) u
    let Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) f
    (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ) ∧
    (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ) ∧
    ∃ (WU : Lp positiveSpinors 2 (volume : Measure EuStd))
      (WUj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WF : Lp negativeSpinors 2 (volume : Measure EuStd))
      (WFj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd)),
      (⇑WU : EuStd → positiveSpinors) =ᵐ[volume] (fun y => chartWeight g c y • U y) ∧
      (⇑WF : EuStd → negativeSpinors) =ᵐ[volume] (fun y => chartWeight g c y • F y) ∧
      (∀ j, (⇑(WUj j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • U y + chartWeight g c y • Uj j y) ∧
      (∀ j, (⇑(WFj j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • F y + chartWeight g c y • Fj j y) ∧
      (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUj j y)) (fun y => L (WU y)) Set.univ) ∧
      (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFj j y)) (fun y => L (WF y)) Set.univ) ∧
      (∀ᵐ y ∂volume, y ∉ K → WU y = 0) ∧
      (∀ᵐ y ∂volume, y ∉ K → WF y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WUj j y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WFj j y = 0) ∧
      ∃ O : Set EuStd, IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
        ∃ (aT : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors)
          (bT : EuStd → positiveSpinors →L[ℝ] negativeSpinors),
          (∀ j, ContDiff ℝ ∞ (aT j)) ∧ ContDiff ℝ ∞ bT ∧
          WeakEquationOn volume O aT bT dirs WU WF ∧
          ∀ ψ : EuStd → positiveSpinors, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
            firstOrder aT bT dirs (fun y => chartWeight g c y • ψ y) =
              fun y => chartWeight g c y • firstOrder (positivePrincipalCoefficient (C := C) g q c d)
                (positiveZerothCoefficient A g q c d) dirs ψ y := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) u
  let Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) f
  have hU : ∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ :=
    fun j => positiveDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j u
  have hF : ∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ :=
    fun j => negativeDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j f
  have hw : ContDiffOn ℝ ∞ (chartWeight g c) Ω :=
    (contDiffOn_chartWeight (C := C) g c d).mono hΩdom
  obtain ⟨WU,WUj,hWUeq,hWUjeq,hWU,hWUK,hWUjK⟩ :=
    LocalWeightFirstJets.exists_weighted_first_jets U Uj hU hK hΩ hKΩ huK hw
  obtain ⟨WF,WFj,hWFeq,hWFjeq,hWF,hWFK,hWFjK⟩ :=
    LocalWeightFirstJets.exists_weighted_first_jets F Fj hF hK hΩ hKΩ hfK hw
  obtain ⟨O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ :=
    PositiveReferenceAssembly4.positive_reference_chart_preparation g q hm hq c d η.contMDiff hc hd
      hK hΩ hKΩ hΩdom hone huf
  exact ⟨hU,hF,WU,WUj,WF,WFj,hWUeq,hWFeq,hWUjeq,hWFjeq,hWU,hWF,
    hWUK,hWFK,hWUjK,hWFjK,O,hO,hKO,hOΩ,aT,bT,haT,hbT,
    WeakEquationAETransport.weakEquationOn_congr_ae volume O aT bT dirs
      hWUeq.symm hWFeq.symm hEq,hconj⟩

/-- Original negative H1 graph entries yield the actual reference weighted chart
first jets, local weak equation, and smooth-test conjugation on one common
region. Weak derivatives and weighted L2 classes are constructed, not supplied.
The only support inputs concern the existing unweighted chartL2 values. -/
theorem negative_reference_weighted_h1_preparation
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f) y = 0)
    (huf : (inclusion I g ρ a b ha hb u, inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    let U := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u)
    let F := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f)
    let Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) u
    let Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) f
    (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ) ∧
    (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ) ∧
    ∃ (WU : Lp negativeSpinors 2 (volume : Measure EuStd))
      (WUj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WF : Lp positiveSpinors 2 (volume : Measure EuStd))
      (WFj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd)),
      (⇑WU : EuStd → negativeSpinors) =ᵐ[volume] (fun y => chartWeight g c y • U y) ∧
      (⇑WF : EuStd → positiveSpinors) =ᵐ[volume] (fun y => chartWeight g c y • F y) ∧
      (∀ j, (⇑(WUj j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • U y + chartWeight g c y • Uj j y) ∧
      (∀ j, (⇑(WFj j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • F y + chartWeight g c y • Fj j y) ∧
      (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUj j y)) (fun y => L (WU y)) Set.univ) ∧
      (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFj j y)) (fun y => L (WF y)) Set.univ) ∧
      (∀ᵐ y ∂volume, y ∉ K → WU y = 0) ∧
      (∀ᵐ y ∂volume, y ∉ K → WF y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WUj j y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WFj j y = 0) ∧
      ∃ O : Set EuStd, IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
        ∃ (aT : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors)
          (bT : EuStd → negativeSpinors →L[ℝ] positiveSpinors),
          (∀ j, ContDiff ℝ ∞ (aT j)) ∧ ContDiff ℝ ∞ bT ∧
          WeakEquationOn volume O aT bT dirs WU WF ∧
          ∀ ψ : EuStd → negativeSpinors, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
            firstOrder aT bT dirs (fun y => chartWeight g c y • ψ y) =
              fun y => chartWeight g c y • firstOrder (negativePrincipalCoefficient (C := C) g q c d)
                (negativeZerothCoefficient A g q c d) dirs ψ y := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let U := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (inclusion I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) u
  let Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) f
  have hU : ∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ :=
    fun j => negativeDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j u
  have hF : ∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ :=
    fun j => positiveDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j f
  have hw : ContDiffOn ℝ ∞ (chartWeight g c) Ω :=
    (contDiffOn_chartWeight (C := C) g c d).mono hΩdom
  obtain ⟨WU,WUj,hWUeq,hWUjeq,hWU,hWUK,hWUjK⟩ :=
    LocalWeightFirstJets.exists_weighted_first_jets U Uj hU hK hΩ hKΩ huK hw
  obtain ⟨WF,WFj,hWFeq,hWFjeq,hWF,hWFK,hWFjK⟩ :=
    LocalWeightFirstJets.exists_weighted_first_jets F Fj hF hK hΩ hKΩ hfK hw
  obtain ⟨O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ :=
    LocalReferenceAssembly4.negative_reference_chart_preparation g q hm hq c d η.contMDiff hc hd
      hK hΩ hKΩ hΩdom hone huf
  exact ⟨hU,hF,WU,WUj,WF,WFj,hWUeq,hWFeq,hWUjeq,hWFjeq,hWU,hWF,
    hWUK,hWFK,hWUjK,hWFjK,O,hO,hKO,hOΩ,aT,bT,haT,hbT,
    WeakEquationAETransport.weakEquationOn_congr_ae volume O aT bT dirs
      hWUeq.symm hWFeq.symm hEq,hconj⟩

end IndexTheory.Index.Spin4.WeightedH1Preparation4
