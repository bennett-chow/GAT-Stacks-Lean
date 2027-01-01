import IndexTheory.Index.SpinorH2ChartDerivatives4
import IndexTheory.Index.SpinorWeightedH1Preparation4
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic


/-! Actual ordinary-Lp second weighted jets from locally smooth weights.
The same weighted value and first jets work for every ordered second partial;
no smoothness or convergence premise is imposed on the original Lp entries. -/
noncomputable section
namespace IndexTheory.Index.LocalWeightSecondJets
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

variable {d : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

omit [FiniteDimensional ℝ V] in
private theorem weak_partial_add
    (i : Fin d) (A Ai B Bi : Lp V 2 (volume : Measure E))
    (hA : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ai x)) (fun x => L (A x)) Set.univ)
    (hB : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Bi x)) (fun x => L (B x)) Set.univ) :
    ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L ((Ai + Bi) x)) (fun x => L ((A + B) x)) Set.univ := by
  intro L
  have hloc (Z : Lp V 2 (volume : Measure E)) :
      LocallyIntegrable (fun x => L (Z x)) (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ, Function.comp_def] using
      (HermitianSectionH1.clm_memLp L (Lp.memLp Z)).locallyIntegrable (by norm_num)
  have h := (hA L).add (hB L) (hloc A) (hloc B) (hloc Ai) (hloc Bi)
  apply h.congr_ae
  · simp only [Measure.restrict_univ]
    filter_upwards [Lp.coeFn_add A B] with x hx
    change L (A x) + L (B x) = L ((A + B) x)
    rw [hx, Pi.add_apply, map_add]
  · simp only [Measure.restrict_univ]
    filter_upwards [Lp.coeFn_add Ai Bi] with x hx
    change L (Ai x) + L (Bi x) = L ((Ai + Bi) x)
    rw [hx, Pi.add_apply, map_add]

/-- One weighted value, all first weak jets, and all ordered second weak jets.
`Urr i j` is the j-th weak partial of `Ui i`; the four-term formula retains
this order and uses the actual derivatives of the original local weight. -/
theorem exists_weighted_second_jets
    (U : Lp V 2 (volume : Measure E))
    (Ui : Fin d → Lp V 2 (volume : Measure E))
    (Urr : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (hweak : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui i x)) (fun x => L (U x)) Set.univ)
    (hweak2 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Urr i j x)) (fun x => L (Ui i x)) Set.univ)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) :
    ∃ P : Lp V 2 (volume : Measure E),
      ∃ Qi : Fin d → Lp V 2 (volume : Measure E),
      ∃ Qrr : Fin d → Fin d → Lp V 2 (volume : Measure E),
      (⇑P =ᵐ[volume] fun x => w x • U x) ∧
      (∀ i, ⇑(Qi i) =ᵐ[volume] fun x =>
        fderiv ℝ w x (dirs i) • U x + w x • Ui i x) ∧
      (∀ i j, ⇑(Qrr i j) =ᵐ[volume] fun x =>
        fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs j) • U x +
        fderiv ℝ w x (dirs i) • Ui j x +
        fderiv ℝ w x (dirs j) • Ui i x + w x • Urr i j x) ∧
      (∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
        (fun x => L (Qi i x)) (fun x => L (P x)) Set.univ) ∧
      (∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun x => L (Qrr i j x)) (fun x => L (Qi i x)) Set.univ) ∧
      (∀ᵐ x ∂volume, x ∉ K → P x = 0) ∧
      (∀ i, ∀ᵐ x ∂volume, x ∉ K → Qi i x = 0) ∧
      (∀ i j, ∀ᵐ x ∂volume, x ∉ K → Qrr i j x = 0) := by
  obtain ⟨P, Qi, hPeq, hQeq, hPweak, hPK, hQiK⟩ :=
    LocalWeightFirstJets.exists_weighted_first_jets U Ui hweak hK hΩ hKΩ hUs hw
  have hUis (i : Fin d) : ∀ᵐ x ∂volume, x ∉ K → Ui i x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial i U (Ui i) (hweak i) hK.isClosed hUs
  have hwi (i : Fin d) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ w x (dirs i)) Ω :=
    (hw.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  choose A Aij hA hAij hAweak hAK hAijK using fun i =>
    LocalWeightFirstJets.exists_weighted_first_jets U Ui hweak hK hΩ hKΩ hUs (hwi i)
  choose B Bij hB hBij hBweak hBK hBijK using fun i =>
    LocalWeightFirstJets.exists_weighted_first_jets (Ui i) (Urr i) (hweak2 i)
      hK hΩ hKΩ (hUis i) hw
  have hQi (i : Fin d) : Qi i = A i + B i := by
    apply Lp.ext
    filter_upwards [hQeq i, hA i, hB i, Lp.coeFn_add (A i) (B i)] with x hq ha hb hs
    rw [hq, hs, Pi.add_apply, ha, hb]
  refine ⟨P, Qi, (fun i j => Aij i j + Bij i j), hPeq, hQeq, ?_, hPweak, ?_, hPK, hQiK, ?_⟩
  · intro i j
    filter_upwards [Lp.coeFn_add (Aij i j) (Bij i j), hAij i j, hBij i j]
      with x hs ha hb
    rw [hs, Pi.add_apply, ha, hb]
    simp only [add_assoc]
  · intro i j L
    simpa only [hQi i] using
      weak_partial_add j (A i) (Aij i j) (B i) (Bij i j) (hAweak i j) (hBweak i j) L
  · intro i j
    filter_upwards [Lp.coeFn_add (Aij i j) (Bij i j), hAijK i j, hBijK i j]
      with x hs ha hb
    intro hx
    rw [hs, Pi.add_apply, ha hx, hb hx, add_zero]

end IndexTheory.Index.LocalWeightSecondJets


noncomputable section
namespace IndexTheory.Index.WeightedSecondJetAssembly
open MeasureTheory Filter Set
open FirstOrderGraphMollification WeightedFirstOrderDistribution
open scoped ContDiff Topology ENNReal
variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "dirs" => (fun j : Fin n => EuclideanSpace.single j (1 : ℝ))
private theorem assemble
    (a : Fin n → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin n → Lp V 2 (volume : Measure E))
    (Urr : Fin n → Fin n → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E)) (Fj : Fin n → Lp W 2 (volume : Measure E))
    (Frr : Fin n → Fin n → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ)
    (hU2 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ)
    (hF2 : ∀ i j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ)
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
    ∃ (WU : Lp V 2 (volume : Measure E))
      (WUj : Fin n → Lp V 2 (volume : Measure E))
      (WUrr : Fin n → Fin n → Lp V 2 (volume : Measure E))
      (WF : Lp W 2 (volume : Measure E))
      (WFj : Fin n → Lp W 2 (volume : Measure E))
      (WFrr : Fin n → Fin n → Lp W 2 (volume : Measure E)),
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
      (∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUj j y)) (fun y => L (WU y)) Set.univ) ∧
      (∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFj j y)) (fun y => L (WF y)) Set.univ) ∧
      (∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUrr i j y)) (fun y => L (WUj i y)) Set.univ) ∧
      (∀ i j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFrr i j y)) (fun y => L (WFj i y)) Set.univ) ∧
      (∀ᵐ y ∂volume, y ∉ K → WU y = 0) ∧
      (∀ᵐ y ∂volume, y ∉ K → WF y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WUj j y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WFj j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WUrr i j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WFrr i j y = 0) ∧
      ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
        ∃ (aT : Fin n → E → V →L[ℝ] W)
          (bT : E → V →L[ℝ] W),
          (∀ j, ContDiff ℝ ∞ (aT j)) ∧ ContDiff ℝ ∞ bT ∧
          WeakEquationOn volume O aT bT dirs WU WF ∧
          ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
            firstOrder aT bT dirs (fun y => w y • ψ y) =
              fun y => w y • firstOrder a
                b dirs ψ y := by
  obtain ⟨WU,WUj,WUrr,hWUeq,hWUjeq,hWUrreq,hWU,hWU2,hWUK,hWUjK,hWUrrK⟩ :=
    LocalWeightSecondJets.exists_weighted_second_jets U Uj Urr hU hU2 hK hΩ hKΩ huK hw
  obtain ⟨WF,WFj,WFrr,hWFeq,hWFjeq,hWFrreq,hWF,hWF2,hWFK,hWFjK,hWFrrK⟩ :=
    LocalWeightSecondJets.exists_weighted_second_jets F Fj Frr hF hF2 hK hΩ hKΩ hfK hw
  obtain ⟨O,hO,hKO,hOΩ,aT,bT,haT,hbT,hEq,hconj⟩ := hprep
  exact ⟨hU,hF,hU2,hF2,WU,WUj,WUrr,WF,WFj,WFrr,hWUeq,hWFeq,hWUjeq,hWFjeq,
    hWUrreq,hWFrreq,hWU,hWF,hWU2,hWF2,hWUK,hWFK,hWUjK,hWFjK,hWUrrK,hWFrrK,
    O,hO,hKO,hOΩ,aT,bT,haT,hbT,
    WeakEquationAETransport.weakEquationOn_congr_ae volume O aT bT dirs
      hWUeq.symm hWFeq.symm hEq,hconj⟩
end IndexTheory.Index.WeightedSecondJetAssembly

noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.WeightedH2Preparation4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1ChartDerivatives4 H2ChartDerivatives4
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

private local instance positiveH2NormedSpace :
    NormedSpace ℂ (H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance
private local instance negativeH2NormedSpace :
    NormedSpace ℂ (H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance
private local instance : NormedSpace ℂ
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℂ
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance


/-- Original positive H2 graph entries yield the actual reference weighted chart
first and ordered second jets, local weak equation, and smooth-test conjugation on one common
region. Weak derivatives and weighted L2 classes are constructed, not supplied.
The only support inputs concern the existing unweighted chartL2 values. -/
theorem positive_reference_weighted_h2_preparation
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u, HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
    let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
    let Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
    let Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
    let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) u
    let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) f
    (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ) ∧
    (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ) ∧
    (∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ) ∧
    (∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ) ∧
    ∃ (WU : Lp positiveSpinors 2 (volume : Measure EuStd))
      (WUj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WUrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WF : Lp negativeSpinors 2 (volume : Measure EuStd))
      (WFj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WFrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd)),
      (⇑WU : EuStd → positiveSpinors) =ᵐ[volume] (fun y => chartWeight g c y • U y) ∧
      (⇑WF : EuStd → negativeSpinors) =ᵐ[volume] (fun y => chartWeight g c y • F y) ∧
      (∀ j, (⇑(WUj j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • U y + chartWeight g c y • Uj j y) ∧
      (∀ j, (⇑(WFj j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • F y + chartWeight g c y • Fj j y) ∧
      (∀ i j, (⇑(WUrr i j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • U y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Uj j y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Uj i y
          + chartWeight g c y • Urr i j y) ∧
      (∀ i j, (⇑(WFrr i j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • F y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Fj j y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Fj i y
          + chartWeight g c y • Frr i j y) ∧
      (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUj j y)) (fun y => L (WU y)) Set.univ) ∧
      (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFj j y)) (fun y => L (WF y)) Set.univ) ∧
      (∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUrr i j y)) (fun y => L (WUj i y)) Set.univ) ∧
      (∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFrr i j y)) (fun y => L (WFj i y)) Set.univ) ∧
      (∀ᵐ y ∂volume, y ∉ K → WU y = 0) ∧
      (∀ᵐ y ∂volume, y ∉ K → WF y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WUj j y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WFj j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WUrr i j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WFrr i j y = 0) ∧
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
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  let Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) u
  let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) f
  have hU : ∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ :=
    fun j => positiveDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j (toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  have hF : ∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ :=
    fun j => negativeDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j (toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
  have hU2 : ∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ :=
    fun i j => positiveSecondDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) A R j u
  have hF2 : ∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ :=
    fun i j => negativeSecondDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) A R j f
  have hw : ContDiffOn ℝ ∞ (chartWeight g c) Ω :=
    (contDiffOn_chartWeight (C := C) g c d).mono hΩdom
  have hprep :=
    PositiveReferenceAssembly4.positive_reference_chart_preparation (C := C) g q hm hq c d η.contMDiff hc hd
      hK hΩ hKΩ hΩdom hone huf
  exact WeightedSecondJetAssembly.assemble
    (positivePrincipalCoefficient (C := C) g q c d) (positiveZerothCoefficient A g q c d)
    U Uj Urr F Fj Frr hU hF hU2 hF2 hK hΩ hKΩ huK hfK hw hprep

/-- Original negative H2 graph entries yield the actual reference weighted chart
first and ordered second jets, local weak equation, and smooth-test conjugation on one common
region. Weak derivatives and weighted L2 classes are constructed, not supplied.
The only support inputs concern the existing unweighted chartL2 values. -/
theorem negative_reference_weighted_h2_preparation
    (c d : M) (η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K Ω : Set EuStd} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) c y) = 1)
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) y = 0)
    (hfK : ∀ᵐ y ∂volume, y ∉ K →
      chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) y = 0)
    (huf : (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u, HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
    let Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    let Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
    let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) u
    let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) f
    (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ) ∧
    (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ) ∧
    (∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ) ∧
    (∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ) ∧
    ∃ (WU : Lp negativeSpinors 2 (volume : Measure EuStd))
      (WUj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WUrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
      (WF : Lp positiveSpinors 2 (volume : Measure EuStd))
      (WFj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
      (WFrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd)),
      (⇑WU : EuStd → negativeSpinors) =ᵐ[volume] (fun y => chartWeight g c y • U y) ∧
      (⇑WF : EuStd → positiveSpinors) =ᵐ[volume] (fun y => chartWeight g c y • F y) ∧
      (∀ j, (⇑(WUj j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • U y + chartWeight g c y • Uj j y) ∧
      (∀ j, (⇑(WFj j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (chartWeight g c) y (dirs j) • F y + chartWeight g c y • Fj j y) ∧
      (∀ i j, (⇑(WUrr i j) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • U y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Uj j y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Uj i y
          + chartWeight g c y • Urr i j y) ∧
      (∀ i j, (⇑(WFrr i j) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => fderiv ℝ (chartWeight g c) z (dirs i)) y (dirs j) • F y
          + fderiv ℝ (chartWeight g c) y (dirs i) • Fj j y
          + fderiv ℝ (chartWeight g c) y (dirs j) • Fj i y
          + chartWeight g c y • Frr i j y) ∧
      (∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUj j y)) (fun y => L (WU y)) Set.univ) ∧
      (∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFj j y)) (fun y => L (WF y)) Set.univ) ∧
      (∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WUrr i j y)) (fun y => L (WUj i y)) Set.univ) ∧
      (∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun y => L (WFrr i j y)) (fun y => L (WFj i y)) Set.univ) ∧
      (∀ᵐ y ∂volume, y ∉ K → WU y = 0) ∧
      (∀ᵐ y ∂volume, y ∉ K → WF y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WUj j y = 0) ∧
      (∀ j, ∀ᵐ y ∂volume, y ∉ K → WFj j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WUrr i j y = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, y ∉ K → WFrr i j y = 0) ∧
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
  let U := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  let F := chartL2 I g c d η.contMDiff hc hd (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  let Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun j => negativeDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  let Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun j => positiveDerivative A g q R ρ a b ha hb c d η hc hd (dirs j) (toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  let Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd) :=
      fun i j => negativeSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) u
  let Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd) :=
      fun i j => positiveSecondDerivative g q hm hq ρ a b ha hb c d η hc hd (dirs i) (dirs j) f
  have hU : ∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Uj j y)) (fun y => L (U y)) Set.univ :=
    fun j => negativeDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j (toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  have hF : ∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Fj j y)) (fun y => L (F y)) Set.univ :=
    fun j => positiveDerivative_hasWeakPartialDeriv A g q R ρ a b ha hb c d η hc hd j (toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
  have hU2 : ∀ i j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Urr i j y)) (fun y => L (Uj i y)) Set.univ :=
    fun i j => negativeSecondDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) A R j u
  have hF2 : ∀ i j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun y => L (Frr i j y)) (fun y => L (Fj i y)) Set.univ :=
    fun i j => positiveSecondDerivative_hasWeakPartialDeriv g q hm hq ρ a b ha hb c d η hc hd (dirs i) A R j f
  have hw : ContDiffOn ℝ ∞ (chartWeight g c) Ω :=
    (contDiffOn_chartWeight (C := C) g c d).mono hΩdom
  have hprep :=
    LocalReferenceAssembly4.negative_reference_chart_preparation (C := C) g q hm hq c d η.contMDiff hc hd
      hK hΩ hKΩ hΩdom hone huf
  exact WeightedSecondJetAssembly.assemble
    (negativePrincipalCoefficient (C := C) g q c d) (negativeZerothCoefficient A g q c d)
    U Uj Urr F Fj Frr hU hF hU2 hF2 hK hΩ hKΩ huK hfK hw hprep

end IndexTheory.Index.Spin4.WeightedH2Preparation4
