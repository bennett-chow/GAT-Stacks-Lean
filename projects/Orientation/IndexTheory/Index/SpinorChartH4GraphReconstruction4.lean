import IndexTheory.Index.SpinorSupportedH4Convergence4
import IndexTheory.Index.SpinorPositiveLocalReferenceGraphApproximation4
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.ChartH4GraphReconstruction4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open HermitianScalarMultiplier SupportedH1Reconstruction4 FiniteJetConvergence
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open SupportedH4Convergence4 WeakChartTranspose4 ChartGraphReconstruction4 ChartCoefficients4
open FirstOrderGraphMollification ChartCoefficientExtension4 ChartWeightedDistribution4
local notation "dirs" => (fun k : Fin (Module.finrank ℝ E4) => EuclideanSpace.single k (1 : ℝ))

private theorem whole_sequence_property {X V : Type*}
    (s t : ℕ → X → V) (he : ∀ n, s n = t n)
    (P : (ℕ → X → V) → Prop) (h : P t) : P s :=
  (congrArg P (funext he)).mpr h

include hq in
set_option backward.isDefEq.respectTransparency true in
/-- All ten raw graph limit families for ONE supported Euclidean sequence
reconstruct the actual original smooth bundle sequence and its actual Dirac images
in BOTH unchanged H4 norms. All second, third and fourth jets retain INNER index first and OUTER index last. -/
theorem positive_h4_graph_of_chart_sequence
    {Ω : Set EuStd} (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, χ (chartInverse (I := I) c y) = 1)
    (u : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) = HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
    (hf : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) = HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)
    (Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (Urrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (Urrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (Frrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (Frrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (ψ : ℕ → EuStd → positiveSpinors)
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψs : ∀ n, tsupport (ψ n) ⊆ Ω)
    (hlimu : Tendsto (fun n => eLpNorm (ψ n -
      ⇑(chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))) 2 volume)
      atTop (𝓝 0))
    (hlimuj : ∀ j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (ψ n) x (dirs j)) - ⇑(Uj j)) 2 volume) atTop (𝓝 0))
    (hlimurr : ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (ψ n) y (dirs i)) x (dirs j)) -
        ⇑(Urr i j)) 2 volume) atTop (𝓝 0))
    (hlimurrr : ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (ψ n) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(Urrr i j k)) 2 volume) atTop (𝓝 0))
    (hlimurrrr : ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t => fderiv ℝ (ψ n) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(Urrrr i j k l)) 2 volume) atTop (𝓝 0))
    (hlimf : Tendsto (fun n => eLpNorm
      (firstOrder (positivePrincipalCoefficient (C := C) g q c d)
        (positiveZerothCoefficient A g q c d) dirs (ψ n) -
          ⇑(chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f))) 2 volume)
      atTop (𝓝 0))
    (hlimfj : ∀ j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (firstOrder (positivePrincipalCoefficient (C := C) g q c d)
        (positiveZerothCoefficient A g q c d) dirs (ψ n)) x (dirs j)) - ⇑(Fj j)) 2 volume)
      atTop (𝓝 0))
    (hlimfrr : ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder (positivePrincipalCoefficient (C := C) g q c d)
          (positiveZerothCoefficient A g q c d) dirs (ψ n)) y (dirs i)) x (dirs j)) -
        ⇑(Frr i j)) 2 volume) atTop (𝓝 0))
    (hlimfrrr : ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ
        (firstOrder (positivePrincipalCoefficient (C := C) g q c d)
          (positiveZerothCoefficient A g q c d) dirs (ψ n)) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(Frrr i j k)) 2 volume) atTop (𝓝 0))
    (hlimfrrrr : ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t => fderiv ℝ
        (firstOrder (positivePrincipalCoefficient (C := C) g q c d)
          (positiveZerothCoefficient A g q c d) dirs (ψ n)) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(Frrrr i j k l)) 2 volume) atTop (𝓝 0)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (positiveTestOperator A g q hm R (s n))) atTop (𝓝 f) := by
  let ψE := fun n => ψ n ∘ toEuclidean
  have hψE (n) : ContDiff ℝ ∞ (ψE n) := (hψ n).comp toEuclidean.contDiff
  have hcE (n) : HasCompactSupport (ψE n) := (hψc n).comp_homeomorph toEuclidean.toHomeomorph
  have hsupp (n) := test_support_comp_toEuclidean (C := C) c d ((hψs n).trans hΩdom)
  have he (n) : ∀ x ∈ (extChartAt I c).symm '' tsupport (ψE n), χ x = 1 := by
    rintro x ⟨z,hz,rfl⟩
    have hz' : toEuclidean z ∈ tsupport (ψ n) := by
      change z ∈ tsupport (ψ n ∘ toEuclidean) at hz
      have hcomp : tsupport (ψ n ∘ toEuclidean) = toEuclidean ⁻¹' tsupport (ψ n) :=
        tsupport_comp_eq_preimage (ψ n) toEuclidean.toHomeomorph
      rw [hcomp] at hz
      exact hz
    simpa only [chartInverse,ContinuousLinearEquiv.symm_apply_apply] using hone _ (hψs n hz')
  let s := fun n => positiveChartTest g c d (ψE n) (hψE n) (hcE n) (hsupp n).1 (hsupp n).2
  have hψeq (n) : ψE n ∘ toEuclidean.symm = ψ n := by
    funext y
    simp only [ψE,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  have hin (n) : chartCoordinatesLinear I c d χ (toSection I _ (s n)) = ψ n := by
    have hh := ChartTestReconstruction.chartCoordinates_liftTest
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d (ψE n)
      (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 χ (he n)
    exact hh.trans (hψeq n)
  have hfixin (n) : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
      (s n) = s n := ChartTestReconstruction.smoothMultiplier_liftTest
        I g c d (ψE n) (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 χ.contMDiff (he n)
  have hout (n) : chartCoordinatesLinear I c d χ (toSection I _
      (positiveTestOperator A g q hm R (s n))) =
        firstOrder (positivePrincipalCoefficient (C := C) g q c d)
          (positiveZerothCoefficient A g q c d) dirs (ψ n) := by
    rw [positiveChartTest_output_coordinates A g q hm R c d (ψE n)
      (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 χ (he n)]
    funext y
    simpa only [ψE,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using
      positiveChartExpression_supported_eq A g q c d (ψ n) ((hψs n).trans hΩdom) (toEuclidean.symm y)
  have hfix (n) : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
      (positiveTestOperator A g q hm R (s n)) = positiveTestOperator A g q hm R (s n) := by
    apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
    rw [← multiplierL2_smooth]
    exact positiveChartTest_output_fixed A g q hm R c d (ψE n)
      (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 χ.contMDiff (he n)
  refine ⟨s,?_,?_⟩
  · apply positive_tendsto_H4_of_raw_chart_fourJets (C := C) g q hm hq ρ a b ha hb c d χ hc hd
      s hfixin u hu Uj Urr Urrr Urrrr
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → positiveSpinors => Tendsto (fun n => eLpNorm (Φ n -
      ⇑(chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))) 2 volume)
      atTop (𝓝 0)) hlimu
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → positiveSpinors => ∀ j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (Φ n) x (dirs j)) - ⇑(Uj j)) 2 volume) atTop (𝓝 0)) hlimuj
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → positiveSpinors => ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (Φ n) y (dirs i)) x (dirs j)) -
        ⇑(Urr i j)) 2 volume) atTop (𝓝 0)) hlimurr
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → positiveSpinors => ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (Φ n) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(Urrr i j k)) 2 volume) atTop (𝓝 0)) hlimurrr
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → positiveSpinors => ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t => fderiv ℝ (Φ n) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(Urrrr i j k l)) 2 volume) atTop (𝓝 0)) hlimurrrr
  · apply negative_tendsto_H4_of_raw_chart_fourJets (C := C) g q hm hq ρ a b ha hb c d χ hc hd
      (fun n => positiveTestOperator A g q hm R (s n)) hfix f hf Fj Frr Frrr Frrrr
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → negativeSpinors => Tendsto (fun n => eLpNorm
      ((Φ n) -
          ⇑(chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f))) 2 volume)
      atTop (𝓝 0)) hlimf
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → negativeSpinors => ∀ j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ ((Φ n)) x (dirs j)) - ⇑(Fj j)) 2 volume)
      atTop (𝓝 0)) hlimfj
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → negativeSpinors => ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        ((Φ n)) y (dirs i)) x (dirs j)) -
        ⇑(Frr i j)) 2 volume) atTop (𝓝 0)) hlimfrr
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → negativeSpinors => ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ
        ((Φ n)) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(Frrr i j k)) 2 volume) atTop (𝓝 0)) hlimfrrr
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → negativeSpinors => ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t => fderiv ℝ
        ((Φ n)) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(Frrrr i j k l)) 2 volume) atTop (𝓝 0)) hlimfrrrr

include hq in
set_option backward.isDefEq.respectTransparency true in
/-- All ten raw graph limit families for ONE supported Euclidean sequence
reconstruct the actual original smooth bundle sequence and its actual Dirac images
in BOTH unchanged H4 norms. All second, third and fourth jets retain INNER index first and OUTER index last. -/
theorem negative_h4_graph_of_chart_sequence
    {Ω : Set EuStd} (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) c d)
    (hone : ∀ y ∈ Ω, χ (chartInverse (I := I) c y) = 1)
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) = HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    (hf : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) = HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)
    (Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (Urr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (Frr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (Urrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (Urrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (Frrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (Frrrr : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (ψ : ℕ → EuStd → negativeSpinors)
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψs : ∀ n, tsupport (ψ n) ⊆ Ω)
    (hlimu : Tendsto (fun n => eLpNorm (ψ n -
      ⇑(chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))) 2 volume)
      atTop (𝓝 0))
    (hlimuj : ∀ j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (ψ n) x (dirs j)) - ⇑(Uj j)) 2 volume) atTop (𝓝 0))
    (hlimurr : ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (ψ n) y (dirs i)) x (dirs j)) -
        ⇑(Urr i j)) 2 volume) atTop (𝓝 0))
    (hlimurrr : ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (ψ n) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(Urrr i j k)) 2 volume) atTop (𝓝 0))
    (hlimurrrr : ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t => fderiv ℝ (ψ n) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(Urrrr i j k l)) 2 volume) atTop (𝓝 0))
    (hlimf : Tendsto (fun n => eLpNorm
      (firstOrder (negativePrincipalCoefficient (C := C) g q c d)
        (negativeZerothCoefficient A g q c d) dirs (ψ n) -
          ⇑(chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f))) 2 volume)
      atTop (𝓝 0))
    (hlimfj : ∀ j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (firstOrder (negativePrincipalCoefficient (C := C) g q c d)
        (negativeZerothCoefficient A g q c d) dirs (ψ n)) x (dirs j)) - ⇑(Fj j)) 2 volume)
      atTop (𝓝 0))
    (hlimfrr : ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder (negativePrincipalCoefficient (C := C) g q c d)
          (negativeZerothCoefficient A g q c d) dirs (ψ n)) y (dirs i)) x (dirs j)) -
        ⇑(Frr i j)) 2 volume) atTop (𝓝 0))
    (hlimfrrr : ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ
        (firstOrder (negativePrincipalCoefficient (C := C) g q c d)
          (negativeZerothCoefficient A g q c d) dirs (ψ n)) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(Frrr i j k)) 2 volume) atTop (𝓝 0))
    (hlimfrrrr : ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t => fderiv ℝ
        (firstOrder (negativePrincipalCoefficient (C := C) g q c d)
          (negativeZerothCoefficient A g q c d) dirs (ψ n)) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(Frrrr i j k l)) 2 volume) atTop (𝓝 0)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (negativeTestOperator A g q hm R (s n))) atTop (𝓝 f) := by
  let ψE := fun n => ψ n ∘ toEuclidean
  have hψE (n) : ContDiff ℝ ∞ (ψE n) := (hψ n).comp toEuclidean.contDiff
  have hcE (n) : HasCompactSupport (ψE n) := (hψc n).comp_homeomorph toEuclidean.toHomeomorph
  have hsupp (n) := test_support_comp_toEuclidean (C := C) c d ((hψs n).trans hΩdom)
  have he (n) : ∀ x ∈ (extChartAt I c).symm '' tsupport (ψE n), χ x = 1 := by
    rintro x ⟨z,hz,rfl⟩
    have hz' : toEuclidean z ∈ tsupport (ψ n) := by
      change z ∈ tsupport (ψ n ∘ toEuclidean) at hz
      have hcomp : tsupport (ψ n ∘ toEuclidean) = toEuclidean ⁻¹' tsupport (ψ n) :=
        tsupport_comp_eq_preimage (ψ n) toEuclidean.toHomeomorph
      rw [hcomp] at hz
      exact hz
    simpa only [chartInverse,ContinuousLinearEquiv.symm_apply_apply] using hone _ (hψs n hz')
  let s := fun n => negativeChartTest g c d (ψE n) (hψE n) (hcE n) (hsupp n).1 (hsupp n).2
  have hψeq (n) : ψE n ∘ toEuclidean.symm = ψ n := by
    funext y
    simp only [ψE,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  have hin (n) : chartCoordinatesLinear I c d χ (toSection I _ (s n)) = ψ n := by
    have hh := ChartTestReconstruction.chartCoordinates_liftTest
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d (ψE n)
      (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 χ (he n)
    exact hh.trans (hψeq n)
  have hfixin (n) : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
      (s n) = s n := ChartTestReconstruction.smoothMultiplier_liftTest
        I g c d (ψE n) (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 χ.contMDiff (he n)
  have hout (n) : chartCoordinatesLinear I c d χ (toSection I _
      (negativeTestOperator A g q hm R (s n))) =
        firstOrder (negativePrincipalCoefficient (C := C) g q c d)
          (negativeZerothCoefficient A g q c d) dirs (ψ n) := by
    rw [negativeChartTest_output_coordinates A g q hm R c d (ψE n)
      (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 χ (he n)]
    funext y
    simpa only [ψE,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using
      negativeChartExpression_supported_eq A g q c d (ψ n) ((hψs n).trans hΩdom) (toEuclidean.symm y)
  have hfix (n) : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
      (negativeTestOperator A g q hm R (s n)) = negativeTestOperator A g q hm R (s n) := by
    apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
    rw [← multiplierL2_smooth]
    exact negativeChartTest_output_fixed A g q hm R c d (ψE n)
      (hψE n) (hcE n) (hsupp n).1 (hsupp n).2 χ.contMDiff (he n)
  refine ⟨s,?_,?_⟩
  · apply negative_tendsto_H4_of_raw_chart_fourJets (C := C) g q hm hq ρ a b ha hb c d χ hc hd
      s hfixin u hu Uj Urr Urrr Urrrr
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → negativeSpinors => Tendsto (fun n => eLpNorm (Φ n -
      ⇑(chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))) 2 volume)
      atTop (𝓝 0)) hlimu
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → negativeSpinors => ∀ j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (Φ n) x (dirs j)) - ⇑(Uj j)) 2 volume) atTop (𝓝 0)) hlimuj
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → negativeSpinors => ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (Φ n) y (dirs i)) x (dirs j)) -
        ⇑(Urr i j)) 2 volume) atTop (𝓝 0)) hlimurr
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → negativeSpinors => ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (Φ n) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(Urrr i j k)) 2 volume) atTop (𝓝 0)) hlimurrr
    · exact whole_sequence_property _ _ hin
        (fun Φ : ℕ → EuStd → negativeSpinors => ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t => fderiv ℝ (Φ n) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(Urrrr i j k l)) 2 volume) atTop (𝓝 0)) hlimurrrr
  · apply positive_tendsto_H4_of_raw_chart_fourJets (C := C) g q hm hq ρ a b ha hb c d χ hc hd
      (fun n => negativeTestOperator A g q hm R (s n)) hfix f hf Fj Frr Frrr Frrrr
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → positiveSpinors => Tendsto (fun n => eLpNorm
      ((Φ n) -
          ⇑(chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f))) 2 volume)
      atTop (𝓝 0)) hlimf
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → positiveSpinors => ∀ j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ ((Φ n)) x (dirs j)) - ⇑(Fj j)) 2 volume)
      atTop (𝓝 0)) hlimfj
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → positiveSpinors => ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        ((Φ n)) y (dirs i)) x (dirs j)) -
        ⇑(Frr i j)) 2 volume) atTop (𝓝 0)) hlimfrr
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → positiveSpinors => ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ
        ((Φ n)) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(Frrr i j k)) 2 volume) atTop (𝓝 0)) hlimfrrr
    · exact whole_sequence_property _ _ hout
        (fun Φ : ℕ → EuStd → positiveSpinors => ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t => fderiv ℝ
        ((Φ n)) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(Frrrr i j k l)) 2 volume) atTop (𝓝 0)) hlimfrrrr

end IndexTheory.Index.Spin4.ChartH4GraphReconstruction4
