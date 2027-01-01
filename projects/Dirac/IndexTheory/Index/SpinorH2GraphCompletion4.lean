import IndexTheory.Index.SpinorSupportedH1Convergence4
import IndexTheory.Index.HermitianSectionH2
import IndexTheory.Index.SpinorH1Dirac4

/-! Complete a smooth graph from a lower estimate without assuming a bounded
higher-domain operator. The true smooth output is a linear map on the original
smooth carrier; the output limit and the lower-carrier limit are independent. -/
noncomputable section
namespace IndexTheory.Index.SmoothGraphCompletionEstimate
open Filter
open scoped Topology

/-- A uniform smooth graph bound constructs a higher-domain lift and its norm
estimate from the SAME sequence, without a pre-existing bounded higher-domain
operator or any reverse weak-domain realization theorem. -/
theorem exists_lift_tendsto_norm
    {𝕜 S E L W : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup S] [Module 𝕜 S]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : S →ₗ[𝕜] E) (J : E →L[𝕜] L) (B : S →ₗ[𝕜] W)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s, ‖e s‖ ≤ C * (‖B s‖ + ‖J (e s)‖))
    (s : ℕ → S) (u : L) (f : W)
    (hu : Tendsto (fun n => J (e (s n))) atTop (𝓝 u))
    (hf : Tendsto (fun n => B (s n)) atTop (𝓝 f)) :
    ∃ v : E, J v = u ∧ Tendsto (fun n => e (s n)) atTop (𝓝 v) ∧
      ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  have hc : CauchySeq (fun n => e (s n)) := by
    apply FiniteJetConvergence.cauchySeq_of_finite_jet_bound
      (fun n => e (s n)) (fun n => B (s n))
      (fun (_ : Unit) n => J (e (s n))) C hC
    · intro m n
      simpa only [map_sub, ← dist_eq_norm, Finset.univ_unique, Finset.sum_singleton]
        using hbound (s m - s n)
    · exact hf.cauchySeq
    · intro _
      exact hu.cauchySeq
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,tendsto_nhds_unique ((J.continuous.tendsto v).comp hv) hu,hv,?_⟩
  exact le_of_tendsto_of_tendsto' hv.norm (tendsto_const_nhds.mul (hf.norm.add hu.norm))
    (fun n => hbound (s n))

end IndexTheory.Index.SmoothGraphCompletionEstimate

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.H2GraphCompletion4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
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
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open H1Dirac4 SmoothGraphCompletionEstimate

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- Conditional completion on the literal minimal H2: a uniform smooth lower
estimate and one actual graph sequence suffice. A bounded H2-to-H1 Dirac map
is NOT assumed; the original H1-to-L2 map identifies the output after taking
the higher-domain limit. -/
theorem exists_unique_positiveH2_lift_of_smooth_graph
    (K : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ s : PositiveSmoothL2 C g,
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ K *
        (‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ + ‖s‖))
    (s : ℕ → PositiveSmoothL2 C g) (u : PositiveL2Space C g)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hf : Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb
      (positiveTestOperator A g q hm R (s n))) atTop (𝓝 f)) :
    ∃! v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) =
        inclusion I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let e := HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let J := HermitianSectionH2.inclusion (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let B := (smoothEmbeddingH1 I g ρ a b ha hb).comp (positiveTestOperator A g q hm R)
  have hbnd (t : PositiveSmoothL2 C g) : ‖e t‖ ≤ K * (‖B t‖ + ‖J (e t)‖) := by
    change ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb t‖ ≤
      K * (‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R t)‖ +
        ‖HermitianSectionH2.inclusion I g ρ a b ha hb (e t)‖)
    simpa only [e,HermitianSectionH2.inclusion_smoothEmbedding,LinearIsometry.norm_map] using hlower t
  obtain ⟨v,hvi,hv,hvb⟩ := exists_lift_tendsto_norm e J B K hK hbnd s u f hu hf
  have hD : Tendsto (fun n => positiveH1Dirac C A g q hm R ρ a b ha hb
      (HermitianSectionH2.toH1 I g ρ a b ha hb (e (s n)))) atTop
      (𝓝 (positiveH1Dirac C A g q hm R ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb v))) :=
    ((positiveH1Dirac C A g q hm R ρ a b ha hb).continuous.comp
      (HermitianSectionH2.toH1 I g ρ a b ha hb).continuous).tendsto v |>.comp hv
  have hF : Tendsto (fun n => positiveH1Dirac C A g q hm R ρ a b ha hb
      (HermitianSectionH2.toH1 I g ρ a b ha hb (e (s n)))) atTop
      (𝓝 (inclusion I g ρ a b ha hb f)) := by
    have hh := ((inclusion I g ρ a b ha hb).continuous.tendsto f).comp hf
    simpa only [Function.comp_def,e,HermitianSectionH2.toH1_smoothEmbedding,positiveH1Dirac_smooth,
      inclusion_smoothEmbedding,positiveSmoothEmbedding,negativeSmoothEmbedding] using hh
  refine ⟨v,⟨hvi,tendsto_nhds_unique hD hF,hvb⟩,?_⟩
  intro w hw
  exact HermitianSectionH2.inclusion_injective I g ρ a b ha hb (hw.1.trans hvi.symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- Conditional completion on the literal minimal H2: a uniform smooth lower
estimate and one actual graph sequence suffice. A bounded H2-to-H1 Dirac map
is NOT assumed; the original H1-to-L2 map identifies the output after taking
the higher-domain limit. -/
theorem exists_unique_negativeH2_lift_of_smooth_graph
    (K : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ K *
        (‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ + ‖s‖))
    (s : ℕ → NegativeSmoothL2 C g) (u : NegativeL2Space C g)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hf : Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb
      (negativeTestOperator A g q hm R (s n))) atTop (𝓝 f)) :
    ∃! v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) =
        inclusion I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let e := HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let J := HermitianSectionH2.inclusion (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let B := (smoothEmbeddingH1 I g ρ a b ha hb).comp (negativeTestOperator A g q hm R)
  have hbnd (t : NegativeSmoothL2 C g) : ‖e t‖ ≤ K * (‖B t‖ + ‖J (e t)‖) := by
    change ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb t‖ ≤
      K * (‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R t)‖ +
        ‖HermitianSectionH2.inclusion I g ρ a b ha hb (e t)‖)
    simpa only [e,HermitianSectionH2.inclusion_smoothEmbedding,LinearIsometry.norm_map] using hlower t
  obtain ⟨v,hvi,hv,hvb⟩ := exists_lift_tendsto_norm e J B K hK hbnd s u f hu hf
  have hD : Tendsto (fun n => negativeH1Dirac C A g q hm R ρ a b ha hb
      (HermitianSectionH2.toH1 I g ρ a b ha hb (e (s n)))) atTop
      (𝓝 (negativeH1Dirac C A g q hm R ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb v))) :=
    ((negativeH1Dirac C A g q hm R ρ a b ha hb).continuous.comp
      (HermitianSectionH2.toH1 I g ρ a b ha hb).continuous).tendsto v |>.comp hv
  have hF : Tendsto (fun n => negativeH1Dirac C A g q hm R ρ a b ha hb
      (HermitianSectionH2.toH1 I g ρ a b ha hb (e (s n)))) atTop
      (𝓝 (inclusion I g ρ a b ha hb f)) := by
    have hh := ((inclusion I g ρ a b ha hb).continuous.tendsto f).comp hf
    simpa only [Function.comp_def,e,HermitianSectionH2.toH1_smoothEmbedding,negativeH1Dirac_smooth,
      inclusion_smoothEmbedding,positiveSmoothEmbedding,negativeSmoothEmbedding] using hh
  refine ⟨v,⟨hvi,tendsto_nhds_unique hD hF,hvb⟩,?_⟩
  intro w hw
  exact HermitianSectionH2.inclusion_injective I g ρ a b ha hb (hw.1.trans hvi.symm)

end IndexTheory.Index.Spin4.H2GraphCompletion4
