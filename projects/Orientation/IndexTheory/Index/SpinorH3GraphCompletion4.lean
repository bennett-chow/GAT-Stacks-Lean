import IndexTheory.Index.SpinorH2GraphCompletion4
import IndexTheory.Index.HermitianSectionH3

/-! The actual H3 completion consumes the SAME original smooth graph sequence
and a uniform genuine smooth lower estimate. Both premises remain explicit;
this adapter alone does not assert H3 regularity. The original H1 operator
identifies the output in original L2, so no H3 operator is assumed. -/
noncomputable section
namespace IndexTheory.Index.SmoothGraphCompletionEstimate
open Filter
open scoped Topology
/-- Identify a continuous lower output of the completed graph using the SAME
smooth sequence and an exact original-smooth commuting diagram. -/
theorem exists_unique_lift_norm_and_output
    {𝕜 S E L W Z : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup S] [Module 𝕜 S]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (e : S →ₗ[𝕜] E) (J : E →L[𝕜] L) (hJ : Function.Injective J)
    (B : S →ₗ[𝕜] W) (T : E →L[𝕜] Z) (Q : W →L[𝕜] Z)
    (hTB : ∀ s, T (e s) = Q (B s))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s, ‖e s‖ ≤ C * (‖B s‖ + ‖J (e s)‖))
    (s : ℕ → S) (u : L) (f : W)
    (hu : Tendsto (fun n => J (e (s n))) atTop (𝓝 u))
    (hf : Tendsto (fun n => B (s n)) atTop (𝓝 f)) :
    ∃! v : E, J v = u ∧ T v = Q f ∧ ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨v,hvi,hv,hvb⟩ := exists_lift_tendsto_norm e J B C hC hbound s u f hu hf
  have hT := (T.continuous.tendsto v).comp hv
  have hQ := (Q.continuous.tendsto f).comp hf
  have hTQ : T v = Q f := tendsto_nhds_unique (hT.congr (fun n => hTB (s n))) hQ
  exact ⟨v,⟨hvi,hTQ,hvb⟩,fun w hw => hJ (hw.1.trans hvi.symm)⟩
end IndexTheory.Index.SmoothGraphCompletionEstimate

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.H3GraphCompletion4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH2 HermitianSectionChartL2 WeakDirac4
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
/-- Conditional completion on the literal minimal H3: a uniform smooth lower
estimate and one actual graph sequence suffice. A bounded H3-to-H2 Dirac map
is NOT assumed; the original H1-to-L2 map identifies the output after taking
the higher-domain limit. -/
theorem exists_unique_positiveH3_lift_of_smooth_graph
    (K : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ s : PositiveSmoothL2 C g,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ K *
        (‖smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ + ‖s‖))
    (s : ℕ → PositiveSmoothL2 C g) (u : PositiveL2Space C g)
    (f : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hf : Tendsto (fun n => smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (positiveTestOperator A g q hm R (s n))) atTop (𝓝 f)) :
    ∃! v : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH3.inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH3.toH1 I g ρ a b ha hb v) =
        inclusion I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let e := HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let J := HermitianSectionH3.inclusion (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let B : PositiveSmoothL2 C g →ₗ[ℂ]
      H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb :=
    (smoothEmbeddingH2 I g ρ a b ha hb).comp (positiveTestOperator A g q hm R)
  let T := (positiveH1Dirac C A g q hm R ρ a b ha hb).comp
    (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
  let Q := HermitianSectionH2.inclusion (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hTB (t : PositiveSmoothL2 C g) : T (e t) = Q (B t) := by
    simp only [T,e,Q,B,ContinuousLinearMap.comp_apply,LinearMap.comp_apply,
      HermitianSectionH3.toH1_smoothEmbedding,positiveH1Dirac_smooth,
      HermitianSectionH2.inclusion_smoothEmbedding,
      negativeSmoothEmbedding]
  have hbnd (t : PositiveSmoothL2 C g) : ‖e t‖ ≤ K * (‖B t‖ + ‖J (e t)‖) := by
    simpa only [e,B,J,LinearMap.comp_apply,HermitianSectionH3.inclusion_smoothEmbedding,
      LinearIsometry.norm_map] using hlower t
  exact exists_unique_lift_norm_and_output e J
    (HermitianSectionH3.inclusion_injective I g ρ a b ha hb) B T Q hTB K hK hbnd s u f hu hf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- Conditional completion on the literal minimal H3: a uniform smooth lower
estimate and one actual graph sequence suffice. A bounded H3-to-H2 Dirac map
is NOT assumed; the original H1-to-L2 map identifies the output after taking
the higher-domain limit. -/
theorem exists_unique_negativeH3_lift_of_smooth_graph
    (K : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ K *
        (‖smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ + ‖s‖))
    (s : ℕ → NegativeSmoothL2 C g) (u : NegativeL2Space C g)
    (f : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hf : Tendsto (fun n => smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (negativeTestOperator A g q hm R (s n))) atTop (𝓝 f)) :
    ∃! v : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH3.inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH3.toH1 I g ρ a b ha hb v) =
        inclusion I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let e := HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let J := HermitianSectionH3.inclusion (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let B : NegativeSmoothL2 C g →ₗ[ℂ]
      H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb :=
    (smoothEmbeddingH2 I g ρ a b ha hb).comp (negativeTestOperator A g q hm R)
  let T := (negativeH1Dirac C A g q hm R ρ a b ha hb).comp
    (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
  let Q := HermitianSectionH2.inclusion (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hTB (t : NegativeSmoothL2 C g) : T (e t) = Q (B t) := by
    simp only [T,e,Q,B,ContinuousLinearMap.comp_apply,LinearMap.comp_apply,
      HermitianSectionH3.toH1_smoothEmbedding,negativeH1Dirac_smooth,
      HermitianSectionH2.inclusion_smoothEmbedding,
      positiveSmoothEmbedding]
  have hbnd (t : NegativeSmoothL2 C g) : ‖e t‖ ≤ K * (‖B t‖ + ‖J (e t)‖) := by
    simpa only [e,B,J,LinearMap.comp_apply,HermitianSectionH3.inclusion_smoothEmbedding,
      LinearIsometry.norm_map] using hlower t
  exact exists_unique_lift_norm_and_output e J
    (HermitianSectionH3.inclusion_injective I g ρ a b ha hb) B T Q hTB K hK hbnd s u f hu hf

end IndexTheory.Index.Spin4.H3GraphCompletion4
