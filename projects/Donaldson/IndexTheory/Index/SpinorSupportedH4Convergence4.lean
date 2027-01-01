import IndexTheory.Index.SpinorSupportedH4Reconstruction4
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SupportedH4Convergence4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH2
open HermitianSectionH3 HermitianSectionH4 SupportedH4Reconstruction4
open HermitianScalarMultiplier WeakDirac4 FirstOrderGraphMollification
open ChartCoefficientExtension4 ChartCoefficients4 SupportedH1Reconstruction4
open BundleDiracComposition4 LocalizedReconstruction
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) (C.baseSet i))
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
  (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



private theorem cauchySeq_of_common_jet_bound
    {E W K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup W] [Fintype K]
    (s : ℕ → E) (jet : K → ℕ → W) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ m n N, 0 ≤ N → (∀ k, dist (jet k m) (jet k n) ≤ N) →
      dist (s m) (s n) ≤ B*N)
    (hc : ∀ k, CauchySeq (jet k)) : CauchySeq s := by
  classical
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := ε/(B+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose Nk hNk using fun k => Metric.cauchySeq_iff.mp (hc k) δ hδ
  refine ⟨Finset.univ.sup Nk,fun m hm n hn => ?_⟩
  have hj k : dist (jet k m) (jet k n) ≤ δ :=
    (hNk k m ((Finset.le_sup (Finset.mem_univ k)).trans hm)
      n ((Finset.le_sup (Finset.mem_univ k)).trans hn)).le
  have h := hbound m n δ hδ.le hj
  have he : (B+1)*δ = ε := mul_div_cancel₀ ε (by positivity)
  nlinarith

private theorem dist_le_of_map_sub {S E : Type*} [AddGroup S] [NormedAddCommGroup E]
    (f : S → E) (hsub : ∀ x y, f (x-y) = f x-f y) (x y : S) (K : ℝ)
    (h : ‖f (x-y)‖ ≤ K) : dist (f x) (f y) ≤ K := by
  rw [dist_eq_norm, ← hsub]
  exact h

private theorem exists_unique_limit_of_cauchy
    {E L : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup L]
    (incl : E → L) (hcont : Continuous incl) (hinj : Function.Injective incl)
    (s : ℕ → E) (u : L) (hs : CauchySeq s)
    (hu : Tendsto (fun n => incl (s n)) atTop (nhds u)) :
    ∃! v : E, incl v = u ∧ Tendsto s atTop (nhds v) := by
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hs
  have hi : incl v = u := tendsto_nhds_unique ((hcont.tendsto v).comp hv) hu
  exact ⟨v,⟨hi,hv⟩,fun w hw => hinj (hw.1.trans hi.symm)⟩

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- All actual ordered chart jets through four control the Cauchy property
in the SAME H4 for one smooth sequence fixed by the outer cutoff. -/
theorem positive_cauchySeq_H4_of_chart_fourJets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (hv : CauchySeq (fun n => smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ (s n))))
    (h3 : ∀ i j k, CauchySeq (fun n => thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ (s n))))
    (h4 : ∀ i j k l, CauchySeq (fun n => fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ (s n)))) :
    CauchySeq (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) := by
  have bound := exists_positive_H4_cutoff_le_fourJets (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  obtain ⟨B,hB,hbound⟩ := bound
  let Jet := Option (Fin (Module.finrank ℝ E4) ⊕
    ((Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)) ⊕
    ((Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)) ⊕
    (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)))))
  let jet : Jet → ℕ → Lp positiveSpinors 2 (volume : Measure EuStd) := fun z n =>
    match z with
    | none => smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd (s n)
    | some (.inl i) => derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n))
    | some (.inr (.inl ij)) => secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs ij.1) (dirs ij.2) (toSection I _ (s n))
    | some (.inr (.inr (.inl ijk))) => thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs ijk.1) (dirs ijk.2.1) (dirs ijk.2.2) (toSection I _ (s n))
    | some (.inr (.inr (.inr ijkl))) => fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs ijkl.1) (dirs ijkl.2.1) (dirs ijkl.2.2.1) (dirs ijkl.2.2.2) (toSection I _ (s n))
  apply cauchySeq_of_common_jet_bound _ jet B hB
  · intro m n N hN hj
    have hf : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s m-s n) = s m-s n := by
      rw [map_sub,hs m,hs n]
    have hsec : toSection I (riemannianVolumeMeasure I M g) (s m-s n) =
        toSection I (riemannianVolumeMeasure I M g) (s m)-toSection I (riemannianVolumeMeasure I M g) (s n) := rfl
    have h0b : ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd (s m-s n)‖ ≤ N := by
      simpa only [jet,map_sub,dist_eq_norm] using hj none
    have h1b i : ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s m-s n))‖ ≤ N := by
      simpa only [jet,hsec,map_sub,dist_eq_norm] using hj (some (.inl i))
    have h2b i j : ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ (s m-s n))‖ ≤ N := by
      simpa only [jet,hsec,map_sub,dist_eq_norm] using hj (some (.inr (.inl (i,j))))
    have h3b i j k : ‖thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ (s m-s n))‖ ≤ N := by
      simpa only [jet,hsec,map_sub,dist_eq_norm] using hj (some (.inr (.inr (.inl (i,j,k)))))
    have h4b i j k l : ‖fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ (s m-s n))‖ ≤ N := by
      simpa only [jet,hsec,map_sub,dist_eq_norm] using hj (some (.inr (.inr (.inr (i,j,k,l)))))
    have hh := hbound (s m-s n) N hN h0b h1b h2b h3b h4b
    have he := congrArg (fun t : PositiveSmoothL2 C g =>
      ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖) hf
    have hout := he.symm.trans_le hh
    exact dist_le_of_map_sub
      (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fun x y => (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).map_sub x y)
      (s m) (s n) (B*N) hout
  · intro z
    cases z with
    | none => exact hv
    | some z =>
      cases z with
      | inl i => exact h1 i
      | inr z =>
        cases z with
        | inl ij => exact h2 ij.1 ij.2
        | inr z =>
          cases z with
          | inl ijk => exact h3 ijk.1 ijk.2.1 ijk.2.2
          | inr ijkl => exact h4 ijkl.1 ijkl.2.1 ijkl.2.2.1 ijkl.2.2.2

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- All actual ordered chart jets through four control the Cauchy property
in the SAME H4 for one smooth sequence fixed by the outer cutoff. -/
theorem negative_cauchySeq_H4_of_chart_fourJets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (hv : CauchySeq (fun n => smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ (s n))))
    (h3 : ∀ i j k, CauchySeq (fun n => thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ (s n))))
    (h4 : ∀ i j k l, CauchySeq (fun n => fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ (s n)))) :
    CauchySeq (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) := by
  have bound := exists_negative_H4_cutoff_le_fourJets (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  obtain ⟨B,hB,hbound⟩ := bound
  let Jet := Option (Fin (Module.finrank ℝ E4) ⊕
    ((Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)) ⊕
    ((Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)) ⊕
    (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)))))
  let jet : Jet → ℕ → Lp negativeSpinors 2 (volume : Measure EuStd) := fun z n =>
    match z with
    | none => smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd (s n)
    | some (.inl i) => derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n))
    | some (.inr (.inl ij)) => secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs ij.1) (dirs ij.2) (toSection I _ (s n))
    | some (.inr (.inr (.inl ijk))) => thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs ijk.1) (dirs ijk.2.1) (dirs ijk.2.2) (toSection I _ (s n))
    | some (.inr (.inr (.inr ijkl))) => fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs ijkl.1) (dirs ijkl.2.1) (dirs ijkl.2.2.1) (dirs ijkl.2.2.2) (toSection I _ (s n))
  apply cauchySeq_of_common_jet_bound _ jet B hB
  · intro m n N hN hj
    have hf : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s m-s n) = s m-s n := by
      rw [map_sub,hs m,hs n]
    have hsec : toSection I (riemannianVolumeMeasure I M g) (s m-s n) =
        toSection I (riemannianVolumeMeasure I M g) (s m)-toSection I (riemannianVolumeMeasure I M g) (s n) := rfl
    have h0b : ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd (s m-s n)‖ ≤ N := by
      simpa only [jet,map_sub,dist_eq_norm] using hj none
    have h1b i : ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s m-s n))‖ ≤ N := by
      simpa only [jet,hsec,map_sub,dist_eq_norm] using hj (some (.inl i))
    have h2b i j : ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ (s m-s n))‖ ≤ N := by
      simpa only [jet,hsec,map_sub,dist_eq_norm] using hj (some (.inr (.inl (i,j))))
    have h3b i j k : ‖thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ (s m-s n))‖ ≤ N := by
      simpa only [jet,hsec,map_sub,dist_eq_norm] using hj (some (.inr (.inr (.inl (i,j,k)))))
    have h4b i j k l : ‖fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ (s m-s n))‖ ≤ N := by
      simpa only [jet,hsec,map_sub,dist_eq_norm] using hj (some (.inr (.inr (.inr (i,j,k,l)))))
    have hh := hbound (s m-s n) N hN h0b h1b h2b h3b h4b
    have he := congrArg (fun t : NegativeSmoothL2 C g =>
      ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb t‖) hf
    have hout := he.symm.trans_le hh
    exact dist_le_of_map_sub
      (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fun x y => (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).map_sub x y)
      (s m) (s n) (B*N) hout
  · intro z
    cases z with
    | none => exact hv
    | some z =>
      cases z with
      | inl i => exact h1 i
      | inr z =>
        cases z with
        | inl ij => exact h2 ij.1 ij.2
        | inr z =>
          cases z with
          | inl ijk => exact h3 ijk.1 ijk.2.1 ijk.2.2
          | inr ijkl => exact h4 ijkl.1 ijkl.2.1 ijkl.2.2.1 ijkl.2.2.2

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Complete the SAME actual smooth sequence in original H4 over its original
L2 limit, retaining every ordered coordinate convergence hypothesis. -/
theorem exists_unique_positive_H4_limit_of_chart_fourJets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : PositiveL2Space C g)
    (hu : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hv : CauchySeq (fun n => smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ (s n))))
    (h3 : ∀ i j k, CauchySeq (fun n => thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ (s n))))
    (h4 : ∀ i j k l, CauchySeq (fun n => fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ (s n)))) :
    ∃! v : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 v) := by
  let : CompleteSpace (H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH4.h4Complete I g ρ a b ha hb
  have hh := positive_cauchySeq_H4_of_chart_fourJets g q hm hq ρ a b ha hb c d χ hc hd s hs hv h1 h2 h3 h4
  exact exists_unique_limit_of_cauchy
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).continuous
    (HermitianSectionH4.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) u hh hu

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Complete the SAME actual smooth sequence in original H4 over its original
L2 limit, retaining every ordered coordinate convergence hypothesis. -/
theorem exists_unique_negative_H4_limit_of_chart_fourJets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : NegativeL2Space C g)
    (hu : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hv : CauchySeq (fun n => smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ (s n))))
    (h3 : ∀ i j k, CauchySeq (fun n => thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ (s n))))
    (h4 : ∀ i j k l, CauchySeq (fun n => fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ (s n)))) :
    ∃! v : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 v) := by
  let : CompleteSpace (H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH4.h4Complete I g ρ a b ha hb
  have hh := negative_cauchySeq_H4_of_chart_fourJets g q hm hq ρ a b ha hb c d χ hc hd s hs hv h1 h2 h3 h4
  exact exists_unique_limit_of_cauchy
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).continuous
    (HermitianSectionH4.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) u hh hu

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Faithful original L2 inclusion identifies the completed limit with the
SAME given H4 section. -/
theorem positive_tendsto_H4_of_chart_fourJets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop
      (𝓝 (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)))
    (hv : CauchySeq (fun n => smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ (s n))))
    (h3 : ∀ i j k, CauchySeq (fun n => thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ (s n))))
    (h4 : ∀ i j k l, CauchySeq (fun n => fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ (s n)))) :
    Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  have lift := exists_unique_positive_H4_limit_of_chart_fourJets
    g q hm hq ρ a b ha hb c d χ hc hd s hs _ hu hv h1 h2 h3 h4
  obtain ⟨v,⟨hvi,hvlim⟩,_⟩ := lift
  have he : v = u := HermitianSectionH4.inclusion_injective
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb hvi
  exact he ▸ hvlim

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Faithful original L2 inclusion identifies the completed limit with the
SAME given H4 section. -/
theorem negative_tendsto_H4_of_chart_fourJets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop
      (𝓝 (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)))
    (hv : CauchySeq (fun n => smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ (s n))))
    (h3 : ∀ i j k, CauchySeq (fun n => thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ (s n))))
    (h4 : ∀ i j k l, CauchySeq (fun n => fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ (s n)))) :
    Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  have lift := exists_unique_negative_H4_limit_of_chart_fourJets
    g q hm hq ρ a b ha hb c d χ hc hd s hs _ hu hv h1 h2 h3 h4
  obtain ⟨v,⟨hvi,hvlim⟩,_⟩ := lift
  have he : v = u := HermitianSectionH4.inclusion_injective
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb hvi
  exact he ▸ hvlim

omit [BoundarylessManifold I M] in
private theorem positive_original_L2_limit_of_raw_value
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : PositiveL2Space C g)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff u = u)
    (hv : Tendsto (fun n => eLpNorm
      (chartCoordinatesLinear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ (toSection I _ (s n)) -
        ⇑(chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd u)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      CauchySeq (fun n => smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd (s n)) := by
  have hvLp : Tendsto (fun n => smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd (s n)) atTop
      (𝓝 (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
        u)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply hv.congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n))).coeFn_toLp.sub EventuallyEq.rfl)).symm
  have huLp : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop
      (𝓝 u) := by
    refine LocalizedReconstruction.tendsto_of_chart_tendsto I g c d χ.contMDiff hc hd
      (fun n => positiveSmoothEmbedding C g (s n))
      u ?_ hu ?_
    · exact Eventually.of_forall fun n => by
        change multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
          (smoothEmbedding I _ (s n)) = smoothEmbedding I _ (s n)
        rw [multiplierL2_smooth,hs n]
    · exact hvLp.congr (fun n =>
        (chartL2_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g c d χ.contMDiff hc hd (s n)).symm)
  exact ⟨huLp,hvLp.cauchySeq⟩

omit [BoundarylessManifold I M] in
private theorem negative_original_L2_limit_of_raw_value
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : NegativeL2Space C g)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff u = u)
    (hv : Tendsto (fun n => eLpNorm
      (chartCoordinatesLinear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ (toSection I _ (s n)) -
        ⇑(chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd u)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      CauchySeq (fun n => smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd (s n)) := by
  have hvLp : Tendsto (fun n => smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd (s n)) atTop
      (𝓝 (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
        u)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply hv.congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n))).coeFn_toLp.sub EventuallyEq.rfl)).symm
  have huLp : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop
      (𝓝 u) := by
    refine LocalizedReconstruction.tendsto_of_chart_tendsto I g c d χ.contMDiff hc hd
      (fun n => negativeSmoothEmbedding C g (s n))
      u ?_ hu ?_
    · exact Eventually.of_forall fun n => by
        change multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
          (smoothEmbedding I _ (s n)) = smoothEmbedding I _ (s n)
        rw [multiplierL2_smooth,hs n]
    · exact hvLp.congr (fun n =>
        (chartL2_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g c d χ.contMDiff hc hd (s n)).symm)
  exact ⟨huLp,hvLp.cauchySeq⟩

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Actual ordinary fourth-jet error convergence on one supported sequence
reconstructs the same original H4 limit, including its original L2 value. -/
theorem positive_tendsto_H4_of_raw_chart_fourJets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) =
        HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
    (G1 : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (G2 : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (G3 : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (G4 : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (hv : Tendsto (fun n => eLpNorm
      (chartCoordinatesLinear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ (toSection I _ (s n)) -
        ⇑(chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
          (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))) 2 volume) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (chartCoordinatesLinear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ (toSection I _ (s n))) x (dirs i)) -
        ⇑(G1 i)) 2 volume) atTop (𝓝 0))
    (h2 : ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y =>
        fderiv ℝ (chartCoordinatesLinear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ (toSection I _ (s n))) y (dirs i)) x (dirs j)) -
        ⇑(G2 i j)) 2 volume) atTop (𝓝 0))
    (h3 : ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z =>
        fderiv ℝ (chartCoordinatesLinear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ (toSection I _ (s n))) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(G3 i j k)) 2 volume) atTop (𝓝 0))
    (h4 : ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t =>
        fderiv ℝ (chartCoordinatesLinear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ (toSection I _ (s n))) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(G4 i j k l)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  have hvalue := positive_original_L2_limit_of_raw_value g c d χ hc hd s hs
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) hu hv
  apply positive_tendsto_H4_of_chart_fourJets g q hm hq ρ a b ha hb c d χ hc hd
    s hs u hvalue.1 hvalue.2
  · intro i
    apply Filter.Tendsto.cauchySeq (x := G1 i)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h1 i).congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_fderiv_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i)).coeFn_toLp.sub EventuallyEq.rfl)).symm
  · intro i j
    apply Filter.Tendsto.cauchySeq (x := G2 i j)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h2 i j).congr
    intro n
    exact (eLpNorm_congr_ae ((secondDerivativeCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i) (dirs j)).coeFn_toLp.sub EventuallyEq.rfl)).symm

  · intro i j k
    apply Filter.Tendsto.cauchySeq (x := G3 i j k)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h3 i j k).congr
    intro n
    exact (eLpNorm_congr_ae ((thirdDerivativeCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i) (dirs j) (dirs k)).coeFn_toLp.sub EventuallyEq.rfl)).symm
  · intro i j k l
    apply Filter.Tendsto.cauchySeq (x := G4 i j k l)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h4 i j k l).congr
    intro n
    exact (eLpNorm_congr_ae ((fourthDerivativeCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i) (dirs j) (dirs k) (dirs l)).coeFn_toLp.sub EventuallyEq.rfl)).symm

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Actual ordinary fourth-jet error convergence on one supported sequence
reconstructs the same original H4 limit, including its original L2 value. -/
theorem negative_tendsto_H4_of_raw_chart_fourJets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) =
        HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
    (G1 : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (G2 : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (G3 : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (G4 : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (hv : Tendsto (fun n => eLpNorm
      (chartCoordinatesLinear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ (toSection I _ (s n)) -
        ⇑(chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
          (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))) 2 volume) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (chartCoordinatesLinear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ (toSection I _ (s n))) x (dirs i)) -
        ⇑(G1 i)) 2 volume) atTop (𝓝 0))
    (h2 : ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y =>
        fderiv ℝ (chartCoordinatesLinear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ (toSection I _ (s n))) y (dirs i)) x (dirs j)) -
        ⇑(G2 i j)) 2 volume) atTop (𝓝 0))
    (h3 : ∀ i j k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z =>
        fderiv ℝ (chartCoordinatesLinear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ (toSection I _ (s n))) z (dirs i)) y (dirs j)) x (dirs k)) -
        ⇑(G3 i j k)) 2 volume) atTop (𝓝 0))
    (h4 : ∀ i j k l, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun t =>
        fderiv ℝ (chartCoordinatesLinear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ (toSection I _ (s n))) t (dirs i)) z (dirs j)) y (dirs k)) x (dirs l)) -
        ⇑(G4 i j k l)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  have hvalue := negative_original_L2_limit_of_raw_value g c d χ hc hd s hs
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) hu hv
  apply negative_tendsto_H4_of_chart_fourJets g q hm hq ρ a b ha hb c d χ hc hd
    s hs u hvalue.1 hvalue.2
  · intro i
    apply Filter.Tendsto.cauchySeq (x := G1 i)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h1 i).congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_fderiv_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i)).coeFn_toLp.sub EventuallyEq.rfl)).symm
  · intro i j
    apply Filter.Tendsto.cauchySeq (x := G2 i j)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h2 i j).congr
    intro n
    exact (eLpNorm_congr_ae ((secondDerivativeCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i) (dirs j)).coeFn_toLp.sub EventuallyEq.rfl)).symm

  · intro i j k
    apply Filter.Tendsto.cauchySeq (x := G3 i j k)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h3 i j k).congr
    intro n
    exact (eLpNorm_congr_ae ((thirdDerivativeCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i) (dirs j) (dirs k)).coeFn_toLp.sub EventuallyEq.rfl)).symm
  · intro i j k l
    apply Filter.Tendsto.cauchySeq (x := G4 i j k l)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h4 i j k l).congr
    intro n
    exact (eLpNorm_congr_ae ((fourthDerivativeCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i) (dirs j) (dirs k) (dirs l)).coeFn_toLp.sub EventuallyEq.rfl)).symm

end IndexTheory.Index.Spin4.SupportedH4Convergence4
