import IndexTheory.Index.SpinorSupportedH2Reconstruction4

/-! Actual ordinary chart two-jets control convergence in the unchanged minimal
H2 completion. The SAME supported original smooth sequence is used throughout.
No arbitrary weak-second-jet converse or third derivative is assumed. -/
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SupportedH2Convergence4

private theorem exists_unique_limit_of_cauchy
    {E L : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup L]
    (incl : E → L) (hcont : Continuous incl) (hinj : Function.Injective incl)
    (s : ℕ → E) (u : L) (hs : CauchySeq s)
    (hu : Filter.Tendsto (fun n => incl (s n)) Filter.atTop (nhds u)) :
    ∃! v : E, incl v = u ∧ Filter.Tendsto s Filter.atTop (nhds v) := by
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hs
  have hi : incl v = u := tendsto_nhds_unique ((hcont.tendsto v).comp hv) hu
  exact ⟨v, ⟨hi,hv⟩, fun w hw => hinj (hw.1.trans hi.symm)⟩

open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH2
open HermitianScalarMultiplier WeakDirac4 SupportedH2Reconstruction4 FiniteJetConvergence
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
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
  (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- The actual H2 images of one supported smooth sequence are Cauchy when
its actual chart value, first jets and every ordered second jet are Cauchy. -/
theorem positive_cauchySeq_H2_of_chart_twoJets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (hv : CauchySeq (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear I c d χ.contMDiff hc hd (dirs i)
      (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (dirs j) (dirs i) (toSection I _ (s n)))) :
    CauchySeq (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) := by
  obtain ⟨B,hB,hbound⟩ := exists_positive_H2_le_twoJets_of_fixed
    g q hm ρ a b ha hb c d χ hc hd hq
  let jet : Fin (Module.finrank ℝ E4) ⊕
      (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)) → ℕ →
        Lp positiveSpinors 2 (volume : Measure EuStd) :=
    Sum.elim
      (fun i n => derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n)))
      (fun ij n => secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs ij.2) (dirs ij.1)
        (toSection I _ (s n)))
  apply cauchySeq_of_finite_jet_bound
    (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n))
    (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)) jet B hB
  · intro m n
    have hf : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
        (s m - s n) = s m - s n := by rw [map_sub,hs m,hs n]
    have hh := hbound (s m - s n) hf
    have hsec : toSection I (riemannianVolumeMeasure I M g) (s m - s n) =
      toSection I (riemannianVolumeMeasure I M g) (s m) -
        toSection I (riemannianVolumeMeasure I M g) (s n) := rfl
    simpa only [hsec,map_sub,← dist_eq_norm,jet,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Sum.elim_inl,Sum.elim_inr,add_assoc] using hh
  · exact hv
  · intro j
    cases j with
    | inl i => exact h1 i
    | inr ij => exact h2 ij.1 ij.2

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Completing the SAME genuine smooth sequence produces its unique minimal
H2 lift over the given original L2 limit. The two-jet assumptions are ordinary
Lp Cauchy statements; no pre-existing higher-domain realization is supplied. -/
theorem exists_unique_positive_H2_limit_of_chart_twoJets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : PositiveL2Space C g)
    (hu : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hv : CauchySeq (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear I c d χ.contMDiff hc hd (dirs i)
      (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (dirs j) (dirs i) (toSection I _ (s n)))) :
    ∃! v : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 v) := by
  let : CompleteSpace (H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH2.h2Complete I g ρ a b ha hb
  have hh := positive_cauchySeq_H2_of_chart_twoJets g q hm hq ρ a b ha hb c d χ hc hd s hs hv h1 h2
  exact exists_unique_limit_of_cauchy
    (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).continuous
    (HermitianSectionH2.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) u hh hu

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- If the original L2 limit is already the inclusion of an old H2 section,
faithfulness identifies the newly completed limit with that SAME section. -/
theorem positive_tendsto_H2_of_chart_twoJets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop
      (𝓝 (HermitianSectionH2.inclusion I g ρ a b ha hb u)))
    (hv : CauchySeq (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear I c d χ.contMDiff hc hd (dirs i)
      (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (dirs j) (dirs i) (toSection I _ (s n)))) :
    Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  obtain ⟨v,⟨hvi,hvlim⟩,_⟩ := exists_unique_positive_H2_limit_of_chart_twoJets
    g q hm hq ρ a b ha hb c d χ hc hd s hs _ hu hv h1 h2
  have hvu : v = u := HermitianSectionH2.inclusion_injective I g ρ a b ha hb hvi
  rwa [hvu] at hvlim

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- The actual H2 images of one supported smooth sequence are Cauchy when
its actual chart value, first jets and every ordered second jet are Cauchy. -/
theorem negative_cauchySeq_H2_of_chart_twoJets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (hv : CauchySeq (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear I c d χ.contMDiff hc hd (dirs i)
      (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (dirs j) (dirs i) (toSection I _ (s n)))) :
    CauchySeq (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) := by
  obtain ⟨B,hB,hbound⟩ := exists_negative_H2_le_twoJets_of_fixed
    g q hm ρ a b ha hb c d χ hc hd hq
  let jet : Fin (Module.finrank ℝ E4) ⊕
      (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)) → ℕ →
        Lp negativeSpinors 2 (volume : Measure EuStd) :=
    Sum.elim
      (fun i n => derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ (s n)))
      (fun ij n => secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs ij.2) (dirs ij.1)
        (toSection I _ (s n)))
  apply cauchySeq_of_finite_jet_bound
    (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n))
    (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)) jet B hB
  · intro m n
    have hf : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
        (s m - s n) = s m - s n := by rw [map_sub,hs m,hs n]
    have hh := hbound (s m - s n) hf
    have hsec : toSection I (riemannianVolumeMeasure I M g) (s m - s n) =
      toSection I (riemannianVolumeMeasure I M g) (s m) -
        toSection I (riemannianVolumeMeasure I M g) (s n) := rfl
    simpa only [hsec,map_sub,← dist_eq_norm,jet,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Sum.elim_inl,Sum.elim_inr,add_assoc] using hh
  · exact hv
  · intro j
    cases j with
    | inl i => exact h1 i
    | inr ij => exact h2 ij.1 ij.2

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Completing the SAME genuine smooth sequence produces its unique minimal
H2 lift over the given original L2 limit. The two-jet assumptions are ordinary
Lp Cauchy statements; no pre-existing higher-domain realization is supplied. -/
theorem exists_unique_negative_H2_limit_of_chart_twoJets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : NegativeL2Space C g)
    (hu : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hv : CauchySeq (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear I c d χ.contMDiff hc hd (dirs i)
      (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (dirs j) (dirs i) (toSection I _ (s n)))) :
    ∃! v : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 v) := by
  let : CompleteSpace (H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH2.h2Complete I g ρ a b ha hb
  have hh := negative_cauchySeq_H2_of_chart_twoJets g q hm hq ρ a b ha hb c d χ hc hd s hs hv h1 h2
  exact exists_unique_limit_of_cauchy
    (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).continuous
    (HermitianSectionH2.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) u hh hu

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- If the original L2 limit is already the inclusion of an old H2 section,
faithfulness identifies the newly completed limit with that SAME section. -/
theorem negative_tendsto_H2_of_chart_twoJets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop
      (𝓝 (HermitianSectionH2.inclusion I g ρ a b ha hb u)))
    (hv : CauchySeq (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)))
    (h1 : ∀ i, CauchySeq (fun n => derivativeL2Linear I c d χ.contMDiff hc hd (dirs i)
      (toSection I _ (s n))))
    (h2 : ∀ i j, CauchySeq (fun n => secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (dirs j) (dirs i) (toSection I _ (s n)))) :
    Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  obtain ⟨v,⟨hvi,hvlim⟩,_⟩ := exists_unique_negative_H2_limit_of_chart_twoJets
    g q hm hq ρ a b ha hb c d χ hc hd s hs _ hu hv h1 h2
  have hvu : v = u := HermitianSectionH2.inclusion_injective I g ρ a b ha hb hvi
  rwa [hvu] at hvlim

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary L2 convergence of value, first jets and ALL ordered second jets
of the SAME supported smooth sequence implies convergence in the original H2.
The old L2 convergence is derived from the actual reverse chart estimate. -/
theorem positive_tendsto_H2_of_raw_chart_twoJets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (HermitianSectionH2.inclusion I g ρ a b ha hb u) =
        HermitianSectionH2.inclusion I g ρ a b ha hb u)
    (G1 : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (G2 : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (hv : Tendsto (fun n => eLpNorm
      (chartCoordinatesLinear I c d χ (toSection I _ (s n)) -
        ⇑(chartL2 I g c d χ.contMDiff hc hd
          (HermitianSectionH2.inclusion I g ρ a b ha hb u))) 2 volume) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ (s n))) x (dirs i)) -
        ⇑(G1 i)) 2 volume) atTop (𝓝 0))
    (h2 : ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y =>
        fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ (s n))) y (dirs j)) x (dirs i)) -
        ⇑(G2 i j)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  have hvLp : Tendsto (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)) atTop
      (𝓝 (chartL2 I g c d χ.contMDiff hc hd
        (HermitianSectionH2.inclusion I g ρ a b ha hb u))) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply hv.congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n))).coeFn_toLp.sub EventuallyEq.rfl)).symm
  have huLp : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop
      (𝓝 (HermitianSectionH2.inclusion I g ρ a b ha hb u)) := by
    refine LocalizedReconstruction.tendsto_of_chart_tendsto I g c d χ.contMDiff hc hd
      (fun n => positiveSmoothEmbedding C g (s n))
      (HermitianSectionH2.inclusion I g ρ a b ha hb u) ?_ hu ?_
    · exact Eventually.of_forall fun n => by
        change multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
          (smoothEmbedding I _ (s n)) = smoothEmbedding I _ (s n)
        rw [multiplierL2_smooth,hs n]
    · simpa only [positiveSmoothEmbedding,chartL2_smoothEmbedding] using hvLp
  apply positive_tendsto_H2_of_chart_twoJets g q hm hq ρ a b ha hb c d χ hc hd
    s hs u huLp hvLp.cauchySeq
  · intro i
    apply Filter.Tendsto.cauchySeq (x := G1 i)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h1 i).congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i)).coeFn_toLp.sub EventuallyEq.rfl)).symm
  · intro i j
    apply Filter.Tendsto.cauchySeq (x := G2 i j)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h2 i j).congr
    intro n
    exact (eLpNorm_congr_ae ((secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs j) (dirs i)).coeFn_toLp.sub EventuallyEq.rfl)).symm

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary L2 convergence of value, first jets and ALL ordered second jets
of the SAME supported smooth sequence implies convergence in the original H2.
The old L2 convergence is derived from the actual reverse chart estimate. -/
theorem negative_tendsto_H2_of_raw_chart_twoJets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (HermitianSectionH2.inclusion I g ρ a b ha hb u) =
        HermitianSectionH2.inclusion I g ρ a b ha hb u)
    (G1 : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (G2 : Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) →
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (hv : Tendsto (fun n => eLpNorm
      (chartCoordinatesLinear I c d χ (toSection I _ (s n)) -
        ⇑(chartL2 I g c d χ.contMDiff hc hd
          (HermitianSectionH2.inclusion I g ρ a b ha hb u))) 2 volume) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ (s n))) x (dirs i)) -
        ⇑(G1 i)) 2 volume) atTop (𝓝 0))
    (h2 : ∀ i j, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y =>
        fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ (s n))) y (dirs j)) x (dirs i)) -
        ⇑(G2 i j)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  have hvLp : Tendsto (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)) atTop
      (𝓝 (chartL2 I g c d χ.contMDiff hc hd
        (HermitianSectionH2.inclusion I g ρ a b ha hb u))) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply hv.congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n))).coeFn_toLp.sub EventuallyEq.rfl)).symm
  have huLp : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop
      (𝓝 (HermitianSectionH2.inclusion I g ρ a b ha hb u)) := by
    refine LocalizedReconstruction.tendsto_of_chart_tendsto I g c d χ.contMDiff hc hd
      (fun n => negativeSmoothEmbedding C g (s n))
      (HermitianSectionH2.inclusion I g ρ a b ha hb u) ?_ hu ?_
    · exact Eventually.of_forall fun n => by
        change multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
          (smoothEmbedding I _ (s n)) = smoothEmbedding I _ (s n)
        rw [multiplierL2_smooth,hs n]
    · simpa only [negativeSmoothEmbedding,chartL2_smoothEmbedding] using hvLp
  apply negative_tendsto_H2_of_chart_twoJets g q hm hq ρ a b ha hb c d χ hc hd
    s hs u huLp hvLp.cauchySeq
  · intro i
    apply Filter.Tendsto.cauchySeq (x := G1 i)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h1 i).congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs i)).coeFn_toLp.sub EventuallyEq.rfl)).symm
  · intro i j
    apply Filter.Tendsto.cauchySeq (x := G2 i j)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (h2 i j).congr
    intro n
    exact (eLpNorm_congr_ae ((secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (dirs j) (dirs i)).coeFn_toLp.sub EventuallyEq.rfl)).symm

end IndexTheory.Index.Spin4.SupportedH2Convergence4
#lint- only unusedArguments simpNF synTaut
