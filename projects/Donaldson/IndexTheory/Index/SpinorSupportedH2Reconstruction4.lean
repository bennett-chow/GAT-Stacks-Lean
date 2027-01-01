import IndexTheory.Index.SpinorSmoothH2Peetre4
import IndexTheory.Index.SpinorH2Dirac4
import IndexTheory.Index.SpinorSupportedH1Convergence4
import Mathlib.Tactic.Linter

/-! Genuine supported reconstruction in the existing minimal H2 carrier.
The estimate is derived from actual reference Peetre, first-order coefficient
bounds and supported original-H1 reconstruction. No H2 reverse estimate or
third derivative is supplied as an assumption. -/
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SupportedH2Reconstruction4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH2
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
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
  (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A uniform two-jet estimate for the OLD H1 norm of the actual Dirac image
of a cutoff section. The compact extension and larger cutoff are constructed. -/
theorem exists_positive_cutoff_Dirac_oldH1_le_twoJets
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb
        (positiveTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  classical
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (I := I) (C := C) c d χ hc hd
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors :=
    fun j => extendedPositiveCoefficient A g q c d hK hKd (some j)
  let bc : EuStd → positiveSpinors →L[ℝ] negativeSpinors :=
    extendedPositiveCoefficient A g q c d hK hKd none
  have hac j := extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)
  have hbc := extendedPositiveCoefficient_properties A g q R c d hK hKd none
  obtain ⟨B,hB,hbound⟩ := EuclideanH2Upper.exists_firstOrder_H2_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  obtain ⟨T,hT,hreconstruct⟩ := exists_negative_oldH1_le_chart_of_support
    A g q R ρ a b ha hb c d ⟨η,hη⟩ hηc hηd (tsupport (χ : M → ℝ)) he
  refine ⟨T * ((1 + Module.finrank ℝ E4) * B), by positivity, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let out := positiveTestOperator A g q hm R (smoothMultiplier I μ χ.contMDiff s)
  let ψ := chartCoordinatesLinear I c d χ (toSection I μ s)
  have hψ := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ s)
  have h0 := chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I μ s)
  have h1 i := chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd (toSection I μ s) (dirs i)
  have h2 i j := secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
    (toSection I μ s) (dirs j) (dirs i)
  obtain ⟨hp,hp1,hp0b,hp1b⟩ := hbound ψ hψ h0 h1 h2
  have hcoord := FirstJetImage4.positive_cutoff_extended_coordinates A g q hm R c d
    χ.contMDiff hc hd hK hKd (Subset.refl _) η he s
  have hsupport : tsupport (fun x => ‖toSection I μ out x‖) ⊆ tsupport (χ : M → ℝ) :=
    (tsupport_bundleDiracPlus_subset A g q
      (χ • toSection I μ s)).trans (DiracChartEstimate4.tsupport_norm_cutoff_section χ (toSection I μ s))
  have hv : ‖smoothChartL2 I g c d hη hηc hηd out‖ =
      ‖hp.toLp (firstOrder ac bc dirs ψ)‖ := by
    change ‖(chartCoordinates_memLp I c d hη hηc hηd (toSection I μ out)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    exact congrArg (fun z => (eLpNorm z 2 volume).toReal) hcoord
  have hj i : ‖derivativeL2Linear I c d hη hηc hηd (dirs i) (toSection I μ out)‖ =
      ‖(hp1 i).toLp (fun x => fderiv ℝ (firstOrder ac bc dirs ψ) x (dirs i))‖ := by
    change ‖(chartCoordinates_fderiv_memLp I c d hη hηc hηd (toSection I μ out) (dirs i)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    congr 2
    exact congrArg (fun z : EuStd → negativeSpinors => fun x : EuStd => fderiv ℝ z x (dirs i)) hcoord
  have hrec := hreconstruct out hsupport
  change ‖smoothEmbeddingH1 I g ρ a b ha hb out‖ ≤ T *
    (‖smoothChartL2 I g c d hη hηc hηd out‖ +
      ∑ i, ‖derivativeL2Linear I c d hη hηc hηd (dirs i) (toSection I μ out)‖) at hrec
  rw [hv] at hrec
  simp_rw [hj] at hrec
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp1b i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hh := hrec.trans (mul_le_mul_of_nonneg_left (add_le_add hp0b hsum) hT)
  let N := ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
    ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I μ s)‖ +
    ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i) (toSection I μ s)‖
  change ‖smoothEmbeddingH1 I g ρ a b ha hb out‖ ≤ T *
    (B * N + (Module.finrank ℝ E4 : ℝ) * (B * N)) at hh
  exact hh.trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- A uniform two-jet estimate for the OLD H1 norm of the actual Dirac image
of a cutoff section. The compact extension and larger cutoff are constructed. -/
theorem exists_negative_cutoff_Dirac_oldH1_le_twoJets
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb
        (negativeTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  classical
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (I := I) (C := C) c d χ hc hd
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors :=
    fun j => extendedNegativeCoefficient A g q c d hK hKd (some j)
  let bc : EuStd → negativeSpinors →L[ℝ] positiveSpinors :=
    extendedNegativeCoefficient A g q c d hK hKd none
  have hac j := extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)
  have hbc := extendedNegativeCoefficient_properties A g q R c d hK hKd none
  obtain ⟨B,hB,hbound⟩ := EuclideanH2Upper.exists_firstOrder_H2_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  obtain ⟨T,hT,hreconstruct⟩ := exists_positive_oldH1_le_chart_of_support
    A g q R ρ a b ha hb c d ⟨η,hη⟩ hηc hηd (tsupport (χ : M → ℝ)) he
  refine ⟨T * ((1 + Module.finrank ℝ E4) * B), by positivity, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let out := negativeTestOperator A g q hm R (smoothMultiplier I μ χ.contMDiff s)
  let ψ := chartCoordinatesLinear I c d χ (toSection I μ s)
  have hψ := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ s)
  have h0 := chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I μ s)
  have h1 i := chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd (toSection I μ s) (dirs i)
  have h2 i j := secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
    (toSection I μ s) (dirs j) (dirs i)
  obtain ⟨hp,hp1,hp0b,hp1b⟩ := hbound ψ hψ h0 h1 h2
  have hcoord := FirstJetImage4.negative_cutoff_extended_coordinates A g q hm R c d
    χ.contMDiff hc hd hK hKd (Subset.refl _) η he s
  have hsupport : tsupport (fun x => ‖toSection I μ out x‖) ⊆ tsupport (χ : M → ℝ) :=
    (tsupport_bundleDiracMinus_subset A g q
      (χ • toSection I μ s)).trans (DiracChartEstimate4.tsupport_norm_cutoff_section χ (toSection I μ s))
  have hv : ‖smoothChartL2 I g c d hη hηc hηd out‖ =
      ‖hp.toLp (firstOrder ac bc dirs ψ)‖ := by
    change ‖(chartCoordinates_memLp I c d hη hηc hηd (toSection I μ out)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    exact congrArg (fun z => (eLpNorm z 2 volume).toReal) hcoord
  have hj i : ‖derivativeL2Linear I c d hη hηc hηd (dirs i) (toSection I μ out)‖ =
      ‖(hp1 i).toLp (fun x => fderiv ℝ (firstOrder ac bc dirs ψ) x (dirs i))‖ := by
    change ‖(chartCoordinates_fderiv_memLp I c d hη hηc hηd (toSection I μ out) (dirs i)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    congr 2
    exact congrArg (fun z : EuStd → positiveSpinors => fun x : EuStd => fderiv ℝ z x (dirs i)) hcoord
  have hrec := hreconstruct out hsupport
  change ‖smoothEmbeddingH1 I g ρ a b ha hb out‖ ≤ T *
    (‖smoothChartL2 I g c d hη hηc hηd out‖ +
      ∑ i, ‖derivativeL2Linear I c d hη hηc hηd (dirs i) (toSection I μ out)‖) at hrec
  rw [hv] at hrec
  simp_rw [hj] at hrec
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp1b i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hh := hrec.trans (mul_le_mul_of_nonneg_left (add_le_add hp0b hsum) hT)
  let N := ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
    ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I μ s)‖ +
    ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i) (toSection I μ s)‖
  change ‖smoothEmbeddingH1 I g ρ a b ha hb out‖ ≤ T *
    (B * N + (Module.finrank ℝ E4 : ℝ) * (B * N)) at hh
  exact hh.trans_eq (by ring)

set_option backward.isDefEq.respectTransparency true in
private theorem positive_H2_cutoff_bound_of_lower
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
    (P : ℝ) (hP : 0 ≤ P)
    (hp : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ P *
        (‖positiveSmoothEmbedding C g s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  obtain ⟨T,hT,hupper⟩ := exists_positive_cutoff_Dirac_oldH1_le_twoJets
    g q hm ρ a b ha hb c d χ hc hd A R
  obtain ⟨L,hL,hvalue⟩ := exists_smoothMultiplier_norm_le_chart
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
  refine ⟨P * (L + T), mul_nonneg hP (add_nonneg hL.le hT), ?_⟩
  intro s
  have hs := hp (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  simp only [LinearIsometry.norm_map] at hs
  have hv := hvalue s
  have hu := hupper s
  let V := ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖
  let N := V +
    ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
    ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i) (toSection I _ s)‖
  have hVN : V ≤ N := by
    dsimp only [N]
    have h1 : 0 ≤ ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i) (toSection I _ s)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [h1,h2]
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hVN hL.le)
  have hh := hs.trans (mul_le_mul_of_nonneg_left (add_le_add hv' hu) hP)
  change _ ≤ P * (L * N + T * N) at hh
  exact hh.trans_eq (by ring)


set_option backward.isDefEq.respectTransparency true in
private theorem negative_H2_cutoff_bound_of_lower
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
    (P : ℝ) (hP : 0 ≤ P)
    (hp : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ P *
        (‖negativeSmoothEmbedding C g s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  obtain ⟨T,hT,hupper⟩ := exists_negative_cutoff_Dirac_oldH1_le_twoJets
    g q hm ρ a b ha hb c d χ hc hd A R
  obtain ⟨L,hL,hvalue⟩ := exists_smoothMultiplier_norm_le_chart
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
  refine ⟨P * (L + T), mul_nonneg hP (add_nonneg hL.le hT), ?_⟩
  intro s
  have hs := hp (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  simp only [LinearIsometry.norm_map] at hs
  have hv := hvalue s
  have hu := hupper s
  let V := ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖
  let N := V +
    ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
    ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i) (toSection I _ s)‖
  have hVN : V ≤ N := by
    dsimp only [N]
    have h1 : 0 ≤ ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i) (toSection I _ s)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [h1,h2]
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hVN hL.le)
  have hh := hs.trans (mul_le_mul_of_nonneg_left (add_le_add hv' hu) hP)
  change _ ≤ P * (L * N + T * N) at hh
  exact hh.trans_eq (by ring)


variable [SigmaCompactSpace M] [BoundarylessManifold I M]
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- The actual reference Peetre estimate and the proved Dirac-image estimate
control original H2 of a cutoff by the ordinary chart value and ALL ordered
first and second jets. The single constant precedes every section. -/
theorem exists_positive_H2_cutoff_le_twoJets :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖positiveSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖negativeSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    SmoothH2Peetre4.simultaneous_reference_smooth_H2_Peetre (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,_⟩ := lower
  exact positive_H2_cutoff_bound_of_lower g q hm ρ a b ha hb c d χ hc hd A R P hP hp

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Supported positive sections are reconstructed in the SAME minimal H2
from a fixed cutoff's actual ordinary two-jet. -/
theorem exists_positive_H2_le_twoJets_of_fixed :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s = s →
      ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  obtain ⟨B,hB,hbound⟩ := exists_positive_H2_cutoff_le_twoJets g q hm ρ a b ha hb c d χ hc hd hq
  refine ⟨B,hB,fun s hs => ?_⟩
  simpa only [hs] using hbound s

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- The actual reference Peetre estimate and the proved Dirac-image estimate
control original H2 of a cutoff by the ordinary chart value and ALL ordered
first and second jets. The single constant precedes every section. -/
theorem exists_negative_H2_cutoff_le_twoJets :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖positiveSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖negativeSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    SmoothH2Peetre4.simultaneous_reference_smooth_H2_Peetre (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,_,hp⟩ := lower
  exact negative_H2_cutoff_bound_of_lower g q hm ρ a b ha hb c d χ hc hd A R P hP hp

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Supported negative sections are reconstructed in the SAME minimal H2
from a fixed cutoff's actual ordinary two-jet. -/
theorem exists_negative_H2_le_twoJets_of_fixed :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s = s →
      ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  obtain ⟨B,hB,hbound⟩ := exists_negative_H2_cutoff_le_twoJets g q hm ρ a b ha hb c d χ hc hd hq
  refine ⟨B,hB,fun s hs => ?_⟩
  simpa only [hs] using hbound s

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Concrete support formulation: the SAME fixed outer cutoff is one on K.
The set may be compact, but no extra compactness premise is needed because the
outer cutoff already has compact support in both genuine charts. -/
theorem exists_positive_H2_le_twoJets_of_support (K : Set M)
    (hone : ∀ x ∈ K, χ x = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ⊆ K →
      ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  obtain ⟨B,hB,hbound⟩ := exists_positive_H2_le_twoJets_of_fixed
    g q hm ρ a b ha hb c d χ hc hd hq
  refine ⟨B,hB,?_⟩
  intro s hs
  apply hbound s
  apply ContMDiffSection.ext
  intro x
  change χ x • toSection I (riemannianVolumeMeasure I M g) s x =
    toSection I (riemannianVolumeMeasure I M g) s x
  by_cases hx : x ∈ K
  · rw [hone x hx,one_smul]
  · have hz : toSection I (riemannianVolumeMeasure I M g) s x = 0 := by
      apply norm_eq_zero.mp
      exact image_eq_zero_of_notMem_tsupport
        (f := fun y => ‖toSection I (riemannianVolumeMeasure I M g) s y‖)
        (fun h => hx (hs h))
    simp only [hz,smul_zero]

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Concrete support formulation: the SAME fixed outer cutoff is one on K.
The set may be compact, but no extra compactness premise is needed because the
outer cutoff already has compact support in both genuine charts. -/
theorem exists_negative_H2_le_twoJets_of_support (K : Set M)
    (hone : ∀ x ∈ K, χ x = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ⊆ K →
      ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      B * (‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ +
        ∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (dirs j) (dirs i)
          (toSection I _ s)‖) := by
  obtain ⟨B,hB,hbound⟩ := exists_negative_H2_le_twoJets_of_fixed
    g q hm ρ a b ha hb c d χ hc hd hq
  refine ⟨B,hB,?_⟩
  intro s hs
  apply hbound s
  apply ContMDiffSection.ext
  intro x
  change χ x • toSection I (riemannianVolumeMeasure I M g) s x =
    toSection I (riemannianVolumeMeasure I M g) s x
  by_cases hx : x ∈ K
  · rw [hone x hx,one_smul]
  · have hz : toSection I (riemannianVolumeMeasure I M g) s x = 0 := by
      apply norm_eq_zero.mp
      exact image_eq_zero_of_notMem_tsupport
        (f := fun y => ‖toSection I (riemannianVolumeMeasure I M g) s y‖)
        (fun h => hx (hs h))
    simp only [hz,smul_zero]

end IndexTheory.Index.Spin4.SupportedH2Reconstruction4
#lint- only unusedArguments simpNF synTaut
