import IndexTheory.Index.SpinorSmoothH4Peetre4
import IndexTheory.Index.EuclideanH4Upper
import IndexTheory.Index.SpinorSupportedH3Reconstruction4
import IndexTheory.Index.SpinorH3Dirac4
import IndexTheory.Index.SpinorSupportedH2Reconstruction4
import IndexTheory.Index.SpinorH2Dirac4
import IndexTheory.Index.SpinorSupportedH1Convergence4
import Mathlib.Tactic.Linter

/-! Supported bounds in the original H4 graph, proved from the original H3 reverse estimate, Euclidean coefficient calculus, and smooth H4 Peetre. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SupportedH4Reconstruction4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH2
open HermitianSectionH3 HermitianSectionH4 SupportedH2Reconstruction4 SupportedH3Reconstruction4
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


include hq in
set_option backward.isDefEq.respectTransparency true in
/-- The original H3 norm of the actual cutoff Dirac image is bounded by all
ordinary input jets through order four. The constant precedes the section and
its common jet bound; no H4 operator bound is used. -/
theorem exists_positive_cutoff_Dirac_H3_le_fourJets
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : PositiveSmoothL2 C g) (N : ℝ), 0 ≤ N →
      ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd s‖ ≤ N →
      (∀ i, ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ ≤ N) →
      (∀ i j, ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ s)‖ ≤ N) →
      (∀ i j k, ‖thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ s)‖ ≤ N) →
      (∀ i j k l, ‖fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ s)‖ ≤ N) →
      ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (positiveTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤ B * N := by
  classical
  have outer := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (I := I) (C := C) c d χ hc hd
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩ := outer
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors :=
    fun j => extendedPositiveCoefficient A g q c d hK hKd (some j)
  let bc : EuStd → positiveSpinors →L[ℝ] negativeSpinors :=
    extendedPositiveCoefficient A g q c d hK hKd none
  have hac j := extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)
  have hbc := extendedPositiveCoefficient_properties A g q R c d hK hKd none
  have lo := EuclideanH2Upper.exists_firstOrder_H2_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  obtain ⟨B,hB,hbound⟩ := lo
  have hi := EuclideanH3Upper.exists_firstOrder_second_output_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  obtain ⟨D,hD,hsecond⟩ := hi
  have top := EuclideanH4Upper.exists_firstOrder_third_output_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  obtain ⟨E,hE,hthird⟩ := top
  have reverse := exists_negative_H3_le_threeJets_of_support (C := C)
    g q hm hq ρ a b ha hb c d ⟨η,hη⟩ hηc hηd (tsupport (χ : M → ℝ)) he
  obtain ⟨T,hT,hreconstruct⟩ := reverse
  let m : ℝ := Module.finrank ℝ E4
  let Q : ℝ := 1 + m + m*m
  let Z : ℝ := B*Q+D+E
  have hQ : 0 ≤ Q := by dsimp [Q,m]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨T*Z, mul_nonneg hT hZ, ?_⟩
  intro s N hN hn0 hn1 hn2 hn3 hn4
  let μ := riemannianVolumeMeasure I M g
  let out := positiveTestOperator A g q hm R (smoothMultiplier I μ χ.contMDiff s)
  let ψ := chartCoordinatesLinear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ (toSection I μ s)
  have hψ := chartCoordinates_contDiff (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s)
  have h0 := chartCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s)
  have h1 i := chartCoordinates_fderiv_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s) (dirs i)
  have h2 i j := secondDerivativeCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s) (dirs i) (dirs j)
  have h3 i j k := thirdDerivativeCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s) (dirs i) (dirs j) (dirs k)
  have h4 i j k l := fourthDerivativeCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s) (dirs i) (dirs j) (dirs k) (dirs l)
  have lowdata := hbound ψ hψ h0 h1 (fun i j => h2 j i)
  obtain ⟨hp,hp1,hp0b,hp1b⟩ := lowdata
  have highdata := hsecond ψ hψ h0 h1 h2 h3 N hN hn0 hn1 hn2 hn3
  obtain ⟨hp2,hp2b⟩ := highdata
  have topdata := hthird ψ hψ h0 h1 h2 h3 h4 N hN hn0 hn1 hn2 hn3 hn4
  obtain ⟨hp3,hp3b⟩ := topdata
  have hcoord := FirstJetImage4.positive_cutoff_extended_coordinates A g q hm R c d
    χ.contMDiff hc hd hK hKd (Subset.refl _) η he s
  have hsupport : tsupport (fun x => ‖toSection I μ out x‖) ⊆ tsupport (χ : M → ℝ) :=
    (tsupport_bundleDiracPlus_subset A g q
      (χ • toSection I μ s)).trans (DiracChartEstimate4.tsupport_norm_cutoff_section χ (toSection I μ s))
  have hv : ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d hη hηc hηd out‖ =
      ‖hp.toLp (firstOrder ac bc dirs ψ)‖ := by
    change ‖(chartCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (toSection I μ out)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    exact congrArg (fun z => (eLpNorm z 2 volume).toReal) hcoord
  have hj i : ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (dirs i) (toSection I μ out)‖ =
      ‖(hp1 i).toLp (fun x => fderiv ℝ (firstOrder ac bc dirs ψ) x (dirs i))‖ := by
    change ‖(chartCoordinates_fderiv_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (toSection I μ out) (dirs i)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    congr 2
    exact congrArg (fun z : EuStd → negativeSpinors => fun x : EuStd => fderiv ℝ z x (dirs i)) hcoord
  have hjj i j : ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (dirs i) (dirs j) (toSection I μ out)‖ =
      ‖(hp2 i j).toLp _‖ := by
    change ‖(secondDerivativeCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (toSection I μ out) (dirs i) (dirs j)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    congr 2
    exact congrArg (fun z : EuStd → negativeSpinors => fun x : EuStd =>
      fderiv ℝ (fun y => fderiv ℝ z y (dirs i)) x (dirs j)) hcoord
  have hjjj i j k : ‖thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (dirs i) (dirs j) (dirs k) (toSection I μ out)‖ =
      ‖(hp3 i j k).toLp _‖ := by
    change ‖(thirdDerivativeCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (toSection I μ out) (dirs i) (dirs j) (dirs k)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    congr 2
    exact congrArg (fun z : EuStd → negativeSpinors => fun x : EuStd =>
      fderiv ℝ (fun y => fderiv ℝ (fun t => fderiv ℝ z t (dirs i)) y (dirs j)) x (dirs k)) hcoord
  have hsum1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn1 i)
  have hsum2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hn2 j i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum1 hsum2
  have hlow : ‖h0.toLp ψ‖ + (∑ i, ‖(h1 i).toLp _‖) + (∑ i, ∑ j, ‖(h2 j i).toLp _‖) ≤ Q*N := by
    change ‖h0.toLp ψ‖ ≤ N at hn0
    dsimp only [Q,m]
    change (∑ i, ‖(h1 i).toLp _‖) ≤ (Module.finrank ℝ E4 : ℝ)*N at hsum1
    change (∑ i, ∑ j, ‖(h2 j i).toLp _‖) ≤ (Module.finrank ℝ E4 : ℝ)*((Module.finrank ℝ E4 : ℝ)*N) at hsum2
    nlinarith only [hn0,hsum1,hsum2]
  have hvb := hp0b.trans (mul_le_mul_of_nonneg_left hlow hB)
  have hZ0 : B*Q ≤ Z := by dsimp only [Z]; linarith
  have hZ2 : D ≤ Z := by have := mul_nonneg hB hQ; dsimp only [Z]; linarith
  have hZ3 : E ≤ Z := by have := mul_nonneg hB hQ; dsimp only [Z]; linarith
  have hnout0 : ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d hη hηc hηd out‖ ≤ Z*N :=
by
    calc
      _ ≤ B*(Q*N) := hv.trans_le hvb
      _ = (B*Q)*N := by ring
      _ ≤ Z*N := mul_le_mul_of_nonneg_right hZ0 hN
  have hnout1 i : ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (dirs i) (toSection I μ out)‖ ≤ Z*N := by
    have h := (hj i).trans_le ((hp1b i).trans (mul_le_mul_of_nonneg_left hlow hB))
    calc
      _ ≤ B*(Q*N) := h
      _ = (B*Q)*N := by ring
      _ ≤ Z*N := mul_le_mul_of_nonneg_right hZ0 hN
  have hnout2 i j : ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (dirs i) (dirs j) (toSection I μ out)‖ ≤ Z*N :=
    ((hjj i j).trans_le (hp2b i j)).trans (mul_le_mul_of_nonneg_right hZ2 hN)
  have hnout3 i j k : ‖thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd (dirs i) (dirs j) (dirs k) (toSection I μ out)‖ ≤ Z*N :=
    ((hjjj i j k).trans_le (hp3b i j k)).trans (mul_le_mul_of_nonneg_right hZ3 hN)
  exact (hreconstruct out (Z*N) hsupport (mul_nonneg hZ hN) hnout0 hnout1 hnout2 hnout3).trans_eq (by ring)

include hq in
set_option backward.isDefEq.respectTransparency true in
/-- The original H3 norm of the actual cutoff Dirac image is bounded by all
ordinary input jets through order four. The constant precedes the section and
its common jet bound; no H4 operator bound is used. -/
theorem exists_negative_cutoff_Dirac_H3_le_fourJets
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : NegativeSmoothL2 C g) (N : ℝ), 0 ≤ N →
      ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd s‖ ≤ N →
      (∀ i, ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ ≤ N) →
      (∀ i j, ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ s)‖ ≤ N) →
      (∀ i j k, ‖thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ s)‖ ≤ N) →
      (∀ i j k l, ‖fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ s)‖ ≤ N) →
      ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (negativeTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤ B * N := by
  classical
  have outer := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (I := I) (C := C) c d χ hc hd
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩ := outer
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors :=
    fun j => extendedNegativeCoefficient A g q c d hK hKd (some j)
  let bc : EuStd → negativeSpinors →L[ℝ] positiveSpinors :=
    extendedNegativeCoefficient A g q c d hK hKd none
  have hac j := extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)
  have hbc := extendedNegativeCoefficient_properties A g q R c d hK hKd none
  have lo := EuclideanH2Upper.exists_firstOrder_H2_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  obtain ⟨B,hB,hbound⟩ := lo
  have hi := EuclideanH3Upper.exists_firstOrder_second_output_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  obtain ⟨D,hD,hsecond⟩ := hi
  have top := EuclideanH4Upper.exists_firstOrder_third_output_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  obtain ⟨E,hE,hthird⟩ := top
  have reverse := exists_positive_H3_le_threeJets_of_support (C := C)
    g q hm hq ρ a b ha hb c d ⟨η,hη⟩ hηc hηd (tsupport (χ : M → ℝ)) he
  obtain ⟨T,hT,hreconstruct⟩ := reverse
  let m : ℝ := Module.finrank ℝ E4
  let Q : ℝ := 1 + m + m*m
  let Z : ℝ := B*Q+D+E
  have hQ : 0 ≤ Q := by dsimp [Q,m]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨T*Z, mul_nonneg hT hZ, ?_⟩
  intro s N hN hn0 hn1 hn2 hn3 hn4
  let μ := riemannianVolumeMeasure I M g
  let out := negativeTestOperator A g q hm R (smoothMultiplier I μ χ.contMDiff s)
  let ψ := chartCoordinatesLinear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ (toSection I μ s)
  have hψ := chartCoordinates_contDiff (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s)
  have h0 := chartCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s)
  have h1 i := chartCoordinates_fderiv_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s) (dirs i)
  have h2 i j := secondDerivativeCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s) (dirs i) (dirs j)
  have h3 i j k := thirdDerivativeCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s) (dirs i) (dirs j) (dirs k)
  have h4 i j k l := fourthDerivativeCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (toSection I μ s) (dirs i) (dirs j) (dirs k) (dirs l)
  have lowdata := hbound ψ hψ h0 h1 (fun i j => h2 j i)
  obtain ⟨hp,hp1,hp0b,hp1b⟩ := lowdata
  have highdata := hsecond ψ hψ h0 h1 h2 h3 N hN hn0 hn1 hn2 hn3
  obtain ⟨hp2,hp2b⟩ := highdata
  have topdata := hthird ψ hψ h0 h1 h2 h3 h4 N hN hn0 hn1 hn2 hn3 hn4
  obtain ⟨hp3,hp3b⟩ := topdata
  have hcoord := FirstJetImage4.negative_cutoff_extended_coordinates A g q hm R c d
    χ.contMDiff hc hd hK hKd (Subset.refl _) η he s
  have hsupport : tsupport (fun x => ‖toSection I μ out x‖) ⊆ tsupport (χ : M → ℝ) :=
    (tsupport_bundleDiracMinus_subset A g q
      (χ • toSection I μ s)).trans (DiracChartEstimate4.tsupport_norm_cutoff_section χ (toSection I μ s))
  have hv : ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d hη hηc hηd out‖ =
      ‖hp.toLp (firstOrder ac bc dirs ψ)‖ := by
    change ‖(chartCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (toSection I μ out)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    exact congrArg (fun z => (eLpNorm z 2 volume).toReal) hcoord
  have hj i : ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (dirs i) (toSection I μ out)‖ =
      ‖(hp1 i).toLp (fun x => fderiv ℝ (firstOrder ac bc dirs ψ) x (dirs i))‖ := by
    change ‖(chartCoordinates_fderiv_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (toSection I μ out) (dirs i)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    congr 2
    exact congrArg (fun z : EuStd → positiveSpinors => fun x : EuStd => fderiv ℝ z x (dirs i)) hcoord
  have hjj i j : ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (dirs i) (dirs j) (toSection I μ out)‖ =
      ‖(hp2 i j).toLp _‖ := by
    change ‖(secondDerivativeCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (toSection I μ out) (dirs i) (dirs j)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    congr 2
    exact congrArg (fun z : EuStd → positiveSpinors => fun x : EuStd =>
      fderiv ℝ (fun y => fderiv ℝ z y (dirs i)) x (dirs j)) hcoord
  have hjjj i j k : ‖thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (dirs i) (dirs j) (dirs k) (toSection I μ out)‖ =
      ‖(hp3 i j k).toLp _‖ := by
    change ‖(thirdDerivativeCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (toSection I μ out) (dirs i) (dirs j) (dirs k)).toLp _‖ = _
    simp only [Lp.norm_toLp]
    congr 2
    exact congrArg (fun z : EuStd → positiveSpinors => fun x : EuStd =>
      fderiv ℝ (fun y => fderiv ℝ (fun t => fderiv ℝ z t (dirs i)) y (dirs j)) x (dirs k)) hcoord
  have hsum1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn1 i)
  have hsum2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hn2 j i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum1 hsum2
  have hlow : ‖h0.toLp ψ‖ + (∑ i, ‖(h1 i).toLp _‖) + (∑ i, ∑ j, ‖(h2 j i).toLp _‖) ≤ Q*N := by
    change ‖h0.toLp ψ‖ ≤ N at hn0
    dsimp only [Q,m]
    change (∑ i, ‖(h1 i).toLp _‖) ≤ (Module.finrank ℝ E4 : ℝ)*N at hsum1
    change (∑ i, ∑ j, ‖(h2 j i).toLp _‖) ≤ (Module.finrank ℝ E4 : ℝ)*((Module.finrank ℝ E4 : ℝ)*N) at hsum2
    nlinarith only [hn0,hsum1,hsum2]
  have hvb := hp0b.trans (mul_le_mul_of_nonneg_left hlow hB)
  have hZ0 : B*Q ≤ Z := by dsimp only [Z]; linarith
  have hZ2 : D ≤ Z := by have := mul_nonneg hB hQ; dsimp only [Z]; linarith
  have hZ3 : E ≤ Z := by have := mul_nonneg hB hQ; dsimp only [Z]; linarith
  have hnout0 : ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d hη hηc hηd out‖ ≤ Z*N :=
by
    calc
      _ ≤ B*(Q*N) := hv.trans_le hvb
      _ = (B*Q)*N := by ring
      _ ≤ Z*N := mul_le_mul_of_nonneg_right hZ0 hN
  have hnout1 i : ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (dirs i) (toSection I μ out)‖ ≤ Z*N := by
    have h := (hj i).trans_le ((hp1b i).trans (mul_le_mul_of_nonneg_left hlow hB))
    calc
      _ ≤ B*(Q*N) := h
      _ = (B*Q)*N := by ring
      _ ≤ Z*N := mul_le_mul_of_nonneg_right hZ0 hN
  have hnout2 i j : ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (dirs i) (dirs j) (toSection I μ out)‖ ≤ Z*N :=
    ((hjj i j).trans_le (hp2b i j)).trans (mul_le_mul_of_nonneg_right hZ2 hN)
  have hnout3 i j k : ‖thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd (dirs i) (dirs j) (dirs k) (toSection I μ out)‖ ≤ Z*N :=
    ((hjjj i j k).trans_le (hp3b i j k)).trans (mul_le_mul_of_nonneg_right hZ3 hN)
  exact (hreconstruct out (Z*N) hsupport (mul_nonneg hZ hN) hnout0 hnout1 hnout2 hnout3).trans_eq (by ring)

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- A genuine uniform original-H4 cutoff reconstruction estimate, with all
ordinary chart derivatives through four bounded by the same N. -/
theorem exists_positive_H4_cutoff_le_fourJets :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : PositiveSmoothL2 C g) (N : ℝ), 0 ≤ N →
      ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd s‖ ≤ N →
      (∀ i, ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ ≤ N) →
      (∀ i j, ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ s)‖ ≤ N) →
      (∀ i j k, ‖thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ s)‖ ≤ N) →
      (∀ i j k l, ‖fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ s)‖ ≤ N) →
      ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  classical
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower := SmoothH4Peetre4.simultaneous_reference_smooth_H4_le_H3_graph
    (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  have image := exists_positive_cutoff_Dirac_H3_le_fourJets
    (C := C) g q hm hq ρ a b ha hb c d χ hc hd A R
  obtain ⟨T,hT,ht⟩ := image
  have old := SupportedH3Reconstruction4.exists_positive_H3_cutoff_le_threeJets
    (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  obtain ⟨L,hL,hl⟩ := old
  refine ⟨P*(L+T),mul_nonneg hP (add_nonneg hL hT),?_⟩
  intro s N hN hn0 hn1 hn2 hn3 hn4
  have hbase := hl s N hN hn0 hn1 hn2 hn3
  have himage := ht s N hN hn0 hn1 hn2 hn3 hn4
  have hPeetre := hp (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  exact (hPeetre.trans (mul_le_mul_of_nonneg_left (add_le_add hbase himage) hP)).trans_eq (by ring)

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- A genuine uniform original-H4 cutoff reconstruction estimate, with all
ordinary chart derivatives through four bounded by the same N. -/
theorem exists_negative_H4_cutoff_le_fourJets :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : NegativeSmoothL2 C g) (N : ℝ), 0 ≤ N →
      ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd s‖ ≤ N →
      (∀ i, ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ ≤ N) →
      (∀ i j, ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ s)‖ ≤ N) →
      (∀ i j k, ‖thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ s)‖ ≤ N) →
      (∀ i j k l, ‖fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ s)‖ ≤ N) →
      ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  classical
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower := SmoothH4Peetre4.simultaneous_reference_smooth_H4_le_H3_graph
    (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  have image := exists_negative_cutoff_Dirac_H3_le_fourJets
    (C := C) g q hm hq ρ a b ha hb c d χ hc hd A R
  obtain ⟨T,hT,ht⟩ := image
  have old := SupportedH3Reconstruction4.exists_negative_H3_cutoff_le_threeJets
    (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  obtain ⟨L,hL,hl⟩ := old
  refine ⟨P*(L+T),mul_nonneg hP (add_nonneg hL hT),?_⟩
  intro s N hN hn0 hn1 hn2 hn3 hn4
  have hbase := hl s N hN hn0 hn1 hn2 hn3
  have himage := ht s N hN hn0 hn1 hn2 hn3 hn4
  have hPeetre := hn (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  exact (hPeetre.trans (mul_le_mul_of_nonneg_left (add_le_add hbase himage) hP)).trans_eq (by ring)

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Uniform reconstruction of actual supported smooth sections in the SAME H4.
The fixed outer cutoff equals one on K. Every ordered jet has the common bound N. -/
theorem exists_positive_H4_le_fourJets_of_support (K : Set M)
    (hone : ∀ x ∈ K, χ x = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : PositiveSmoothL2 C g) (N : ℝ),
      tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ⊆ K →
      0 ≤ N →
      ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd s‖ ≤ N →
      (∀ i, ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ ≤ N) →
      (∀ i j, ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ s)‖ ≤ N) →
      (∀ i j k, ‖thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ s)‖ ≤ N) →
      (∀ i j k l, ‖fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ s)‖ ≤ N) →
      ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ B*N := by
  have cutoff := exists_positive_H4_cutoff_le_fourJets (C := C)
    g q hm hq ρ a b ha hb c d χ hc hd
  obtain ⟨B,hB,hbound⟩ := cutoff
  refine ⟨B,hB,?_⟩
  intro s N hs hN h0 h1 h2 h3 h4
  have he : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s = s := by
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
  have heN := congrArg (fun t : PositiveSmoothL2 C g =>
    ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖) he
  exact heN.symm.trans_le (hbound s N hN h0 h1 h2 h3 h4)


include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Uniform reconstruction of actual supported smooth sections in the SAME H4.
The fixed outer cutoff equals one on K. Every ordered jet has the common bound N. -/
theorem exists_negative_H4_le_fourJets_of_support (K : Set M)
    (hone : ∀ x ∈ K, χ x = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : NegativeSmoothL2 C g) (N : ℝ),
      tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ⊆ K →
      0 ≤ N →
      ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd s‖ ≤ N →
      (∀ i, ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (toSection I _ s)‖ ≤ N) →
      (∀ i j, ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (toSection I _ s)‖ ≤ N) →
      (∀ i j k, ‖thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (toSection I _ s)‖ ≤ N) →
      (∀ i j k l, ‖fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (dirs i) (dirs j) (dirs k) (dirs l) (toSection I _ s)‖ ≤ N) →
      ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ B*N := by
  have cutoff := exists_negative_H4_cutoff_le_fourJets (C := C)
    g q hm hq ρ a b ha hb c d χ hc hd
  obtain ⟨B,hB,hbound⟩ := cutoff
  refine ⟨B,hB,?_⟩
  intro s N hs hN h0 h1 h2 h3 h4
  have he : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s = s := by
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
  have heN := congrArg (fun t : NegativeSmoothL2 C g =>
    ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb t‖) he
  exact heN.symm.trans_le (hbound s N hN h0 h1 h2 h3 h4)


end IndexTheory.Index.Spin4.SupportedH4Reconstruction4
