import IndexTheory.Index.EuclideanH4Upper
import IndexTheory.Index.SpinorH3UpperRealization4
import IndexTheory.Index.HermitianSectionH4
import IndexTheory.Index.SpinorZeroOrderH3Bound4
import IndexTheory.Index.SmoothH3Assembly
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.H4JetNorm
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E) => EuclideanSpace.single j (1 : ℝ))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private theorem thirdJet_coordinate_norm_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH3.thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (toSection I _ s)‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  change ‖(HermitianSectionH3.graphMap I g ρ a b ha hb s).snd (j,i,k,l)‖ ≤
    ‖HermitianSectionH3.graphMap I g ρ a b ha hb s‖
  exact (PiLp.norm_apply_le _ (j,i,k,l)).trans (WithLp.norm_snd_le _ _)

private theorem fourthJet_coordinate_norm_le_H4
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l m : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH4.fourthDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) (toSection I _ s)‖ ≤
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  change ‖(HermitianSectionH4.graphMap I g ρ a b ha hb s).snd (j,i,k,l,m)‖ ≤
    ‖HermitianSectionH4.graphMap I g ρ a b ha hb s‖
  exact (PiLp.norm_apply_le _ (j,i,k,l,m)).trans (WithLp.norm_snd_le _ _)

end IndexTheory.Index.H4JetNorm
namespace IndexTheory.Index.Spin4.H4Dirac4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 WeakDirac4
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open WeakLocalization4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


include hq in
/-- Every defining ordered third output jet is bounded by the literal H4 norm. -/
theorem exists_positive_output_thirdJet_H4_bound (j : J)
    (i k t : Fin (Module.finrank ℝ E4)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖HermitianSectionH3.thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (dirs i) (dirs k) (dirs t)
        (toSection I (riemannianVolumeMeasure I M g) (positiveTestOperator A g q hm R s))‖ ≤
          B * ‖HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  classical
  have houter := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region
    (I := I) (C := C) (a j) (b j) (fun x => ρ j x) (ha j) (hb j)
  rcases houter with ⟨η,hη,hηa,hηb,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors := fun l =>
    extendedPositiveCoefficient A g q (a j) (b j) hK hKd (some l)
  let bc : EuStd → positiveSpinors →L[ℝ] negativeSpinors :=
    extendedPositiveCoefficient A g q (a j) (b j) hK hKd none
  have hac (l : Fin (Module.finrank ℝ E4)) :=
    extendedPositiveCoefficient_properties A g q R (a j) (b j) hK hKd (some l)
  have hbc := extendedPositiveCoefficient_properties A g q R (a j) (b j) hK hKd none
  have hEuclidean := EuclideanH4Upper.exists_firstOrder_third_output_bound ac bc
    (fun l => (hac l).1) (fun l => (hac l).2.1) hbc.1 hbc.2.1
  obtain ⟨B,hB,hbound⟩ := hEuclidean
  have hSymbol := ZeroOrderH3Four.exists_uniform_cutoffSymbolSmooth_H3_bound
    g q hm hq ρ a b ha hb (ρ j).contMDiff
  obtain ⟨S,hS,hSp,hSn⟩ := hSymbol
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hCorrection := H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3
    (C := C) g q hm hq ρ a b ha hb (a j) (b j) ηm hηa hηb (dirs i) (dirs k) (dirs t)
  obtain ⟨D,hD,hDp,hDn⟩ := hCorrection
  refine ⟨B+D*S,add_nonneg hB (mul_nonneg hD hS),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let ψ : EuStd → positiveSpinors := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I μ s)
  let e : NegativeSmoothL2 C g := positiveCutoffSymbolSmooth g q hm hq (ρ j).contMDiff s
  let eψ : EuStd → negativeSpinors := chartCoordinatesLinear I (a j) (b j) η (toSection I μ e)
  let Pψ : EuStd → negativeSpinors := firstOrder ac bc dirs ψ
  let N := ‖HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  have hN3 : ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
  have hN : ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    (HermitianSectionH3.toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)).trans hN3
  have hN1 := (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s).trans hN
  have hψ := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h0 := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h1 (l : Fin (Module.finrank ℝ E4)) := chartCoordinates_fderiv_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l)
  have h2 (l m : Fin (Module.finrank ℝ E4)) := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m)
  have h3 (l m n : Fin (Module.finrank ℝ E4)) := HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m) (dirs n)
  have h4 (l m n r : Fin (Module.finrank ℝ E4)) := HermitianSectionH4.fourthDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m) (dirs n) (dirs r)
  have h0N : ‖h0.toLp ψ‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,none)).trans hN1
  have h1N l : ‖(h1 l).toLp _‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,some l)).trans hN1
  have h2N l m : ‖(h2 l m).toLp _‖ ≤ N :=
    (H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hb s j l m).trans hN
  have h3N l m n : ‖(h3 l m n).toLp _‖ ≤ N :=
    (H4JetNorm.thirdJet_coordinate_norm_le_H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s j l m n).trans hN3
  have h4N l m n r : ‖(h4 l m n r).toLp _‖ ≤ N :=
    H4JetNorm.fourthJet_coordinate_norm_le_H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s j l m n r
  have hPEval := hbound ψ hψ h0 h1 h2 h3 h4 N (norm_nonneg _) h0N h1N h2N h3N h4N
  obtain ⟨hp3,hp3bound⟩ := hPEval
  have he3 := HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j)
    hη hηa hηb (toSection I μ e) (dirs i) (dirs k) (dirs t)
  have heN : ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb e‖ ≤ S*N :=
    (hSp s).trans (mul_le_mul_of_nonneg_left hN3 hS)
  have he3N : ‖he3.toLp _‖ ≤ (D*S)*N :=
    (hDn e).trans ((mul_le_mul_of_nonneg_left heN hD).trans_eq (mul_assoc D S N).symm)
  have hraw := DiracCoordinateDifference4.positive_cutoff_output_coordinates g q hm hq A R
    (a j) (b j) (ρ j) (ha j) (hb j) hK hKd (Subset.refl _) η he s
  have hPsm := FirstOrderJetEstimate.contDiff_firstOrder ac bc dirs (fun l => (hac l).1) hbc.1 hψ
  have hesm := chartCoordinates_contDiff I (a j) (b j) hη hηa hηb (toSection I μ e)
  have hraw1 : (fun y => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (positiveTestOperator A g q hm R s))) y (dirs i)) =
      (fun y => fderiv ℝ Pψ y (dirs i)) - (fun y => fderiv ℝ eψ y (dirs i)) := by
    funext y
    rw [hraw, fderiv_sub (hPsm.differentiable (by simp) y) (hesm.differentiable (by simp) y)]
    rfl
  have hP1 : ContDiff ℝ ∞ (fun y => fderiv ℝ Pψ y (dirs i)) :=
    (hPsm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have he1 : ContDiff ℝ ∞ (fun y => fderiv ℝ eψ y (dirs i)) :=
    (hesm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hraw2 : (fun y => fderiv ℝ (fun z => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (positiveTestOperator A g q hm R s))) z (dirs i)) y (dirs k)) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ Pψ z (dirs i)) y (dirs k)) -
      (fun y => fderiv ℝ (fun z => fderiv ℝ eψ z (dirs i)) y (dirs k)) := by
    funext y
    rw [hraw1, fderiv_sub (hP1.differentiable (by simp) y) (he1.differentiable (by simp) y)]
    rfl
  have hP2 : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => fderiv ℝ Pψ z (dirs i)) y (dirs k)) :=
    (hP1.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have he2sm : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => fderiv ℝ eψ z (dirs i)) y (dirs k)) :=
    (he1.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hraw3 : (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (positiveTestOperator A g q hm R s))) w (dirs i)) z (dirs k)) y (dirs t)) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ Pψ w (dirs i)) z (dirs k)) y (dirs t)) -
      (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ eψ w (dirs i)) z (dirs k)) y (dirs t)) := by
    funext y
    rw [hraw2, fderiv_sub (hP2.differentiable (by simp) y) (he2sm.differentiable (by simp) y)]
    rfl
  have hy3 := HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ (positiveTestOperator A g q hm R s)) (dirs i) (dirs k) (dirs t)
  have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy3 (hp3 i k t) he3 hraw3
  exact hh.trans ((add_le_add (hp3bound i k t) he3N).trans_eq (add_mul B (D*S) N).symm)


include hq in
/-- Every defining ordered third output jet is bounded by the literal H4 norm. -/
theorem exists_negative_output_thirdJet_H4_bound (j : J)
    (i k t : Fin (Module.finrank ℝ E4)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH3.thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (dirs i) (dirs k) (dirs t)
        (toSection I (riemannianVolumeMeasure I M g) (negativeTestOperator A g q hm R s))‖ ≤
          B * ‖HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  classical
  have houter := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region
    (I := I) (C := C) (a j) (b j) (fun x => ρ j x) (ha j) (hb j)
  rcases houter with ⟨η,hη,hηa,hηb,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors := fun l =>
    extendedNegativeCoefficient A g q (a j) (b j) hK hKd (some l)
  let bc : EuStd → negativeSpinors →L[ℝ] positiveSpinors :=
    extendedNegativeCoefficient A g q (a j) (b j) hK hKd none
  have hac (l : Fin (Module.finrank ℝ E4)) :=
    extendedNegativeCoefficient_properties A g q R (a j) (b j) hK hKd (some l)
  have hbc := extendedNegativeCoefficient_properties A g q R (a j) (b j) hK hKd none
  have hEuclidean := EuclideanH4Upper.exists_firstOrder_third_output_bound ac bc
    (fun l => (hac l).1) (fun l => (hac l).2.1) hbc.1 hbc.2.1
  obtain ⟨B,hB,hbound⟩ := hEuclidean
  have hSymbol := ZeroOrderH3Four.exists_uniform_cutoffSymbolSmooth_H3_bound
    g q hm hq ρ a b ha hb (ρ j).contMDiff
  obtain ⟨S,hS,hSp,hSn⟩ := hSymbol
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hCorrection := H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3
    (C := C) g q hm hq ρ a b ha hb (a j) (b j) ηm hηa hηb (dirs i) (dirs k) (dirs t)
  obtain ⟨D,hD,hDp,hDn⟩ := hCorrection
  refine ⟨B+D*S,add_nonneg hB (mul_nonneg hD hS),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let ψ : EuStd → negativeSpinors := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I μ s)
  let e : PositiveSmoothL2 C g := negativeCutoffSymbolSmooth g q hm hq (ρ j).contMDiff s
  let eψ : EuStd → positiveSpinors := chartCoordinatesLinear I (a j) (b j) η (toSection I μ e)
  let Pψ : EuStd → positiveSpinors := firstOrder ac bc dirs ψ
  let N := ‖HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  have hN3 : ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
  have hN : ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    (HermitianSectionH3.toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)).trans hN3
  have hN1 := (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s).trans hN
  have hψ := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h0 := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h1 (l : Fin (Module.finrank ℝ E4)) := chartCoordinates_fderiv_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l)
  have h2 (l m : Fin (Module.finrank ℝ E4)) := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m)
  have h3 (l m n : Fin (Module.finrank ℝ E4)) := HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m) (dirs n)
  have h4 (l m n r : Fin (Module.finrank ℝ E4)) := HermitianSectionH4.fourthDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m) (dirs n) (dirs r)
  have h0N : ‖h0.toLp ψ‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,none)).trans hN1
  have h1N l : ‖(h1 l).toLp _‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,some l)).trans hN1
  have h2N l m : ‖(h2 l m).toLp _‖ ≤ N :=
    (H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hb s j l m).trans hN
  have h3N l m n : ‖(h3 l m n).toLp _‖ ≤ N :=
    (H4JetNorm.thirdJet_coordinate_norm_le_H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s j l m n).trans hN3
  have h4N l m n r : ‖(h4 l m n r).toLp _‖ ≤ N :=
    H4JetNorm.fourthJet_coordinate_norm_le_H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s j l m n r
  have hPEval := hbound ψ hψ h0 h1 h2 h3 h4 N (norm_nonneg _) h0N h1N h2N h3N h4N
  obtain ⟨hp3,hp3bound⟩ := hPEval
  have he3 := HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j)
    hη hηa hηb (toSection I μ e) (dirs i) (dirs k) (dirs t)
  have heN : ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb e‖ ≤ S*N :=
    (hSn s).trans (mul_le_mul_of_nonneg_left hN3 hS)
  have he3N : ‖he3.toLp _‖ ≤ (D*S)*N :=
    (hDp e).trans ((mul_le_mul_of_nonneg_left heN hD).trans_eq (mul_assoc D S N).symm)
  have hraw := DiracCoordinateDifference4.negative_cutoff_output_coordinates g q hm hq A R
    (a j) (b j) (ρ j) (ha j) (hb j) hK hKd (Subset.refl _) η he s
  have hPsm := FirstOrderJetEstimate.contDiff_firstOrder ac bc dirs (fun l => (hac l).1) hbc.1 hψ
  have hesm := chartCoordinates_contDiff I (a j) (b j) hη hηa hηb (toSection I μ e)
  have hraw1 : (fun y => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (negativeTestOperator A g q hm R s))) y (dirs i)) =
      (fun y => fderiv ℝ Pψ y (dirs i)) - (fun y => fderiv ℝ eψ y (dirs i)) := by
    funext y
    rw [hraw, fderiv_sub (hPsm.differentiable (by simp) y) (hesm.differentiable (by simp) y)]
    rfl
  have hP1 : ContDiff ℝ ∞ (fun y => fderiv ℝ Pψ y (dirs i)) :=
    (hPsm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have he1 : ContDiff ℝ ∞ (fun y => fderiv ℝ eψ y (dirs i)) :=
    (hesm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hraw2 : (fun y => fderiv ℝ (fun z => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (negativeTestOperator A g q hm R s))) z (dirs i)) y (dirs k)) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ Pψ z (dirs i)) y (dirs k)) -
      (fun y => fderiv ℝ (fun z => fderiv ℝ eψ z (dirs i)) y (dirs k)) := by
    funext y
    rw [hraw1, fderiv_sub (hP1.differentiable (by simp) y) (he1.differentiable (by simp) y)]
    rfl
  have hP2 : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => fderiv ℝ Pψ z (dirs i)) y (dirs k)) :=
    (hP1.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have he2sm : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => fderiv ℝ eψ z (dirs i)) y (dirs k)) :=
    (he1.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hraw3 : (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (negativeTestOperator A g q hm R s))) w (dirs i)) z (dirs k)) y (dirs t)) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ Pψ w (dirs i)) z (dirs k)) y (dirs t)) -
      (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ eψ w (dirs i)) z (dirs k)) y (dirs t)) := by
    funext y
    rw [hraw2, fderiv_sub (hP2.differentiable (by simp) y) (he2sm.differentiable (by simp) y)]
    rfl
  have hy3 := HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ (negativeTestOperator A g q hm R s)) (dirs i) (dirs k) (dirs t)
  have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy3 (hp3 i k t) he3 hraw3
  exact hh.trans ((add_le_add (hp3bound i k t) he3N).trans_eq (add_mul B (D*S) N).symm)

end IndexTheory.Index.Spin4.H4Dirac4
