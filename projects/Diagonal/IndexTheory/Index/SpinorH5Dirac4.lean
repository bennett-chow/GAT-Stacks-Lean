import IndexTheory.Index.SpinorH5PositiveOutput4
import IndexTheory.Index.EuclideanH5Upper
import IndexTheory.Index.HermitianSectionH5Rellich
import IndexTheory.Index.SpinorH4UpperRealization4
import IndexTheory.Index.SpinorH4ChartDerivatives4
import IndexTheory.Index.SpinorZeroOrderH4Bound4
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H5Dirac4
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
/-- Every defining ordered fourth output jet is bounded by the literal H5 norm. -/
theorem exists_negative_output_fourthJet_H5_bound (j : J)
    (i k t o : Fin (Module.finrank ℝ E4)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH4.fourthDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (dirs i) (dirs k) (dirs t) (dirs o)
        (toSection I (riemannianVolumeMeasure I M g) (negativeTestOperator A g q hm R s))‖ ≤
          B * ‖HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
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
  have hEuclidean := EuclideanH5Upper.exists_firstOrder_fourth_output_bound ac bc
    (fun l => (hac l).1) (fun l => (hac l).2.1) hbc.1 hbc.2.1
    dirs (dirs i) (dirs k) (dirs t) (dirs o)
  obtain ⟨B,hB,hbound⟩ := hEuclidean
  have hSymbol := ZeroOrderH4Four.exists_uniform_cutoffSymbolSmooth_H4_bound
    g q hm hq ρ a b ha hb (ρ j).contMDiff
  obtain ⟨S,hS,hSp,hSn⟩ := hSymbol
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hCorrection := H4ChartDerivatives4.exists_arbitrary_cutoff_fourthDerivative_le_H4
    (C := C) g q hm hq ρ a b ha hb (a j) (b j) ηm hηa hηb (dirs i) (dirs k) (dirs t) (dirs o)
  obtain ⟨D,hD,hDp,hDn⟩ := hCorrection
  refine ⟨B+D*S,add_nonneg hB (mul_nonneg hD hS),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let ψ : EuStd → negativeSpinors := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I μ s)
  let e : PositiveSmoothL2 C g := negativeCutoffSymbolSmooth g q hm hq (ρ j).contMDiff s
  let eψ : EuStd → positiveSpinors := chartCoordinatesLinear I (a j) (b j) η (toSection I μ e)
  let Pψ : EuStd → positiveSpinors := firstOrder ac bc dirs ψ
  let N := ‖HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  have hN4 : ‖HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    HermitianSectionH5.toH4_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
  have hN3 : ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    (HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)).trans hN4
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
  have h5 (l m n r z : Fin (Module.finrank ℝ E4)) := HermitianSectionH5.fifthDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m) (dirs n) (dirs r) (dirs z)
  have h0N : ‖h0.toLp ψ‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,none)).trans hN1
  have h1N l : ‖(h1 l).toLp _‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,some l)).trans hN1
  have h2N l m : ‖(h2 l m).toLp _‖ ≤ N :=
    (H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hb s j l m).trans hN
  have h3N l m n : ‖(h3 l m n).toLp _‖ ≤ N :=
    (HermitianSectionH3Rellich.thirdJet_coordinate_norm_le_H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s j l m n).trans hN3
  have h4N l m n r : ‖(h4 l m n r).toLp _‖ ≤ N :=
    (HermitianSectionH4Rellich.fourthJet_coordinate_norm_le_H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s j l m n r).trans hN4
  have h5N l m n r z : ‖(h5 l m n r z).toLp _‖ ≤ N :=
    HermitianSectionH5Rellich.fifthJet_coordinate_norm_le_H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s j l m n r z
  have hψc : HasCompactSupport ψ := chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I μ s)
  have hUi κ : ContDiff ℝ ∞ (EuclideanH5Upper.inputFamily dirs ψ κ) := by
    cases κ with
    | none => exact hψ
    | some l => exact (hψ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hUci κ : HasCompactSupport (EuclideanH5Upper.inputFamily dirs ψ κ) := by
    cases κ with
    | none => exact hψc
    | some l => exact hψc.fderiv_apply ℝ (dirs l)
  have hinputs κ n : ‖(FourthMatrixProduct.orderedJets_memLp (μ := volume) (hUi κ) (hUci κ)
      (dirs i) (dirs k) (dirs t) (dirs o) n).toLp _‖ ≤ N := by
    cases κ with
    | none =>
      fin_cases n
      · exact h0N
      · exact h1N i
      · exact h1N k
      · exact h1N t
      · exact h2N i k
      · exact h2N i t
      · exact h2N k t
      · exact h3N i k t
      · exact h1N o
      · exact h2N i o
      · exact h2N k o
      · exact h2N t o
      · exact h3N i k o
      · exact h3N i t o
      · exact h3N k t o
      · exact h4N i k t o
    | some l =>
      fin_cases n
      · exact h1N l
      · exact h2N l i
      · exact h2N l k
      · exact h2N l t
      · exact h3N l i k
      · exact h3N l i t
      · exact h3N l k t
      · exact h4N l i k t
      · exact h2N l o
      · exact h3N l i o
      · exact h3N l k o
      · exact h3N l t o
      · exact h4N l i k o
      · exact h4N l i t o
      · exact h4N l k t o
      · exact h5N l i k t o
  have hPEval := hbound ψ hψ hψc N hinputs
  obtain ⟨hp4,hp4bound⟩ := hPEval
  have he4 := HermitianSectionH4.fourthDerivativeCoordinates_memLp I (a j) (b j)
    hη hηa hηb (toSection I μ e) (dirs i) (dirs k) (dirs t) (dirs o)
  have heN0 := hSn s
  have hMul := mul_le_mul_of_nonneg_left hN4 hS
  have heN := heN0.trans hMul
  have he4N : ‖he4.toLp _‖ ≤ (D*S)*N :=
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
  have hP3 : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ Pψ w (dirs i)) z (dirs k)) y (dirs t)) :=
    (hP2.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have he3sm : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ eψ w (dirs i)) z (dirs k)) y (dirs t)) :=
    (he2sm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hraw4 : (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ (fun v => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (negativeTestOperator A g q hm R s))) v (dirs i)) w (dirs k)) z (dirs t)) y (dirs o)) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ (fun v => fderiv ℝ Pψ v (dirs i)) w (dirs k)) z (dirs t)) y (dirs o)) -
      (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ (fun v => fderiv ℝ eψ v (dirs i)) w (dirs k)) z (dirs t)) y (dirs o)) := by
    funext y
    rw [hraw3, fderiv_sub (hP3.differentiable (by simp) y) (he3sm.differentiable (by simp) y)]
    rfl
  have hy4 := HermitianSectionH4.fourthDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ (negativeTestOperator A g q hm R s)) (dirs i) (dirs k) (dirs t) (dirs o)
  have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy4 hp4 he4 hraw4
  exact hh.trans ((add_le_add hp4bound he4N).trans_eq (add_mul B (D*S) N).symm)

end IndexTheory.Index.Spin4.H5Dirac4
