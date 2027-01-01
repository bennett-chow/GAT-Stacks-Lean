import IndexTheory.Index.SpinorOrderedCutoffH4Bounds4
import IndexTheory.Index.FirstJetH3Estimate
import IndexTheory.Index.SpinorSupportedH3Reconstruction4
import IndexTheory.Index.SpinorZeroOrderH4Bound4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.FirstJetH3Image4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open FirstOrderGraphMollification FirstOrderJetEstimate ChartCoefficients4 ChartCoefficientExtension4
open FirstJetLift CutoffChartLift WeakChartTranspose4 ChartGraphReconstruction4
open HermitianScalarMultiplier WeakDirac4 ChartTestReconstruction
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
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open HermitianSectionH2 HermitianSectionH3 FirstJetImage4 FirstJetH1Estimate H2ChartDerivatives4
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)
variable (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
  (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) (C.baseSet i))


open HermitianSectionH4
open ThirdMatrixProduct (directional)

private theorem thirdJets_first_eight {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w z t : E) (u : E → F) (i : Fin 8) :
    ThirdMatrixProduct.orderedJets w z t u i =
      FourthMatrixProduct.orderedJets w z t t u ⟨i.val,by omega⟩ := by
  fin_cases i <;> rfl

private theorem thirdJets_after_first {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v w z t : E) (u : E → F) (i : Fin 8) :
    ThirdMatrixProduct.orderedJets w z t (directional v u) i =
      FourthMatrixProduct.orderedJets v w z t u (![1,4,5,9,7,12,13,15] i) := by
  fin_cases i <;> rfl

private theorem sum_eight_le (f : Fin 8 → ℝ) (C N : ℝ)
    (hf : ∀ i, f i ≤ C*N) : ∑ i, f i ≤ (8*C)*N := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc] using h

private theorem finite_constants_majorize {T : Type*} [Fintype T]
    (V L : ℝ) (K : T → ℝ) (S : T → T → ℝ)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hK : ∀ i, 0 ≤ K i) (hS : ∀ i j, 0 ≤ S i j) :
    let B := (V + ∑ i, K i + ∑ i, ∑ j, S i j)*L
    0 ≤ B ∧ V*L ≤ B ∧ (∀ i, K i*L ≤ B) ∧ (∀ i j, S i j*L ≤ B) := by
  classical
  dsimp only
  have hk := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hK i
  have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hS i j
  refine ⟨mul_nonneg (add_nonneg (add_nonneg hV hk) hs) hL,
    mul_le_mul_of_nonneg_right (by linarith) hL,?_,?_⟩
  · intro i
    have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hK j) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  · intro i j
    have hi := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hS k l) (Finset.mem_univ i)
    have hj := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => hS i l) (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_right (by linarith) hL

private theorem third_constants_assembly {T : Type*} [Fintype T]
    (B M K N : ℝ) (S : T → ℝ) (main val : ℝ) (jet : T → ℝ)
    (hB : 0 ≤ B) (hm : main ≤ M*N) (hv : val ≤ (8*K)*N)
    (hj : ∀ j, jet j ≤ (8*S j)*N) :
    B*(main+val+∑ j, jet j) ≤ (B*(M+8*K+∑ j,8*S j))*N := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm hv) hs) hB
  refine hh.trans_eq ?_
  rw [← Finset.sum_mul]
  ring

include hq in
set_option backward.isDefEq.respectTransparency false in
theorem exists_positive_firstJet_Dirac_H3_cutoff_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
        L * (‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖) := by
  classical
  let outputNorm : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let sourceNorm : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let imageNorm : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖
  change ∃ L : ℝ, 0 ≤ L ∧ ∀ s, outputNorm s ≤ L * (sourceNorm s + imageNorm s)
  have outer := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (I := I) (C := C) c d χ hc hd
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,_⟩ := outer
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hKd := hKΩ.trans hΩd
  let ae := fun j => extendedPositiveCoefficient A g q c d hK hKd (some j)
  let be := extendedPositiveCoefficient A g q c d hK hKd none
  have hae j := (extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)).1
  have haec j := (extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)).2.1
  have hbe := (extendedPositiveCoefficient_properties A g q R c d hK hKd none).1
  have hbec := (extendedPositiveCoefficient_properties A g q R c d hK hKd none).2.1
  have old := FirstJetH2Image4.exists_positive_firstJet_Dirac_H2_cutoff_bound
    A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨L,hL,hlow⟩ := old
  have reconstruction :=
    SupportedH3Reconstruction4.exists_negative_H3_cutoff_le_threeJets
    (C := C) g q hm hq ρ a b ha hb c d ηm hηc hηd
  obtain ⟨E,hE,hrec⟩ := reconstruction
  obtain ⟨V,hVp,hVal⟩ := exists_chartCoordinates_norm_le
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d hη hηc hηd
  have hV := hVp.le
  choose K hKpos hk using fun k : Fin (Module.finrank ℝ E4) =>
    H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d ηm hηc hηd (EuclideanSpace.single k 1)
  choose S hS hsp hsn using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) =>
      H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
        (C := C) g q hm hq ρ a b ha hb c d ηm hηc hηd
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
  choose B hB hbnd using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) => fun m : Fin (Module.finrank ℝ E4) =>
    FirstJetH3Estimate.exists_firstJet_image_thirdDerivative_bound ae be
      (fun j => EuclideanSpace.single j 1) v (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) hae haec hbe hbec
  choose T hT ht using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) => fun m : Fin (Module.finrank ℝ E4) =>
      exists_positive_ordered_cutoff_jets_le_H4 A g q hm R hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
        (EuclideanSpace.single m 1) (EuclideanSpace.single m 1)
  choose U hU hu4 using fun j : Fin (Module.finrank ℝ E4) =>
    fun k : Fin (Module.finrank ℝ E4) => fun l : Fin (Module.finrank ℝ E4) =>
      fun m : Fin (Module.finrank ℝ E4) =>
      exists_positive_ordered_cutoff_jets_le_H4 A g q hm R hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
  choose W hW hw4 using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) => fun m : Fin (Module.finrank ℝ E4) =>
      exists_negative_ordered_cutoff_jets_le_H4 A g q hm R hq ρ a b ha hb c d ηm hηc hηd
        v (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
  let C₀ := (V + ∑ i, K i + ∑ i, ∑ j, S i j)*L
  have hC₀ := finite_constants_majorize V L K S hV hL hKpos hS
  let C₃ := fun k l m => B k l m*(W k l m+8*T k l m+∑ j,8*U j k l m)
  have hC₃ k l m : 0 ≤ C₃ k l m := mul_nonneg (hB k l m)
    (add_nonneg (add_nonneg (hW k l m) (mul_nonneg (by norm_num) (hT k l m)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (hU j k l m)))
  let Ctot := C₀ + ∑ k, ∑ l, ∑ m, C₃ k l m
  have hCtot : 0 ≤ Ctot := add_nonneg hC₀.1
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hC₃ k l m)
  have hCle : C₀ ≤ Ctot := le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hC₃ k l m)
  have hC3le k l m : C₃ k l m ≤ Ctot := by
    have h1 := Finset.single_le_sum (fun m (_ : m ∈ Finset.univ) => hC₃ k l m) (Finset.mem_univ m)
    have h2 := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) =>
      Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hC₃ k l m) (Finset.mem_univ l)
    have h3 := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hC₃ k l m) (Finset.mem_univ k)
    exact (h1.trans (h2.trans h3)).trans (le_add_of_nonneg_left hC₀.1)
  refine ⟨E*Ctot,mul_nonneg hE hCtot,?_⟩
  intro s
  let u := chartCoordinatesLinear I c d χ (toSection I _ s)
  let t := positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)
  let dχs := positiveTestOperator A g q hm R
    (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  let N := ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
    ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hNs : ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hNd : ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs‖ ≤ N :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hs3 : ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
      ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ :=
    HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
  have hd3 : ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs‖ ≤
      ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs‖ :=
    HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs)
  have ht2 : ‖smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb t‖ ≤ L*N :=
    (hlow s).trans (mul_le_mul_of_nonneg_left (add_le_add hs3 hd3) hL)
  have ht1 := (H2JetNorm.smooth_oldH1_le_H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb t).trans ht2
  have htfix : smoothMultiplier I (riemannianVolumeMeasure I M g) hη t = t := by
    apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
    rw [← multiplierL2_smooth]
    exact positiveChartTest_output_fixed A g q hm R c d
      (firstJetModel I c d χ (toSection I _ s) v)
      (firstJetModel_contDiff I c d χ.contMDiff hc hd (toSection I _ s) v)
      (firstJetModel_hasCompactSupport I c d hc (toSection I _ s) v)
      (firstJetModel_target I c d hc (toSection I _ s) v)
      ((firstJetModel_inverse_support I c d hc (toSection I _ s) v).trans hd) hη
      (fun x hx => he x (firstJetModel_inverse_support I c d hc (toSection I _ s) v hx))
  have hcoord := positive_firstJet_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s v
  have hzero := positive_cutoff_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s)
  have huc := chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)
  have hv : ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d hη hηc hηd t‖ ≤ Ctot*N := by
    have hh := (hVal t).trans (mul_le_mul_of_nonneg_left
      ((ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb t).trans ht1) hV)
    exact (hh.trans_eq (mul_assoc V L N).symm).trans
      (mul_le_mul_of_nonneg_right (hC₀.2.1.trans hCle) hN)
  have hj k : ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd
      (EuclideanSpace.single k 1) (toSection I _ t)‖ ≤ Ctot*N := by
    have hh := (hk k t).trans (mul_le_mul_of_nonneg_left ht1 (hKpos k))
    exact (hh.trans_eq (mul_assoc (K k) L N).symm).trans
      (mul_le_mul_of_nonneg_right ((hC₀.2.2.1 k).trans hCle) hN)
  have hjj k l : ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (toSection I _ t)‖ ≤ Ctot*N := by
    have hh := (hsn k l t).trans (mul_le_mul_of_nonneg_left ht2 (hS k l))
    exact (hh.trans_eq (mul_assoc (S k l) L N).symm).trans
      (mul_le_mul_of_nonneg_right ((hC₀.2.2.2 k l).trans hCle) hN)
  have hjjj k l m : ‖thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) (toSection I _ t)‖ ≤ Ctot*N := by
    have hmain : (eLpNorm (directional (EuclideanSpace.single m 1)
        (directional (EuclideanSpace.single l 1) (directional (EuclideanSpace.single k 1)
          (directional v (firstOrder ae be (fun j => EuclideanSpace.single j 1) u))))) 2 volume).toReal ≤ W k l m*N := by
      have hh := (hw4 k l m dχs 15).trans (mul_le_mul_of_nonneg_left hNd (hW k l m))
      change (eLpNorm (directional (EuclideanSpace.single m 1)
        (directional (EuclideanSpace.single l 1) (directional (EuclideanSpace.single k 1)
          (directional v (chartCoordinatesLinear I c d η (toSection I _ dχs)))))) 2 volume).toReal ≤ _ at hh
      rw [hzero] at hh
      exact hh
    have hval8 : ∑ i : Fin 8, (eLpNorm (ThirdMatrixProduct.orderedJets
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) u i) 2 volume).toReal ≤ (8*T k l m)*N := by
      apply sum_eight_le
      intro i
      rw [thirdJets_first_eight]
      exact (ht k l m s ⟨i.val,by omega⟩).trans (mul_le_mul_of_nonneg_left hNs (hT k l m))
    have hjet8 j : ∑ i : Fin 8, (eLpNorm (ThirdMatrixProduct.orderedJets
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
          (directional (EuclideanSpace.single j 1) u) i) 2 volume).toReal ≤ (8*U j k l m)*N := by
      apply sum_eight_le
      intro i
      rw [thirdJets_after_first]
      exact (hu4 j k l m s _).trans (mul_le_mul_of_nonneg_left hNs (hU j k l m))
    have hthird := (hbnd k l m u hu huc).trans
      (third_constants_assembly (B k l m) (W k l m) (T k l m) N (fun j => U j k l m)
        _ _ _ (hB k l m) hmain hval8 hjet8)
    have hthird' := hthird.trans (mul_le_mul_of_nonneg_right (hC3le k l m) hN)
    simp only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    exact hthird'
  have hh := hrec t (Ctot*N) (mul_nonneg hCtot hN) hv hj hjj hjjj
  have heq := congrArg (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) htfix
  exact (congrArg norm heq).symm.trans_le (hh.trans_eq (mul_assoc E Ctot N).symm)

include hq in
set_option backward.isDefEq.respectTransparency false in
theorem exists_negative_firstJet_Dirac_H3_cutoff_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
        L * (‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖) := by
  classical
  let outputNorm : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let sourceNorm : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let imageNorm : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖
  change ∃ L : ℝ, 0 ≤ L ∧ ∀ s, outputNorm s ≤ L * (sourceNorm s + imageNorm s)
  have outer := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (I := I) (C := C) c d χ hc hd
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,_⟩ := outer
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hKd := hKΩ.trans hΩd
  let ae := fun j => extendedNegativeCoefficient A g q c d hK hKd (some j)
  let be := extendedNegativeCoefficient A g q c d hK hKd none
  have hae j := (extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)).1
  have haec j := (extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)).2.1
  have hbe := (extendedNegativeCoefficient_properties A g q R c d hK hKd none).1
  have hbec := (extendedNegativeCoefficient_properties A g q R c d hK hKd none).2.1
  have old := FirstJetH2Image4.exists_negative_firstJet_Dirac_H2_cutoff_bound
    A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨L,hL,hlow⟩ := old
  have reconstruction :=
    SupportedH3Reconstruction4.exists_positive_H3_cutoff_le_threeJets
    (C := C) g q hm hq ρ a b ha hb c d ηm hηc hηd
  obtain ⟨E,hE,hrec⟩ := reconstruction
  obtain ⟨V,hVp,hVal⟩ := exists_chartCoordinates_norm_le
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d hη hηc hηd
  have hV := hVp.le
  choose K hKpos hk using fun k : Fin (Module.finrank ℝ E4) =>
    H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d ηm hηc hηd (EuclideanSpace.single k 1)
  choose S hS hsp hsn using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) =>
      H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
        (C := C) g q hm hq ρ a b ha hb c d ηm hηc hηd
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
  choose B hB hbnd using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) => fun m : Fin (Module.finrank ℝ E4) =>
    FirstJetH3Estimate.exists_firstJet_image_thirdDerivative_bound ae be
      (fun j => EuclideanSpace.single j 1) v (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) hae haec hbe hbec
  choose T hT ht using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) => fun m : Fin (Module.finrank ℝ E4) =>
      exists_negative_ordered_cutoff_jets_le_H4 A g q hm R hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
        (EuclideanSpace.single m 1) (EuclideanSpace.single m 1)
  choose U hU hu4 using fun j : Fin (Module.finrank ℝ E4) =>
    fun k : Fin (Module.finrank ℝ E4) => fun l : Fin (Module.finrank ℝ E4) =>
      fun m : Fin (Module.finrank ℝ E4) =>
      exists_negative_ordered_cutoff_jets_le_H4 A g q hm R hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
  choose W hW hw4 using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) => fun m : Fin (Module.finrank ℝ E4) =>
      exists_positive_ordered_cutoff_jets_le_H4 A g q hm R hq ρ a b ha hb c d ηm hηc hηd
        v (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
  let C₀ := (V + ∑ i, K i + ∑ i, ∑ j, S i j)*L
  have hC₀ := finite_constants_majorize V L K S hV hL hKpos hS
  let C₃ := fun k l m => B k l m*(W k l m+8*T k l m+∑ j,8*U j k l m)
  have hC₃ k l m : 0 ≤ C₃ k l m := mul_nonneg (hB k l m)
    (add_nonneg (add_nonneg (hW k l m) (mul_nonneg (by norm_num) (hT k l m)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (hU j k l m)))
  let Ctot := C₀ + ∑ k, ∑ l, ∑ m, C₃ k l m
  have hCtot : 0 ≤ Ctot := add_nonneg hC₀.1
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hC₃ k l m)
  have hCle : C₀ ≤ Ctot := le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hC₃ k l m)
  have hC3le k l m : C₃ k l m ≤ Ctot := by
    have h1 := Finset.single_le_sum (fun m (_ : m ∈ Finset.univ) => hC₃ k l m) (Finset.mem_univ m)
    have h2 := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) =>
      Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hC₃ k l m) (Finset.mem_univ l)
    have h3 := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hC₃ k l m) (Finset.mem_univ k)
    exact (h1.trans (h2.trans h3)).trans (le_add_of_nonneg_left hC₀.1)
  refine ⟨E*Ctot,mul_nonneg hE hCtot,?_⟩
  intro s
  let u := chartCoordinatesLinear I c d χ (toSection I _ s)
  let t := negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)
  let dχs := negativeTestOperator A g q hm R
    (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  let N := ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
    ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hNs : ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hNd : ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs‖ ≤ N :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hs3 : ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
      ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ :=
    HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
  have hd3 : ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs‖ ≤
      ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs‖ :=
    HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs)
  have ht2 : ‖smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖ ≤ L*N :=
    (hlow s).trans (mul_le_mul_of_nonneg_left (add_le_add hs3 hd3) hL)
  have ht1 := (H2JetNorm.smooth_oldH1_le_H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb t).trans ht2
  have htfix : smoothMultiplier I (riemannianVolumeMeasure I M g) hη t = t := by
    apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
    rw [← multiplierL2_smooth]
    exact negativeChartTest_output_fixed A g q hm R c d
      (firstJetModel I c d χ (toSection I _ s) v)
      (firstJetModel_contDiff I c d χ.contMDiff hc hd (toSection I _ s) v)
      (firstJetModel_hasCompactSupport I c d hc (toSection I _ s) v)
      (firstJetModel_target I c d hc (toSection I _ s) v)
      ((firstJetModel_inverse_support I c d hc (toSection I _ s) v).trans hd) hη
      (fun x hx => he x (firstJetModel_inverse_support I c d hc (toSection I _ s) v hx))
  have hcoord := negative_firstJet_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s v
  have hzero := negative_cutoff_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s)
  have huc := chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)
  have hv : ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d hη hηc hηd t‖ ≤ Ctot*N := by
    have hh := (hVal t).trans (mul_le_mul_of_nonneg_left
      ((ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb t).trans ht1) hV)
    exact (hh.trans_eq (mul_assoc V L N).symm).trans
      (mul_le_mul_of_nonneg_right (hC₀.2.1.trans hCle) hN)
  have hj k : ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd
      (EuclideanSpace.single k 1) (toSection I _ t)‖ ≤ Ctot*N := by
    have hh := (hk k t).trans (mul_le_mul_of_nonneg_left ht1 (hKpos k))
    exact (hh.trans_eq (mul_assoc (K k) L N).symm).trans
      (mul_le_mul_of_nonneg_right ((hC₀.2.2.1 k).trans hCle) hN)
  have hjj k l : ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (toSection I _ t)‖ ≤ Ctot*N := by
    have hh := (hsp k l t).trans (mul_le_mul_of_nonneg_left ht2 (hS k l))
    exact (hh.trans_eq (mul_assoc (S k l) L N).symm).trans
      (mul_le_mul_of_nonneg_right ((hC₀.2.2.2 k l).trans hCle) hN)
  have hjjj k l m : ‖thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) (toSection I _ t)‖ ≤ Ctot*N := by
    have hmain : (eLpNorm (directional (EuclideanSpace.single m 1)
        (directional (EuclideanSpace.single l 1) (directional (EuclideanSpace.single k 1)
          (directional v (firstOrder ae be (fun j => EuclideanSpace.single j 1) u))))) 2 volume).toReal ≤ W k l m*N := by
      have hh := (hw4 k l m dχs 15).trans (mul_le_mul_of_nonneg_left hNd (hW k l m))
      change (eLpNorm (directional (EuclideanSpace.single m 1)
        (directional (EuclideanSpace.single l 1) (directional (EuclideanSpace.single k 1)
          (directional v (chartCoordinatesLinear I c d η (toSection I _ dχs)))))) 2 volume).toReal ≤ _ at hh
      rw [hzero] at hh
      exact hh
    have hval8 : ∑ i : Fin 8, (eLpNorm (ThirdMatrixProduct.orderedJets
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) u i) 2 volume).toReal ≤ (8*T k l m)*N := by
      apply sum_eight_le
      intro i
      rw [thirdJets_first_eight]
      exact (ht k l m s ⟨i.val,by omega⟩).trans (mul_le_mul_of_nonneg_left hNs (hT k l m))
    have hjet8 j : ∑ i : Fin 8, (eLpNorm (ThirdMatrixProduct.orderedJets
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
          (directional (EuclideanSpace.single j 1) u) i) 2 volume).toReal ≤ (8*U j k l m)*N := by
      apply sum_eight_le
      intro i
      rw [thirdJets_after_first]
      exact (hu4 j k l m s _).trans (mul_le_mul_of_nonneg_left hNs (hU j k l m))
    have hthird := (hbnd k l m u hu huc).trans
      (third_constants_assembly (B k l m) (W k l m) (T k l m) N (fun j => U j k l m)
        _ _ _ (hB k l m) hmain hval8 hjet8)
    have hthird' := hthird.trans (mul_le_mul_of_nonneg_right (hC3le k l m) hN)
    simp only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    exact hthird'
  have hh := hrec t (Ctot*N) (mul_nonneg hCtot hN) hv hj hjj hjjj
  have heq := congrArg (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) htfix
  exact (congrArg norm heq).symm.trans_le (hh.trans_eq (mul_assoc E Ctot N).symm)

private theorem norm_eq_add_bound {E : Type*} [NormedAddCommGroup E]
    {x y z : E} {a b : ℝ} (he : x = y+z) (hy : ‖y‖ ≤ a) (hz : ‖z‖ ≤ b) :
    ‖x‖ ≤ a+b :=
  (congrArg norm he).le.trans ((norm_add_le y z).trans (add_le_add hy hz))

private theorem cutoff_norm_bound (x y z Km Kc : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ Km) (hc : 0 ≤ Kc)
    (hz : z ≤ Km*y+Kc*x) : x+z ≤ (1+Km+Kc)*(x+y) := by
  nlinarith only [hz,hx,hy,mul_nonneg hm hx,mul_nonneg hc hy]

open WeakLocalization4 ZeroOrderH1Four

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
theorem exists_uniform_firstJet_Dirac_H3_bound
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
          L * (‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
          L * (‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
    (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
    (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  change ∃ L : ℝ, 0 ≤ L ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ L*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ L*(nN s+pN (negativeTestOperator A g q hm R s)))
  have hpN (s : PositiveSmoothL2 C g) : 0 ≤ pN s :=
    norm_nonneg (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
  have hnN (s : NegativeSmoothL2 C g) : 0 ≤ nN s :=
    norm_nonneg (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
  have LpExists := exists_positive_firstJet_Dirac_H3_cutoff_bound A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨Lp,hLp,hp⟩ := LpExists
  have LnExists := exists_negative_firstJet_Dirac_H3_cutoff_bound A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨Ln,hLn,hn⟩ := LnExists
  have KmExists := ZeroOrderH4Four.exists_uniform_smoothMultiplier_H4_bound g q hm hq ρ a b ha hb χ.contMDiff
  obtain ⟨Km,hKm,hmp,hmn⟩ := KmExists
  have KcExists := ZeroOrderH4Four.exists_uniform_cutoffSymbolSmooth_H4_bound g q hm hq ρ a b ha hb χ.contMDiff
  obtain ⟨Kc,hKc,hcp,hcn⟩ := KcExists
  have hB : 0 ≤ 1 + Km + Kc := by positivity
  refine ⟨(Lp + Ln) * (1 + Km + Kc),mul_nonneg (add_nonneg hLp hLn) hB,?_,?_⟩
  · intro s
    have hcut : nN (positiveTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) ≤
        Km*nN (positiveTestOperator A g q hm R s)+Kc*pN s := by
      let e := smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      have he : e (positiveTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) =
          e (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
            (positiveTestOperator A g q hm R s)) +
          e (positiveCutoffSymbolSmooth g q hm hq χ.contMDiff s) :=
        (congrArg e (positiveTestOperator_cutoff g q hm hq χ.contMDiff A R s)).trans (e.map_add _ _)
      change ‖e (positiveTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤ _
      exact norm_eq_add_bound he (hmn _) (hcp s)
    have hnum : pN s+nN (positiveTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) ≤
        (1+Km+Kc)*(pN s+nN (positiveTestOperator A g q hm R s)) := by
      exact cutoff_norm_bound (pN s) (nN (positiveTestOperator A g q hm R s)) _ Km Kc
        (hpN s) (hnN (positiveTestOperator A g q hm R s)) hKm hKc hcut
    calc
      _ ≤ Lp * ((1 + Km + Kc) * _) := (hp s).trans (mul_le_mul_of_nonneg_left hnum hLp)
      _ ≤ (Lp + Ln) * ((1 + Km + Kc) * _) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hLn) (mul_nonneg hB (add_nonneg (hpN s) (hnN (positiveTestOperator A g q hm R s))))
      _ = _ := (mul_assoc _ _ _).symm
  · intro s
    have hcut : pN (negativeTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) ≤
        Km*pN (negativeTestOperator A g q hm R s)+Kc*nN s := by
      let e := smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      have he : e (negativeTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) =
          e (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
            (negativeTestOperator A g q hm R s)) +
          e (negativeCutoffSymbolSmooth g q hm hq χ.contMDiff s) :=
        (congrArg e (negativeTestOperator_cutoff g q hm hq χ.contMDiff A R s)).trans (e.map_add _ _)
      change ‖e (negativeTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤ _
      exact norm_eq_add_bound he (hmp _) (hcn s)
    have hnum : nN s+pN (negativeTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) ≤
        (1+Km+Kc)*(nN s+pN (negativeTestOperator A g q hm R s)) := by
      exact cutoff_norm_bound (nN s) (pN (negativeTestOperator A g q hm R s)) _ Km Kc
        (hnN s) (hpN (negativeTestOperator A g q hm R s)) hKm hKc hcut
    calc
      _ ≤ Ln * ((1 + Km + Kc) * _) := (hn s).trans (mul_le_mul_of_nonneg_left hnum hLn)
      _ ≤ (Lp + Ln) * ((1 + Km + Kc) * _) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hLp) (mul_nonneg hB (add_nonneg (hnN s) (hpN (negativeTestOperator A g q hm R s))))
      _ = _ := (mul_assoc _ _ _).symm

end IndexTheory.Index.Spin4.FirstJetH3Image4
