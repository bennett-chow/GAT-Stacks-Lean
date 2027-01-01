import IndexTheory.Index.FirstJetH1Estimate
import IndexTheory.Index.SpinorH2ChartDerivatives4
import IndexTheory.Index.SpinorSupportedH1Reconstruction4
import IndexTheory.Index.SpinorZeroOrderH2Bound4
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.FirstJetH1Image4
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

open HermitianSectionH2 FirstJetImage4 FirstJetH1Estimate H2ChartDerivatives4
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)
variable (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
  (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) (C.baseSet i))

include hq in
set_option backward.isDefEq.respectTransparency false in
/-- Direct first-order chart reconstruction of the actual lifted Dirac image.
The right side only uses known H2 norms of s and D(χs), never of the lift. -/
theorem exists_positive_firstJet_Dirac_H1_cutoff_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb
        (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
        L * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖) := by
  classical
  let outputNorm : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH1 I g ρ a b ha hb
      (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let sourceNorm : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  let imageNorm : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖
  change ∃ L : ℝ, 0 ≤ L ∧ ∀ s, outputNorm s ≤ L * (sourceNorm s + imageNorm s)
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,_⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hKd := hKΩ.trans hΩd
  let ae := fun j => extendedPositiveCoefficient A g q c d hK hKd (some j)
  let be := extendedPositiveCoefficient A g q c d hK hKd none
  have hae j := (extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)).1
  have haec j := (extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)).2.1
  have hbe := (extendedPositiveCoefficient_properties A g q R c d hK hKd none).1
  have hbec := (extendedPositiveCoefficient_properties A g q R c d hK hKd none).2.1
  obtain ⟨B,hB,hbound⟩ := exists_firstJet_image_bound ae be
    (fun j => EuclideanSpace.single j 1) v hae haec hbe hbec
  choose Bk hBk hboundk using fun k : Fin (Module.finrank ℝ E4) =>
    exists_firstJet_image_derivative_bound ae be (fun j => EuclideanSpace.single j 1)
      v (EuclideanSpace.single k 1) hae haec hbe hbec
  obtain ⟨E,hE,hrec⟩ := SupportedH1Reconstruction4.exists_negative_oldH1_le_chart_of_fixed
    A g q R ρ a b ha hb c d ηm hηc hηd
  obtain ⟨D,hD,hderiv⟩ := H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d ηm hηc hηd v
  choose K hKpos hjets using fun j : Fin (Module.finrank ℝ E4) =>
    H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd (EuclideanSpace.single j 1)
  choose S hS hsecondP hsecondN using fun j : Fin (Module.finrank ℝ E4) =>
    fun k : Fin (Module.finrank ℝ E4) =>
      exists_arbitrary_cutoff_secondDerivative_le_H2 g q hm hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  choose T hT hmainP hmainN using fun k : Fin (Module.finrank ℝ E4) =>
    exists_arbitrary_cutoff_secondDerivative_le_H2 g q hm hq ρ a b ha hb c d ηm hηc hηd
      v (EuclideanSpace.single k 1)
  obtain ⟨V,hVp,hVal⟩ := exists_chartCoordinates_norm_le
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
  have hV : 0 ≤ V := hVp.le
  let C₀ := V + D + ∑ j, K j
  let Ck := fun k => V + K k + T k + ∑ j, (K j + S j k)
  have hC₀ : 0 ≤ C₀ := add_nonneg (add_nonneg hV hD) (Finset.sum_nonneg fun j _ => hKpos j)
  have hCk k : 0 ≤ Ck k := add_nonneg (add_nonneg (add_nonneg hV (hKpos k)) (hT k))
    (Finset.sum_nonneg fun j _ => add_nonneg (hKpos j) (hS j k))
  refine ⟨E * (B*C₀ + ∑ k, Bk k*Ck k), mul_nonneg hE
    (add_nonneg (mul_nonneg hB hC₀) (Finset.sum_nonneg fun k _ => mul_nonneg (hBk k) (hCk k))),?_⟩
  intro s
  let u := chartCoordinatesLinear I c d χ (toSection I _ s)
  let t := positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)
  let dχs := positiveTestOperator A g q hm R
    (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  let N := ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ + ‖smoothEmbeddingH2 I g ρ a b ha hb dχs‖
  have hNs : ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ N :=
    (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hNd : ‖smoothEmbeddingH1 I g ρ a b ha hb dχs‖ ≤ N :=
    (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb dχs).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hNs₂ : ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ N := le_add_of_nonneg_right (norm_nonneg _)
  have hNd₂ : ‖smoothEmbeddingH2 I g ρ a b ha hb dχs‖ ≤ N := le_add_of_nonneg_left (norm_nonneg _)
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
  have hrec' := hrec t htfix
  have hcoord := positive_firstJet_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s v
  have hzero := positive_cutoff_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s)
  have huc := chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)
  have hval := (hVal s).trans (mul_le_mul_of_nonneg_left
    ((ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb s).trans hNs) hV)
  change ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ ≤ V*N at hval
  simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hval
  have hj j := (hjets j s).trans (mul_le_mul_of_nonneg_left hNs (hKpos j))
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hj
  have hsj j k := (hsecondP j k s).trans (mul_le_mul_of_nonneg_left hNs₂ (hS j k))
  simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hsj
  have hder := (hderiv dχs).trans (mul_le_mul_of_nonneg_left hNd hD)
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hder
  change (eLpNorm (fun y => fderiv ℝ (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) 2 volume).toReal ≤ _ at hder
  rw [hzero] at hder
  have hsec k : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder ae be (fun j => EuclideanSpace.single j 1) u) y v) x
      (EuclideanSpace.single k 1)) 2 volume).toReal ≤ T k*N := by
    have hh := (hmainN k dχs).trans (mul_le_mul_of_nonneg_left hNd₂ (hT k))
    simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hh
    change (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
      (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) x
      (EuclideanSpace.single k 1)) 2 volume).toReal ≤ _ at hh
    rw [hzero] at hh
    exact hh
  have hv : ‖smoothChartL2 I g c d hη hηc hηd t‖ ≤ B*C₀*N := by
    simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hbound u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hval hder) hs) hB
    refine hh.trans_eq ?_
    dsimp only [C₀]
    rw [← Finset.sum_mul]
    ring
  have hk k : ‖derivativeL2Linear I c d hη hηc hηd (EuclideanSpace.single k 1)
      (toSection I _ t)‖ ≤ Bk k*Ck k*N := by
    simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hboundk k u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => add_le_add (hj j) (hsj j k)
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hval (hj k)) (hsec k)) hs) (hBk k)
    refine hh.trans_eq ?_
    dsimp only [Ck]
    simp_rw [← add_mul]
    rw [← Finset.sum_mul]
    ring
  refine hrec'.trans ((mul_le_mul_of_nonneg_left
    (add_le_add hv (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k)) hE).trans_eq ?_)
  rw [← Finset.sum_mul]
  ring

include hq in
set_option backward.isDefEq.respectTransparency false in
/-- Direct first-order chart reconstruction of the actual lifted Dirac image.
The right side only uses known H2 norms of s and D(χs), never of the lift. -/
theorem exists_negative_firstJet_Dirac_H1_cutoff_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb
        (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
        L * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖) := by
  classical
  let outputNorm : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH1 I g ρ a b ha hb
      (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let sourceNorm : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  let imageNorm : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖
  change ∃ L : ℝ, 0 ≤ L ∧ ∀ s, outputNorm s ≤ L * (sourceNorm s + imageNorm s)
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,_⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hKd := hKΩ.trans hΩd
  let ae := fun j => extendedNegativeCoefficient A g q c d hK hKd (some j)
  let be := extendedNegativeCoefficient A g q c d hK hKd none
  have hae j := (extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)).1
  have haec j := (extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)).2.1
  have hbe := (extendedNegativeCoefficient_properties A g q R c d hK hKd none).1
  have hbec := (extendedNegativeCoefficient_properties A g q R c d hK hKd none).2.1
  obtain ⟨B,hB,hbound⟩ := exists_firstJet_image_bound ae be
    (fun j => EuclideanSpace.single j 1) v hae haec hbe hbec
  choose Bk hBk hboundk using fun k : Fin (Module.finrank ℝ E4) =>
    exists_firstJet_image_derivative_bound ae be (fun j => EuclideanSpace.single j 1)
      v (EuclideanSpace.single k 1) hae haec hbe hbec
  obtain ⟨E,hE,hrec⟩ := SupportedH1Reconstruction4.exists_positive_oldH1_le_chart_of_fixed
    A g q R ρ a b ha hb c d ηm hηc hηd
  obtain ⟨D,hD,hderiv⟩ := H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d ηm hηc hηd v
  choose K hKpos hjets using fun j : Fin (Module.finrank ℝ E4) =>
    H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd (EuclideanSpace.single j 1)
  choose S hS hsecondP hsecondN using fun j : Fin (Module.finrank ℝ E4) =>
    fun k : Fin (Module.finrank ℝ E4) =>
      exists_arbitrary_cutoff_secondDerivative_le_H2 g q hm hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  choose T hT hmainP hmainN using fun k : Fin (Module.finrank ℝ E4) =>
    exists_arbitrary_cutoff_secondDerivative_le_H2 g q hm hq ρ a b ha hb c d ηm hηc hηd
      v (EuclideanSpace.single k 1)
  obtain ⟨V,hVp,hVal⟩ := exists_chartCoordinates_norm_le
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
  have hV : 0 ≤ V := hVp.le
  let C₀ := V + D + ∑ j, K j
  let Ck := fun k => V + K k + T k + ∑ j, (K j + S j k)
  have hC₀ : 0 ≤ C₀ := add_nonneg (add_nonneg hV hD) (Finset.sum_nonneg fun j _ => hKpos j)
  have hCk k : 0 ≤ Ck k := add_nonneg (add_nonneg (add_nonneg hV (hKpos k)) (hT k))
    (Finset.sum_nonneg fun j _ => add_nonneg (hKpos j) (hS j k))
  refine ⟨E * (B*C₀ + ∑ k, Bk k*Ck k), mul_nonneg hE
    (add_nonneg (mul_nonneg hB hC₀) (Finset.sum_nonneg fun k _ => mul_nonneg (hBk k) (hCk k))),?_⟩
  intro s
  let u := chartCoordinatesLinear I c d χ (toSection I _ s)
  let t := negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)
  let dχs := negativeTestOperator A g q hm R
    (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  let N := ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ + ‖smoothEmbeddingH2 I g ρ a b ha hb dχs‖
  have hNs : ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ N :=
    (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hNd : ‖smoothEmbeddingH1 I g ρ a b ha hb dχs‖ ≤ N :=
    (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb dχs).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hNs₂ : ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ N := le_add_of_nonneg_right (norm_nonneg _)
  have hNd₂ : ‖smoothEmbeddingH2 I g ρ a b ha hb dχs‖ ≤ N := le_add_of_nonneg_left (norm_nonneg _)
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
  have hrec' := hrec t htfix
  have hcoord := negative_firstJet_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s v
  have hzero := negative_cutoff_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s)
  have huc := chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)
  have hval := (hVal s).trans (mul_le_mul_of_nonneg_left
    ((ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb s).trans hNs) hV)
  change ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ ≤ V*N at hval
  simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hval
  have hj j := (hjets j s).trans (mul_le_mul_of_nonneg_left hNs (hKpos j))
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hj
  have hsj j k := (hsecondN j k s).trans (mul_le_mul_of_nonneg_left hNs₂ (hS j k))
  simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hsj
  have hder := (hderiv dχs).trans (mul_le_mul_of_nonneg_left hNd hD)
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hder
  change (eLpNorm (fun y => fderiv ℝ (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) 2 volume).toReal ≤ _ at hder
  rw [hzero] at hder
  have hsec k : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder ae be (fun j => EuclideanSpace.single j 1) u) y v) x
      (EuclideanSpace.single k 1)) 2 volume).toReal ≤ T k*N := by
    have hh := (hmainP k dχs).trans (mul_le_mul_of_nonneg_left hNd₂ (hT k))
    simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hh
    change (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
      (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) x
      (EuclideanSpace.single k 1)) 2 volume).toReal ≤ _ at hh
    rw [hzero] at hh
    exact hh
  have hv : ‖smoothChartL2 I g c d hη hηc hηd t‖ ≤ B*C₀*N := by
    simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hbound u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hval hder) hs) hB
    refine hh.trans_eq ?_
    dsimp only [C₀]
    rw [← Finset.sum_mul]
    ring
  have hk k : ‖derivativeL2Linear I c d hη hηc hηd (EuclideanSpace.single k 1)
      (toSection I _ t)‖ ≤ Bk k*Ck k*N := by
    simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hboundk k u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => add_le_add (hj j) (hsj j k)
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hval (hj k)) (hsec k)) hs) (hBk k)
    refine hh.trans_eq ?_
    dsimp only [Ck]
    simp_rw [← add_mul]
    rw [← Finset.sum_mul]
    ring
  refine hrec'.trans ((mul_le_mul_of_nonneg_left
    (add_le_add hv (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k)) hE).trans_eq ?_)
  rw [← Finset.sum_mul]
  ring


open WeakLocalization4 ZeroOrderH1Four

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 16000000 in
theorem exists_firstJet_Dirac_H1_bound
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
        ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
          L * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
          L * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH1 I g ρ a b ha hb
    (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH1 I g ρ a b ha hb
    (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  change ∃ L : ℝ, 0 ≤ L ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ L*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ L*(nN s+pN (negativeTestOperator A g q hm R s)))
  obtain ⟨Lp,hLp,hp⟩ := exists_positive_firstJet_Dirac_H1_cutoff_bound A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨Ln,hLn,hn⟩ := exists_negative_firstJet_Dirac_H1_cutoff_bound A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨Km,hKm,hmp,hmn⟩ := ZeroOrderH2Four.exists_uniform_smoothMultiplier_H2_bound g q hm hq ρ a b ha hb χ.contMDiff
  obtain ⟨Kc,hKc,hcp,hcn⟩ := ZeroOrderH2Four.exists_uniform_cutoffSymbolSmooth_H2_bound g q hm hq ρ a b ha hb χ.contMDiff
  have hB : 0 ≤ 1 + Km + Kc := by positivity
  refine ⟨(Lp + Ln) * (1 + Km + Kc),mul_nonneg (add_nonneg hLp hLn) hB,?_,?_⟩
  · intro s
    have hcut : ‖smoothEmbeddingH2 I g ρ a b ha hb
        (positiveTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        Km * ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ +
          Kc * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
      let e := smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      have he : e (positiveTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) =
          e (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
            (positiveTestOperator A g q hm R s)) +
          e (positiveCutoffSymbolSmooth g q hm hq χ.contMDiff s) :=
        (congrArg e (positiveTestOperator_cutoff g q hm hq χ.contMDiff A R s)).trans (e.map_add _ _)
      change ‖e (positiveTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤ _
      exact (congrArg norm he).le.trans
        ((norm_add_le _ _).trans (add_le_add (hmn _) (hcp s)))
    have hnum : ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
        ‖smoothEmbeddingH2 I g ρ a b ha hb
          (positiveTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        (1 + Km + Kc) * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖) := by
      nlinarith only [hcut,norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s),
        norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)),
        mul_nonneg hKm (norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s)),
        mul_nonneg hKc (norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)))]
    calc
      _ ≤ Lp * ((1 + Km + Kc) * _) := (hp s).trans (mul_le_mul_of_nonneg_left hnum hLp)
      _ ≤ (Lp + Ln) * ((1 + Km + Kc) * _) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hLn) (mul_nonneg hB (by positivity))
      _ = _ := (mul_assoc _ _ _).symm
  · intro s
    have hcut : ‖smoothEmbeddingH2 I g ρ a b ha hb
        (negativeTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        Km * ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ +
          Kc * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
      let e := smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      have he : e (negativeTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) =
          e (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
            (negativeTestOperator A g q hm R s)) +
          e (negativeCutoffSymbolSmooth g q hm hq χ.contMDiff s) :=
        (congrArg e (negativeTestOperator_cutoff g q hm hq χ.contMDiff A R s)).trans (e.map_add _ _)
      change ‖e (negativeTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤ _
      exact (congrArg norm he).le.trans
        ((norm_add_le _ _).trans (add_le_add (hmp _) (hcn s)))
    have hnum : ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
        ‖smoothEmbeddingH2 I g ρ a b ha hb
          (negativeTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        (1 + Km + Kc) * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖) := by
      nlinarith only [hcut,norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s),
        norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)),
        mul_nonneg hKm (norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s)),
        mul_nonneg hKc (norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)))]
    calc
      _ ≤ Ln * ((1 + Km + Kc) * _) := (hn s).trans (mul_le_mul_of_nonneg_left hnum hLn)
      _ ≤ (Lp + Ln) * ((1 + Km + Kc) * _) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hLp) (mul_nonneg hB (by positivity))
      _ = _ := (mul_assoc _ _ _).symm

end IndexTheory.Index.Spin4.FirstJetH1Image4
