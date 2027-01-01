import IndexTheory.Index.FirstJetLift
import IndexTheory.Index.HermitianSectionH4
import IndexTheory.Index.SpinorFirstJetH2Image4
import IndexTheory.Index.SpinorSmoothH3Peetre4
import IndexTheory.Index.SpinorH3ChartDerivatives4
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothH4Assembly

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH3 HermitianSectionH4
open HermitianScalarMultiplier ChartTestReconstruction LocalizedReconstruction
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
private theorem le_add_sum_of_sq {κ : Type*} [Fintype κ]
    (x y : ℝ) (z : κ → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : ∀ i, 0 ≤ z i) (hsq : x^2 = y^2 + ∑ i, (z i)^2) :
    x ≤ y + ∑ i, z i := by
  classical
  have hs : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz i
  have hss := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hz i)
  apply (sq_le_sq₀ hx (add_nonneg hy hs)).mp
  nlinarith only [hsq,hss,mul_nonneg hy hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
/-- Exact ordered fourth-jet recovery from the actual first-jet lift. -/
theorem firstJetLift_thirdDerivativeL2 (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v w z t : EuStd) :
    thirdDerivativeL2Linear I a b hη hηa hηb w z t
      (toSection I _ (FirstJetLift.firstJetLift I g a b hχ ha hb s v)) =
        fourthDerivativeL2Linear I a b hχ ha hb v w z t (toSection I _ s) := by
  apply Lp.ext
  filter_upwards [(thirdDerivativeCoordinates_memLp I a b hη hηa hηb
      (toSection I _ (FirstJetLift.firstJetLift I g a b hχ ha hb s v)) w z t).coeFn_toLp,
    (fourthDerivativeCoordinates_memLp I a b hχ ha hb (toSection I _ s) v w z t).coeFn_toLp] with y hy hz
  simp only [thirdDerivativeL2Linear, fourthDerivativeL2Linear,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hy,hz,FirstJetLift.firstJetLift_coordinates I g a b hχ ha hb s v η hηone]
  rfl


variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The genuine minimal H4 graph norm is bounded by its literal OLD H3
component and the unaveraged sum of all ordered fourth coordinate derivatives. -/
theorem smoothEmbeddingH4_norm_le_H3_add_fourthJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ +
        ∑ ji : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))),
          ‖fourthDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
            (ha ji.1) (hb ji.1) (EuclideanSpace.single ji.2.1 1)
            (EuclideanSpace.single ji.2.2.1 1) (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2 1) (toSection I _ s)‖ := by
  classical
  have hsq := HermitianSectionH4.smoothEmbeddingH4_norm_sq (F := F) (V := V) I g ρ a b ha hb s
  exact le_add_sum_of_sq
    ‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖
    (fun ji => ‖(HermitianSectionH4.graphMap (F := F) (V := V) I g ρ a b ha hb s).snd ji‖)
    (norm_nonneg _) (norm_nonneg _) (fun _ => norm_nonneg _) hsq
end IndexTheory.Index.SmoothH4Assembly
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SmoothH4Peetre4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionH3 HermitianSectionH4
open FirstJetLift FirstJetBounds4 FirstJetH2Image4 BundleDiracComposition4 WeakDirac4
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
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) (C.baseSet i))
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)

private theorem lift_sum_bound {a b n d L K T : ℝ}
    (ha : a ≤ L*n) (hb : b ≤ T*(n+d)) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hL : 0 ≤ L) (hK : 0 ≤ K) :
    a+b ≤ (L+K+T)*(n+d) := by
  nlinarith only [ha,hb,mul_nonneg hL hd,mul_nonneg hK hn,mul_nonneg hK hd]

private theorem swap_lift_constant (Lp Ln T N : ℝ) :
    (Ln+Lp+T)*N = (Lp+Ln+T)*N := by ring

set_option backward.isDefEq.respectTransparency false in
/-- Each actual ordered fourth jet is bounded by H3(s)+H3(D₀s).
The proof first estimates the H2 Dirac image of a first-jet lift directly,
then applies the already proved H3 lower estimate to that smooth lift. -/
theorem exists_reference_fourthJet_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w z r : EuStd) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z r (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z r (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pJ : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z r (toSection I _ s)‖
  let nJ : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z r (toSection I _ s)‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pJ s ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nJ s ≤ B*(nN s+pN (negativeTestOperator A g q hm R s)))
  have lower := SmoothH3Peetre4.simultaneous_reference_smooth_H3_Peetre (I := I) (M := M) (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  obtain ⟨η,hη,hηc,hηd,he,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  obtain ⟨K,hK,hkp,hkn⟩ := H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3
    (C := C) g q hm hq ρ a b ha hb c d ηm hηc hηd w z r
  obtain ⟨Lp,hLp,hlp⟩ := exists_positive_firstJetLift_L2_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  obtain ⟨Ln,hLn,hln⟩ := exists_negative_firstJetLift_L2_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  have imageBound := exists_firstJet_Dirac_H2_bound (C := C) A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨T,hT,htp,htn⟩ := imageBound
  have hL : 0 ≤ Lp + Ln + T := by positivity
  refine ⟨K*P*(Lp+Ln+T),mul_nonneg (mul_nonneg hK hP) hL,?_,?_⟩
  · intro s
    let t := firstJetLift I g c d χ.contMDiff hc hd s v
    have hPeetre := hp t
    have htwo := HermitianSectionH3.toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
    have hl := ((positiveSmoothEmbedding C g).norm_map t).trans_le ((hlp s).trans
      (mul_le_mul_of_nonneg_left
        ((H2JetNorm.smooth_oldH1_le_H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s).trans htwo) hLp))
    have ht := htp s
    have hN := norm_nonneg (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
    have hD := norm_nonneg (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s))
    have hsum : ‖positiveSmoothEmbedding C g t‖ + ‖smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R t)‖ ≤
        (Lp+Ln+T)*(‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖) := by
      exact lift_sum_bound hl ht hN hD hLp hLn
    have hx : ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z r (toSection I _ s)‖ ≤
        K * ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖ := by
      have heq := SmoothH4Assembly.firstJetLift_thirdDerivativeL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
        hη hηc hηd he.self_of_nhdsSet s v w z r
      exact (congrArg norm heq).symm.trans_le (hkp t)
    exact hx.trans ((mul_le_mul_of_nonneg_left
      (hPeetre.trans (mul_le_mul_of_nonneg_left hsum hP)) hK).trans_eq (by ring))
  · intro s
    let t := firstJetLift I g c d χ.contMDiff hc hd s v
    have hPeetre := hn t
    have htwo := HermitianSectionH3.toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
    have hl := ((negativeSmoothEmbedding C g).norm_map t).trans_le ((hln s).trans
      (mul_le_mul_of_nonneg_left
        ((H2JetNorm.smooth_oldH1_le_H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s).trans htwo) hLn))
    have ht := htn s
    have hN := norm_nonneg (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
    have hD := norm_nonneg (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s))
    have hsum : ‖negativeSmoothEmbedding C g t‖ + ‖smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R t)‖ ≤
        (Lp+Ln+T)*(‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖) := by
      exact (lift_sum_bound hl ht hN hD hLn hLp).trans_eq (swap_lift_constant Lp Ln T _)
    have hx : ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z r (toSection I _ s)‖ ≤
        K * ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb t‖ := by
      have heq := SmoothH4Assembly.firstJetLift_thirdDerivativeL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
        hη hηc hηd he.self_of_nhdsSet s v w z r
      exact (congrArg norm heq).symm.trans_le (hkn t)
    exact hx.trans ((mul_le_mul_of_nonneg_left
      (hPeetre.trans (mul_le_mul_of_nonneg_left hsum hP)) hK).trans_eq (by ring))

private theorem graph_sum_bound {x h d sum B : ℝ}
    (hs : sum ≤ B*(h+d)) (hg : x ≤ h+sum) (hd : 0 ≤ d) :
    x ≤ (1+B)*(h+d) := by nlinarith only [hs,hg,hd]

set_option backward.isDefEq.respectTransparency false in
theorem simultaneous_reference_smooth_H4_le_H3_graph :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  classical
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ B*(nN s+pN (negativeTestOperator A g q hm R s)))
  have each (ji : J × (Fin (Module.finrank ℝ E4) × (Fin (Module.finrank ℝ E4) × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4))))) :
      ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖fourthDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
          (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2 1) (toSection I _ s)‖ ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖fourthDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
          (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2 1) (toSection I _ s)‖ ≤ B*(nN s+pN (negativeTestOperator A g q hm R s))) :=
    exists_reference_fourthJet_bound (C := C) g q hm hq ρ a b ha hb
      (a ji.1) (b ji.1) ⟨ρ ji.1,(ρ ji.1).contMDiff⟩ (ha ji.1) (hb ji.1)
      (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1) (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2 1)
  choose B hB hp hn using each
  have hsumB : 0 ≤ ∑ ji, B ji := Finset.sum_nonneg fun ji _ => hB ji
  refine ⟨1 + ∑ ji, B ji,add_nonneg zero_le_one hsumB,?_,?_⟩
  · intro s
    have hs := Finset.sum_le_sum (fun ji (_ : ji ∈ Finset.univ) => hp ji s)
    rw [← Finset.sum_mul] at hs
    have hg := SmoothH4Assembly.smoothEmbeddingH4_norm_le_H3_add_fourthJets (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s
    have hD := norm_nonneg (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s))
    exact graph_sum_bound hs hg hD
  · intro s
    have hs := Finset.sum_le_sum (fun ji (_ : ji ∈ Finset.univ) => hn ji s)
    rw [← Finset.sum_mul] at hs
    have hg := SmoothH4Assembly.smoothEmbeddingH4_norm_le_H3_add_fourthJets (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s
    have hD := norm_nonneg (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s))
    exact graph_sum_bound hs hg hD

private theorem improve_peetre_constant {x h n d e B P : ℝ}
    (hx : x ≤ B * (h + d)) (hh : h ≤ P * (n + e)) (he : e ≤ d)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hn : 0 ≤ n) :
    x ≤ (B * (P + 1)) * (n + d) := by
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hP)
  have hs : h + d ≤ (P + 1) * (n + d) := by nlinarith only [hh',hn]
  exact hx.trans ((mul_le_mul_of_nonneg_left hs hB).trans_eq (mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Reference smooth H4 Peetre on the actual minimal H4, original H3 and
original L2 carriers. ONE constant works for both original chiral sections;
no desired higher estimate, H4 upper bound or weak realization is supplied. -/
theorem simultaneous_reference_smooth_H4_Peetre :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖positiveSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖negativeSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ B*(‖positiveSmoothEmbedding C g s‖+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ B*(‖negativeSmoothEmbedding C g s‖+pN (negativeTestOperator A g q hm R s)))
  have lower := SmoothH3Peetre4.simultaneous_reference_smooth_H3_Peetre (I := I) (M := M) (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hpp,hnp⟩ := lower
  have graph := simultaneous_reference_smooth_H4_le_H3_graph (C := C) g q hm hq ρ a b ha hb
  obtain ⟨B,hB,hp,hn⟩ := graph
  refine ⟨B * (P + 1),mul_nonneg hB (add_nonneg hP zero_le_one),?_,?_⟩
  · intro s
    exact improve_peetre_constant (hp s) (hpp s)
      (HermitianSectionH3.toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb _)) hB hP (norm_nonneg _)
  · intro s
    exact improve_peetre_constant (hn s) (hnp s)
      (HermitianSectionH3.toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb _)) hB hP (norm_nonneg _)

end IndexTheory.Index.Spin4.SmoothH4Peetre4
