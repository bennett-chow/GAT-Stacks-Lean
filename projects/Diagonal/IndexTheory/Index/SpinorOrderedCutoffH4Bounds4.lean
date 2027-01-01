import IndexTheory.Index.SpinorH4ChartDerivatives4
import IndexTheory.Index.SpinorFirstJetH2Image4
import IndexTheory.Index.FourthMatrixProduct

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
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

private theorem finite_uniform_bound {S T : Type*} [Fintype T]
    (f : T → S → ℝ) (N : S → ℝ) (hN : ∀ s, 0 ≤ N s)
    (hf : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ s, f i s ≤ K*N s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s i, f i s ≤ K*N s := by
  classical
  choose K hK hk using hf
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), ?_⟩
  intro s i
  exact (hk i s).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) (hN s))

include A q hm R hq

/-- Every ordered subset jet through four of the actual arbitrary-cutoff
coordinates is uniformly controlled by the SAME literal H4 norm. -/
theorem exists_positive_ordered_cutoff_jets_le_H4
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w z t : EuStd) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : PositiveSmoothL2 C g) (i : Fin 16),
      (eLpNorm (FourthMatrixProduct.orderedJets v w z t
        (chartCoordinatesLinear I c d χ (toSection I _ s)) i) 2 volume).toReal ≤
      K * ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  let N : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  have h3 (s : PositiveSmoothL2 C g) :
      ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ N s :=
    HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
  have h2 (s : PositiveSmoothL2 C g) :
      ‖smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ N s :=
    (HermitianSectionH3.toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)).trans (h3 s)
  have h1 (s : PositiveSmoothL2 C g) :
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ N s :=
    (H2JetNorm.smooth_oldH1_le_H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb s).trans (h2 s)
  have hz : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      (eLpNorm (chartCoordinatesLinear I c d χ (toSection I _ s)) 2 volume).toReal ≤ K*N s := by
    obtain ⟨K,hK,hbnd⟩ := exists_chartCoordinates_norm_le
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
    refine ⟨K,hK.le,?_⟩
    intro s
    have hh := (hbnd s).trans (mul_le_mul_of_nonneg_left
      ((ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb s).trans (h1 s)) hK.le)
    simpa only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] using hh
  have hf (r : EuStd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      (eLpNorm (fun x => fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ s)) x r) 2 volume).toReal ≤ K*N s := by
    obtain ⟨K,hK,hbnd⟩ := H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd r
    refine ⟨K,hK,?_⟩
    intro s
    have hh := (hbnd s).trans (mul_le_mul_of_nonneg_left (h1 s) hK)
    simpa only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] using hh
  have hs (r r' : EuStd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
        (chartCoordinatesLinear I c d χ (toSection I _ s)) y r) x r') 2 volume).toReal ≤ K*N s := by
    have bounds := H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
      (C := C) g q hm hq ρ a b ha hb c d χ hc hd r r'
    obtain ⟨K,hK,hp,hn⟩ := bounds
    refine ⟨K,hK,?_⟩
    intro s
    have hh := (hp s).trans (mul_le_mul_of_nonneg_left (h2 s) hK)
    simpa only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] using hh
  have ht (r r' r'' : EuStd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ
        (chartCoordinatesLinear I c d χ (toSection I _ s)) z r) y r') x r'') 2 volume).toReal ≤ K*N s := by
    have bounds := H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3
      (C := C) g q hm hq ρ a b ha hb c d χ hc hd r r' r''
    obtain ⟨K,hK,hp,hn⟩ := bounds
    refine ⟨K,hK,?_⟩
    intro s
    have hh := (hp s).trans (mul_le_mul_of_nonneg_left (h3 s) hK)
    simpa only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp,
      thirdDerivativeCoordinatesLinear,secondDerivativeCoordinatesLinear,derivativeCoordinatesLinear] using hh
  have hfour : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      (eLpNorm (fun x₄ => fderiv ℝ (fun x₃ => fderiv ℝ (fun x₂ => fderiv ℝ (fun x₁ => fderiv ℝ
        (chartCoordinatesLinear I c d χ (toSection I _ s)) x₁ v) x₂ w) x₃ z) x₄ t) 2 volume).toReal ≤ K*N s := by
    have bounds := H4ChartDerivatives4.exists_arbitrary_cutoff_fourthDerivative_le_H4
      (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w z t
    obtain ⟨K,hK,hp,hn⟩ := bounds
    refine ⟨K,hK,?_⟩
    intro s
    have he :
        (eLpNorm (fun x₄ => fderiv ℝ (fun x₃ => fderiv ℝ (fun x₂ => fderiv ℝ (fun x₁ => fderiv ℝ
          (chartCoordinatesLinear I c d χ (toSection I _ s)) x₁ v) x₂ w) x₃ z) x₄ t) 2 volume).toReal =
        ‖fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I c d χ.contMDiff hc hd v w z t (toSection I _ s)‖ := by
      simp only [fourthDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp,
        thirdDerivativeCoordinatesLinear,secondDerivativeCoordinatesLinear,derivativeCoordinatesLinear]
    exact he.trans_le (hp s)
  apply finite_uniform_bound _ N (fun s => norm_nonneg _)
  intro i
  fin_cases i
  · exact hz
  · exact hf v
  · exact hf w
  · exact hf z
  · exact hs v w
  · exact hs v z
  · exact hs w z
  · exact ht v w z
  · exact hf t
  · exact hs v t
  · exact hs w t
  · exact hs z t
  · exact ht v w t
  · exact ht v z t
  · exact ht w z t
  · exact hfour

/-- Every ordered subset jet through four of the actual arbitrary-cutoff
coordinates is uniformly controlled by the SAME literal H4 norm. -/
theorem exists_negative_ordered_cutoff_jets_le_H4
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w z t : EuStd) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : NegativeSmoothL2 C g) (i : Fin 16),
      (eLpNorm (FourthMatrixProduct.orderedJets v w z t
        (chartCoordinatesLinear I c d χ (toSection I _ s)) i) 2 volume).toReal ≤
      K * ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  let N : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  have h3 (s : NegativeSmoothL2 C g) :
      ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N s :=
    HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
  have h2 (s : NegativeSmoothL2 C g) :
      ‖smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N s :=
    (HermitianSectionH3.toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)).trans (h3 s)
  have h1 (s : NegativeSmoothL2 C g) :
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N s :=
    (H2JetNorm.smooth_oldH1_le_H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb s).trans (h2 s)
  have hz : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      (eLpNorm (chartCoordinatesLinear I c d χ (toSection I _ s)) 2 volume).toReal ≤ K*N s := by
    obtain ⟨K,hK,hbnd⟩ := exists_chartCoordinates_norm_le
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
    refine ⟨K,hK.le,?_⟩
    intro s
    have hh := (hbnd s).trans (mul_le_mul_of_nonneg_left
      ((ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb s).trans (h1 s)) hK.le)
    simpa only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] using hh
  have hf (r : EuStd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      (eLpNorm (fun x => fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ s)) x r) 2 volume).toReal ≤ K*N s := by
    obtain ⟨K,hK,hbnd⟩ := H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd r
    refine ⟨K,hK,?_⟩
    intro s
    have hh := (hbnd s).trans (mul_le_mul_of_nonneg_left (h1 s) hK)
    simpa only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] using hh
  have hs (r r' : EuStd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
        (chartCoordinatesLinear I c d χ (toSection I _ s)) y r) x r') 2 volume).toReal ≤ K*N s := by
    have bounds := H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
      (C := C) g q hm hq ρ a b ha hb c d χ hc hd r r'
    obtain ⟨K,hK,hp,hn⟩ := bounds
    refine ⟨K,hK,?_⟩
    intro s
    have hh := (hn s).trans (mul_le_mul_of_nonneg_left (h2 s) hK)
    simpa only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] using hh
  have ht (r r' r'' : EuStd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ
        (chartCoordinatesLinear I c d χ (toSection I _ s)) z r) y r') x r'') 2 volume).toReal ≤ K*N s := by
    have bounds := H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3
      (C := C) g q hm hq ρ a b ha hb c d χ hc hd r r' r''
    obtain ⟨K,hK,hp,hn⟩ := bounds
    refine ⟨K,hK,?_⟩
    intro s
    have hh := (hn s).trans (mul_le_mul_of_nonneg_left (h3 s) hK)
    simpa only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp,
      thirdDerivativeCoordinatesLinear,secondDerivativeCoordinatesLinear,derivativeCoordinatesLinear] using hh
  have hfour : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      (eLpNorm (fun x₄ => fderiv ℝ (fun x₃ => fderiv ℝ (fun x₂ => fderiv ℝ (fun x₁ => fderiv ℝ
        (chartCoordinatesLinear I c d χ (toSection I _ s)) x₁ v) x₂ w) x₃ z) x₄ t) 2 volume).toReal ≤ K*N s := by
    have bounds := H4ChartDerivatives4.exists_arbitrary_cutoff_fourthDerivative_le_H4
      (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w z t
    obtain ⟨K,hK,hp,hn⟩ := bounds
    refine ⟨K,hK,?_⟩
    intro s
    have he :
        (eLpNorm (fun x₄ => fderiv ℝ (fun x₃ => fderiv ℝ (fun x₂ => fderiv ℝ (fun x₁ => fderiv ℝ
          (chartCoordinatesLinear I c d χ (toSection I _ s)) x₁ v) x₂ w) x₃ z) x₄ t) 2 volume).toReal =
        ‖fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I c d χ.contMDiff hc hd v w z t (toSection I _ s)‖ := by
      simp only [fourthDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp,
        thirdDerivativeCoordinatesLinear,secondDerivativeCoordinatesLinear,derivativeCoordinatesLinear]
    exact he.trans_le (hn s)
  apply finite_uniform_bound _ N (fun s => norm_nonneg _)
  intro i
  fin_cases i
  · exact hz
  · exact hf v
  · exact hf w
  · exact hf z
  · exact hs v w
  · exact hs v z
  · exact hs w z
  · exact ht v w z
  · exact hf t
  · exact hs v t
  · exact hs w t
  · exact hs z t
  · exact ht v w t
  · exact ht v z t
  · exact ht w z t
  · exact hfour

end IndexTheory.Index.Spin4.FirstJetH3Image4
