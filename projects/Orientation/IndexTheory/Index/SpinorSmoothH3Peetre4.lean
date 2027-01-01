import IndexTheory.Index.SpinorFirstJetH1Image4
import IndexTheory.Index.SmoothH3Assembly
noncomputable section
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SmoothH3Peetre4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionH3
open FirstJetLift FirstJetBounds4 FirstJetH1Image4 BundleDiracComposition4 WeakDirac4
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

set_option backward.isDefEq.respectTransparency false in
/-- Each actual ordered third jet is bounded by H2(s)+H2(D₀s).
The proof first estimates the H1 Dirac image of a first-jet lift directly,
then applies the already proved H2 lower estimate to that smooth lift. -/
theorem exists_reference_thirdJet_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w z : EuStd) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  let pJ : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖
  let nJ : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pJ s ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nJ s ≤ B*(nN s+pN (negativeTestOperator A g q hm R s)))
  have lower : ∃ P : ℝ, 0 ≤ P ∧
      (∀ s : PositiveSmoothL2 C g, ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ P *
        (‖positiveSmoothEmbedding C g s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g, ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ P *
        (‖negativeSmoothEmbedding C g s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    SmoothH2Peetre4.simultaneous_reference_smooth_H2_Peetre (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  obtain ⟨η,hη,hηc,hηd,he,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  obtain ⟨K,hK,hkp,hkn⟩ := H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
    (C := C) g q hm hq ρ a b ha hb c d ηm hηc hηd w z
  obtain ⟨Lp,hLp,hlp⟩ := exists_positive_firstJetLift_L2_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  obtain ⟨Ln,hLn,hln⟩ := exists_negative_firstJetLift_L2_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  have imageBound : ∃ T : ℝ, 0 ≤ T ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb
          (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
          T * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb
          (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
          T * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    exists_firstJet_Dirac_H1_bound (C := C) A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨T,hT,htp,htn⟩ := imageBound
  have hL : 0 ≤ Lp + Ln + T := by positivity
  refine ⟨K*P*(Lp+Ln+T),mul_nonneg (mul_nonneg hK hP) hL,?_,?_⟩
  · intro s
    let t := firstJetLift I g c d χ.contMDiff hc hd s v
    have hPeetre := hp t
    rw [(positiveSmoothEmbedding C g).norm_map] at hPeetre
    have hl := (hlp s).trans (mul_le_mul_of_nonneg_left
      (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s) hLp)
    have ht := htp s
    have hN := norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s)
    have hD := norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s))
    have hsum : ‖t‖ + ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R t)‖ ≤
        (Lp+Ln+T)*(‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖) := by
      dsimp only [t]
      nlinarith only [hl,ht,mul_nonneg hLp hD,mul_nonneg hLn hN,mul_nonneg hLn hD]
    have hx : ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb t‖ := by
      rw [← SmoothH3Assembly.firstJetLift_secondDerivativeL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
        hη hηc hηd he.self_of_nhdsSet s v w z]
      exact hkp t
    exact hx.trans ((mul_le_mul_of_nonneg_left
      (hPeetre.trans (mul_le_mul_of_nonneg_left hsum hP)) hK).trans_eq (by ring))
  · intro s
    let t := firstJetLift I g c d χ.contMDiff hc hd s v
    have hPeetre := hn t
    rw [(negativeSmoothEmbedding C g).norm_map] at hPeetre
    have hl := (hln s).trans (mul_le_mul_of_nonneg_left
      (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s) hLn)
    have ht := htn s
    have hN := norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s)
    have hD := norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s))
    have hsum : ‖t‖ + ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R t)‖ ≤
        (Lp+Ln+T)*(‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖) := by
      dsimp only [t]
      nlinarith only [hl,ht,mul_nonneg hLn hD,mul_nonneg hLp hN,mul_nonneg hLp hD]
    have hx : ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb t‖ := by
      rw [← SmoothH3Assembly.firstJetLift_secondDerivativeL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
        hη hηc hηd he.self_of_nhdsSet s v w z]
      exact hkn t
    exact hx.trans ((mul_le_mul_of_nonneg_left
      (hPeetre.trans (mul_le_mul_of_nonneg_left hsum hP)) hK).trans_eq (by ring))


set_option backward.isDefEq.respectTransparency false in
theorem simultaneous_reference_smooth_H3_le_H2_graph :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  classical
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ B*(nN s+pN (negativeTestOperator A g q hm R s)))
  have each (ji : J × (Fin (Module.finrank ℝ E4) × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)))) :
      ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖thirdDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
          (EuclideanSpace.single ji.2.2.2 1) (toSection I _ s)‖ ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖thirdDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
          (EuclideanSpace.single ji.2.2.2 1) (toSection I _ s)‖ ≤ B*(nN s+pN (negativeTestOperator A g q hm R s))) :=
    exists_reference_thirdJet_bound (C := C) g q hm hq ρ a b ha hb
      (a ji.1) (b ji.1) ⟨ρ ji.1,(ρ ji.1).contMDiff⟩ (ha ji.1) (hb ji.1)
      (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1) (EuclideanSpace.single ji.2.2.2 1)
  choose B hB hp hn using each
  have hsumB : 0 ≤ ∑ ji, B ji := Finset.sum_nonneg fun ji _ => hB ji
  refine ⟨1 + ∑ ji, B ji,add_nonneg zero_le_one hsumB,?_,?_⟩
  · intro s
    have hs := Finset.sum_le_sum (fun ji (_ : ji ∈ Finset.univ) => hp ji s)
    rw [← Finset.sum_mul] at hs
    have hg := SmoothH3Assembly.smoothEmbeddingH3_norm_le_H2_add_thirdJets (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s
    have hN := norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s)
    have hD := norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb
      (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s))
    nlinarith only [hs,hg,hN,hD]
  · intro s
    have hs := Finset.sum_le_sum (fun ji (_ : ji ∈ Finset.univ) => hn ji s)
    rw [← Finset.sum_mul] at hs
    have hg := SmoothH3Assembly.smoothEmbeddingH3_norm_le_H2_add_thirdJets (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s
    have hN := norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s)
    have hD := norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb
      (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s))
    nlinarith only [hs,hg,hN,hD]

private theorem improve_peetre_constant {x h n d e B P : ℝ}
    (hx : x ≤ B * (h + d)) (hh : h ≤ P * (n + e)) (he : e ≤ d)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hn : 0 ≤ n) :
    x ≤ (B * (P + 1)) * (n + d) := by
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hP)
  have hs : h + d ≤ (P + 1) * (n + d) := by nlinarith only [hh',hn]
  exact hx.trans ((mul_le_mul_of_nonneg_left hs hB).trans_eq (mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Reference smooth H3 Peetre on the actual minimal H3, old H2 and
original L2 carriers. ONE constant works for both original chiral sections;
no desired higher estimate, H3 upper bound or weak realization is supplied. -/
theorem simultaneous_reference_smooth_H3_Peetre :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖positiveSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖negativeSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 I g ρ a b ha hb s‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ B*(‖positiveSmoothEmbedding C g s‖+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ B*(‖negativeSmoothEmbedding C g s‖+pN (negativeTestOperator A g q hm R s)))
  have lower : ∃ P : ℝ, 0 ≤ P ∧
      (∀ s : PositiveSmoothL2 C g, pN s ≤ P *
        (‖positiveSmoothEmbedding C g s‖ + ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g, nN s ≤ P *
        (‖negativeSmoothEmbedding C g s‖ + ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    SmoothH2Peetre4.simultaneous_reference_smooth_H2_Peetre (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hpp,hnp⟩ := lower
  have graph : ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g, pO s ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
      (∀ s : NegativeSmoothL2 C g, nO s ≤ B*(nN s+pN (negativeTestOperator A g q hm R s))) :=
    simultaneous_reference_smooth_H3_le_H2_graph (C := C) g q hm hq ρ a b ha hb
  obtain ⟨B,hB,hp,hn⟩ := graph
  refine ⟨B * (P + 1),mul_nonneg hB (add_nonneg hP zero_le_one),?_,?_⟩
  · intro s
    exact improve_peetre_constant (hp s) (hpp s)
      (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb _) hB hP (norm_nonneg _)
  · intro s
    exact improve_peetre_constant (hn s) (hnp s)
      (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb _) hB hP (norm_nonneg _)

end IndexTheory.Index.Spin4.SmoothH3Peetre4
