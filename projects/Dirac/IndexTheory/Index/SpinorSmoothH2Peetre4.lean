import IndexTheory.Index.SpinorFirstJetImage4
import IndexTheory.Index.FirstJetLift
import IndexTheory.Index.SpinorDiracPeetre4
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.SmoothH2Assembly

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open HermitianScalarMultiplier ChartTestReconstruction LocalizedReconstruction
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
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


variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The genuine minimal H2 graph norm is bounded by its literal OLD H1
component and the unaveraged sum of all ordered second coordinate derivatives. -/
theorem smoothEmbeddingH2_norm_le_H1_add_secondJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s‖ +
        ∑ ji : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)),
          ‖secondDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
            (ha ji.1) (hb ji.1) (EuclideanSpace.single ji.2.1 1)
            (EuclideanSpace.single ji.2.2 1) (toSection I _ s)‖ := by
  classical
  have hsq := smoothEmbeddingH2_norm_sq I g ρ a b ha hb s
  have hsum : 0 ≤ ∑ ji, ‖(graphMap I g ρ a b ha hb s).snd ji‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsumsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun ji _ => norm_nonneg ((graphMap I g ρ a b ha hb s).snd ji))
  have hN := norm_nonneg (HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s)
  have hrough : ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s‖ +
      ∑ ji, ‖(graphMap I g ρ a b ha hb s).snd ji‖ := by
    nlinarith [norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s),mul_nonneg hN hsum]
  exact hrough
end IndexTheory.Index.SmoothH2Assembly

namespace IndexTheory.Index.Spin4.SmoothH2Peetre4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2
open FirstJetLift FirstJetBounds4 FirstJetImage4 BundleDiracComposition4 WeakDirac4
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
set_option maxHeartbeats 8000000 in
/-- Each ordered second coordinate derivative is controlled by the old H1
norms of the section and its actual reference Dirac image. The constant is
chosen from the actual first-jet lift, coefficient bounds and reference Peetre. -/
theorem exists_reference_secondJet_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w : EuStd) :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  dsimp only
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  obtain ⟨P,hP,hp,hn⟩ := DiracPeetre4.simultaneous_reference_smooth_Peetre g q hm hq ρ a b ha hb
  obtain ⟨Lp,hLp,hlp⟩ := exists_positive_firstJetLift_L2_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  obtain ⟨Ln,hLn,hln⟩ := exists_negative_firstJetLift_L2_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  obtain ⟨Ep,hEp,hep⟩ := exists_positive_secondJet_le_firstJet_H1 A g q R ρ a b ha hb c d χ hc hd v w
  obtain ⟨En,hEn,hen⟩ := exists_negative_secondJet_le_firstJet_H1 A g q R ρ a b ha hb c d χ hc hd v w
  obtain ⟨T,hT,htp,htn⟩ := exists_firstJet_Dirac_bound A g q hm R hq ρ a b ha hb c d χ hc hd v
  have hL : 0 ≤ Lp + Ln + T := by positivity
  have hE : 0 ≤ Ep + En := by positivity
  refine ⟨(Ep + En) * P * (Lp + Ln + T),mul_nonneg (mul_nonneg hE hP) hL,?_,?_⟩
  · intro s
    let t := firstJetLift I g c d χ.contMDiff hc hd s v
    have hPeetre := hp t
    rw [(positiveSmoothEmbedding C g).norm_map,(negativeSmoothEmbedding C g).norm_map] at hPeetre
    have hsum : ‖t‖ + ‖positiveTestOperator A g q hm R t‖ ≤
        (Lp + Ln + T) * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖) := by
      have hl := hlp s
      have ht := htp s
      have hN := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s)
      have hD := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s))
      dsimp only [t]
      nlinarith [mul_nonneg hLp hD,mul_nonneg hLn hN,mul_nonneg hLn hD]
    calc
      _ ≤ Ep * ‖smoothEmbeddingH1 I g ρ a b ha hb t‖ := hep s
      _ ≤ Ep * (P * ((Lp + Ln + T) * _)) :=
        mul_le_mul_of_nonneg_left (hPeetre.trans (mul_le_mul_of_nonneg_left hsum hP)) hEp
      _ ≤ (Ep + En) * (P * ((Lp + Ln + T) * _)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hEn) (by positivity)
      _ = _ := by ring
  · intro s
    let t := firstJetLift I g c d χ.contMDiff hc hd s v
    have hPeetre := hn t
    rw [(negativeSmoothEmbedding C g).norm_map,(positiveSmoothEmbedding C g).norm_map] at hPeetre
    have hsum : ‖t‖ + ‖negativeTestOperator A g q hm R t‖ ≤
        (Lp + Ln + T) * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖) := by
      have hl := hln s
      have ht := htn s
      have hN := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s)
      have hD := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s))
      dsimp only [t]
      nlinarith [mul_nonneg hLn hD,mul_nonneg hLp hN,mul_nonneg hLp hD]
    calc
      _ ≤ En * ‖smoothEmbeddingH1 I g ρ a b ha hb t‖ := hen s
      _ ≤ En * (P * ((Lp + Ln + T) * _)) :=
        mul_le_mul_of_nonneg_left (hPeetre.trans (mul_le_mul_of_nonneg_left hsum hP)) hEn
      _ ≤ (Ep + En) * (P * ((Lp + Ln + T) * _)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hEp) (by positivity)
      _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The exact minimal H2 smooth norm is bounded by old H1(s) + old H1(D₀s).
Every defining-cutoff ordered second derivative is included, with ONE constant
chosen before both original chiral sections. -/
theorem simultaneous_reference_smooth_H2_le_H1_graph :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  classical
  dsimp only
  choose B hB hp hn using fun ji : J × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)) =>
    exists_reference_secondJet_bound g q hm hq ρ a b ha hb
      (a ji.1) (b ji.1) ⟨ρ ji.1,(ρ ji.1).contMDiff⟩ (ha ji.1) (hb ji.1)
      (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
  have hsumB : 0 ≤ ∑ ji, B ji := Finset.sum_nonneg fun ji _ => hB ji
  refine ⟨1 + ∑ ji, B ji,add_nonneg zero_le_one hsumB,?_,?_⟩
  · intro s
    have hs := Finset.sum_le_sum (fun ji (_ : ji ∈ Finset.univ) => hp ji s)
    rw [← Finset.sum_mul] at hs
    have hg := SmoothH2Assembly.smoothEmbeddingH2_norm_le_H1_add_secondJets I g ρ a b ha hb s
    have hN := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s)
    have hD := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb
      (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s))
    nlinarith
  · intro s
    have hs := Finset.sum_le_sum (fun ji (_ : ji ∈ Finset.univ) => hn ji s)
    rw [← Finset.sum_mul] at hs
    have hg := SmoothH2Assembly.smoothEmbeddingH2_norm_le_H1_add_secondJets I g ρ a b ha hb s
    have hN := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s)
    have hD := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb
      (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s))
    nlinarith

private theorem improve_peetre_constant {x h n d e B P : ℝ}
    (hx : x ≤ B * (h + d)) (hh : h ≤ P * (n + e)) (he : e ≤ d)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hn : 0 ≤ n) :
    x ≤ (B * (P + 1)) * (n + d) := by
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hP)
  have hs : h + d ≤ (P + 1) * (n + d) := by nlinarith only [hh',hn]
  exact hx.trans ((mul_le_mul_of_nonneg_left hs hB).trans_eq (mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 16000000 in
/-- The genuine reference smooth H2 Peetre estimate on the unchanged H2,
old H1 and original L2 carriers. No elliptic or norm-comparison premise is
supplied. This is a smooth estimate; weak H2 realization is a separate theorem. -/
theorem simultaneous_reference_smooth_H2_Peetre :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖positiveSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖negativeSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  obtain ⟨P,hP,hpp,hnp⟩ := DiracPeetre4.simultaneous_reference_smooth_Peetre g q hm hq ρ a b ha hb
  obtain ⟨B,hB,hp,hn⟩ := simultaneous_reference_smooth_H2_le_H1_graph g q hm hq ρ a b ha hb
  refine ⟨B * (P + 1),mul_nonneg hB (add_nonneg hP zero_le_one),?_,?_⟩
  · intro s
    apply improve_peetre_constant (hp s) (hpp s) _ hB hP (norm_nonneg _)
    rw [(negativeSmoothEmbedding C g).norm_map]
    exact ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb _
  · intro s
    apply improve_peetre_constant (hn s) (hnp s) _ hB hP (norm_nonneg _)
    rw [(positiveSmoothEmbedding C g).norm_map]
    exact ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb _

end IndexTheory.Index.Spin4.SmoothH2Peetre4
