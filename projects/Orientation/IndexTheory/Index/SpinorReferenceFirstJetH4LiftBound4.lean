import IndexTheory.Index.SpinorFirstJetH3Image4
import IndexTheory.Index.SpinorSmoothH4Peetre4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceFirstJetH4Bound4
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

private theorem lift_norm_bound {x a b n d P L T : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hx : x ≤ P * (a + b)) (ha : a ≤ L * n) (hb : b ≤ T * (n + d)) :
    x ≤ (P * (L + T)) * (n + d) := by
  have hs : a + b ≤ (L + T) * (n + d) := by
    nlinarith only [ha, hb, mul_nonneg hL hd]
  exact hx.trans ((mul_le_mul_of_nonneg_left hs hP).trans_eq (mul_assoc _ _ _).symm)

/-- Actual first-jet lifts have a uniform H4 bound from the original H4 graph
norm. The actual H3 Dirac image is controlled BEFORE applying the existing H4
lower estimate; no H4 estimate for the lift or H5 result is assumed. -/
theorem exists_reference_firstJet_H4_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd)
    :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
          (firstJetLift I g c d χ.contMDiff hc hd s v)‖ ≤
          K * (‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
              (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
          (firstJetLift I g c d χ.contMDiff hc hd s v)‖ ≤
          K * (‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
              (negativeTestOperator A g q hm R s)‖)) := by
  intro A R
  let pN : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pO : PositiveSmoothL2 C g → ℝ := fun s => pN (firstJetLift I g c d χ.contMDiff hc hd s v)
  let nO : NegativeSmoothL2 C g → ℝ := fun s => nN (firstJetLift I g c d χ.contMDiff hc hd s v)
  change ∃ K : ℝ, 0 ≤ K ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ K*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ K*(nN s+pN (negativeTestOperator A g q hm R s)))
  have image := FirstJetH3Image4.exists_uniform_firstJet_Dirac_H3_bound
    (C := C) A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨T, hT, htp, htn⟩ := image
  have lower := SmoothH4Peetre4.simultaneous_reference_smooth_H4_Peetre
    (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P, hP, hp, hn⟩ := lower
  have plift := exists_positive_firstJetLift_L2_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  obtain ⟨Lp, hLp, hlp⟩ := plift
  have nlift := exists_negative_firstJetLift_L2_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  obtain ⟨Ln, hLn, hln⟩ := nlift
  refine ⟨P * (Lp + Ln + T), mul_nonneg hP (add_nonneg (add_nonneg hLp hLn) hT), ?_, ?_⟩
  · intro s
    let t := firstJetLift I g c d χ.contMDiff hc hd s v
    have hs : ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
      exact HermitianSectionH4.toH1_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
    have hl := ((positiveSmoothEmbedding C g).norm_map t).trans_le
      ((hlp s).trans (mul_le_mul_of_nonneg_left hs hLp))
    have hsum : ‖positiveSmoothEmbedding C g t‖ ≤ (Lp + Ln) *
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ :=
      hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hLn) (norm_nonneg _))
    exact lift_norm_bound hP (add_nonneg hLp hLn) (norm_nonneg _) (hp t) hsum (htp s)
  · intro s
    let t := firstJetLift I g c d χ.contMDiff hc hd s v
    have hs : ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
      exact HermitianSectionH4.toH1_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
    have hl := ((negativeSmoothEmbedding C g).norm_map t).trans_le
      ((hln s).trans (mul_le_mul_of_nonneg_left hs hLn))
    have hsum : ‖negativeSmoothEmbedding C g t‖ ≤ (Lp + Ln) *
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ :=
      hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hLp) (norm_nonneg _))
    exact lift_norm_bound hP (add_nonneg hLp hLn) (norm_nonneg _) (hn t) hsum (htn s)

end IndexTheory.Index.Spin4.ReferenceFirstJetH4Bound4
