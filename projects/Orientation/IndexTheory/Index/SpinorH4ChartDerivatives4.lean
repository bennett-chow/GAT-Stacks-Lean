import IndexTheory.Index.SpinorH4UpperRealization4
import IndexTheory.Index.SpinorSmoothH4Peetre4
import IndexTheory.Index.SpinorH3ChartDerivatives4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H4ChartDerivatives4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open BundleDiracComposition4 SmoothH4Peetre4 H4Dirac4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w z t : EuStd)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem scalar_fourth_bound (x n d y B P Q : ℝ)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hy : 0 ≤ y)
    (hx : x ≤ B * (n+d)) (hn : n ≤ y) (hd : d ≤ P*y) :
    x ≤ B*(1+P+Q)*y := by
  have h := hx.trans (mul_le_mul_of_nonneg_left (add_le_add hn hd) hB)
  nlinarith only [h, mul_nonneg hB (mul_nonneg hQ hy)]

private theorem scalar_family_bound {S T : Type*}
    (jp np dp yp : S → ℝ) (jn nn dn yn : T → ℝ)
    (hyp : ∀ s, 0 ≤ yp s) (hyn : ∀ s, 0 ≤ yn s)
    (hnp : ∀ s, np s ≤ yp s) (hnn : ∀ s, nn s ≤ yn s)
    (hl : ∃ B : ℝ, 0 ≤ B ∧ (∀ s, jp s ≤ B*(np s+dp s)) ∧
      (∀ s, jn s ≤ B*(nn s+dn s)))
    (hup : ∃ P : ℝ, 0 ≤ P ∧ ∀ s, dp s ≤ P*yp s)
    (hun : ∃ N : ℝ, 0 ≤ N ∧ ∀ s, dn s ≤ N*yn s) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s, jp s ≤ K*yp s) ∧ (∀ s, jn s ≤ K*yn s) := by
  obtain ⟨B,hB,hp,hn⟩ := hl
  obtain ⟨P,hP,hDp⟩ := hup
  obtain ⟨N,hN,hDn⟩ := hun
  refine ⟨B*(1+P+N), mul_nonneg hB (by positivity), ?_, ?_⟩
  · intro s
    exact scalar_fourth_bound _ _ _ _ B P N hB hN (hyp s) (hp s) (hnp s) (hDp s)
  · intro s
    have hs := scalar_fourth_bound _ _ _ _ B N P hB hP (hyn s) (hn s) (hnn s) (hDn s)
    have he : B*(1+N+P)*yn s = B*(1+P+N)*yn s := by ring
    exact hs.trans_eq he

private theorem projected_scalar_bound {S X Y : Type*}
    (e : S → X) (f : S → Y) (p : X → Y) (nx : X → ℝ) (ny : Y → ℝ)
    (hp : ∀ x, ny (p x) ≤ nx x) (he : ∀ s, p (e s) = f s) :
    ∀ s, ny (f s) ≤ nx (e s) := by
  intro s
  exact (congrArg ny (he s)).symm.trans_le (hp (e s))

include q hm hq in
/-- A fixed arbitrary cutoff and ordered direction quadruple have one uniform
fourth-derivative bound before both families of original smooth H4 sections. -/
theorem exists_arbitrary_cutoff_fourthDerivative_le_H4 :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I g ρ a b ha hb s‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pJ : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s)‖
  let pN : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let pD : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖
  let pY : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nJ : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s)‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let nD : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖
  let nY : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  change ∃ K : ℝ, 0 ≤ K ∧ (∀ s, pJ s ≤ K*pY s) ∧ (∀ s, nJ s ≤ K*nY s)
  apply scalar_family_bound pJ pN pD pY nJ nN nD nY
    (fun s => norm_nonneg _) (fun s => norm_nonneg _)
  · exact projected_scalar_bound
      (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      norm norm
      (toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (toH3_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
  · exact projected_scalar_bound
      (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      norm norm
      (toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (toH3_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
  · exact exists_reference_fourthJet_bound (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w z t
  · exact exists_positive_smooth_H4_H3_bound (C := C) g q hm hq A R ρ a b ha hb
  · exact exists_negative_smooth_H4_H3_bound (C := C) g q hm hq A R ρ a b ha hb

include q hm hq in
/-- Original smooth H4 density gives the unique bounded ordered fourth-cutoff map.
The uniform bound is produced from geometry, not supplied as a premise. -/
theorem exists_unique_positive_H4_cutoff_fourthDerivative :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp positiveSpinors 2 (volume : Measure EuStd),
        (∀ s : PositiveSmoothL2 C g,
          T (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
            fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s)) ∧ ‖T‖ ≤ K := by
  have bounds := exists_arbitrary_cutoff_fourthDerivative_le_H4 (I := I) (M := M) (C := C)
    g q hm hq ρ a b ha hb c d χ hc hd v w z t
  obtain ⟨K,hK,hbound,_⟩ := bounds
  let f : PositiveSmoothL2 C g →ₗ[ℂ] Lp positiveSpinors 2 (volume : Measure EuStd) :=
    fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t
  let e := smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hbnd (s : PositiveSmoothL2 C g) : ‖f s‖ ≤ K * ‖e s‖ := hbound s
  refine ⟨K,hK,f.extendOfNorm e,⟨?_,?_⟩,?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  · set_option backward.isDefEq.respectTransparency false in
    exact LinearMap.opNorm_extendOfNorm_le (f := f) (e := e) hdense hK hbnd
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T
      (by apply LinearMap.ext; intro s; exact hT.1 s)).symm

/-- Actual fourth-cutoff derivative on literal H4: differentiate first along v,
then along w, then along z, then along t, with the exact original Euclidean measure. -/
def positiveFourthDerivative :
    H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure EuStd) :=
  (exists_unique_positive_H4_cutoff_fourthDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w z t).choose_spec.2.choose

@[simp] theorem positiveFourthDerivative_smooth (s : PositiveSmoothL2 C g) :
    positiveFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z t
      (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
        fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s) :=
  (exists_unique_positive_H4_cutoff_fourthDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w z t).choose_spec.2.choose_spec.1.1 s

/-- Smooth agreement uniquely determines the completed map on the SAME H4. -/
theorem positiveFourthDerivative_unique
    (T : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (hT : ∀ s : PositiveSmoothL2 C g,
      T (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
        fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s)) :
    T = positiveFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z t := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq T.continuous
      (positiveFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z t).continuous)
  intro s
  exact (hT s).trans (positiveFourthDerivative_smooth g q hm hq ρ a b ha hb c d χ hc hd v w z t s).symm

include q hm hq in
/-- Original smooth H4 density gives the unique bounded ordered fourth-cutoff map.
The uniform bound is produced from geometry, not supplied as a premise. -/
theorem exists_unique_negative_H4_cutoff_fourthDerivative :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp negativeSpinors 2 (volume : Measure EuStd),
        (∀ s : NegativeSmoothL2 C g,
          T (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
            fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s)) ∧ ‖T‖ ≤ K := by
  have bounds := exists_arbitrary_cutoff_fourthDerivative_le_H4 (I := I) (M := M) (C := C)
    g q hm hq ρ a b ha hb c d χ hc hd v w z t
  obtain ⟨K,hK,_,hbound⟩ := bounds
  let f : NegativeSmoothL2 C g →ₗ[ℂ] Lp negativeSpinors 2 (volume : Measure EuStd) :=
    fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t
  let e := smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hbnd (s : NegativeSmoothL2 C g) : ‖f s‖ ≤ K * ‖e s‖ := hbound s
  refine ⟨K,hK,f.extendOfNorm e,⟨?_,?_⟩,?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  · set_option backward.isDefEq.respectTransparency false in
    exact LinearMap.opNorm_extendOfNorm_le (f := f) (e := e) hdense hK hbnd
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T
      (by apply LinearMap.ext; intro s; exact hT.1 s)).symm

/-- Actual fourth-cutoff derivative on literal H4: differentiate first along v,
then along w, then along z, then along t, with the exact original Euclidean measure. -/
def negativeFourthDerivative :
    H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure EuStd) :=
  (exists_unique_negative_H4_cutoff_fourthDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w z t).choose_spec.2.choose

@[simp] theorem negativeFourthDerivative_smooth (s : NegativeSmoothL2 C g) :
    negativeFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z t
      (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
        fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s) :=
  (exists_unique_negative_H4_cutoff_fourthDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w z t).choose_spec.2.choose_spec.1.1 s

/-- Smooth agreement uniquely determines the completed map on the SAME H4. -/
theorem negativeFourthDerivative_unique
    (T : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (hT : ∀ s : NegativeSmoothL2 C g,
      T (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
        fourthDerivativeL2Linear I c d χ.contMDiff hc hd v w z t (toSection I _ s)) :
    T = negativeFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z t := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq T.continuous
      (negativeFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z t).continuous)
  intro s
  exact (hT s).trans (negativeFourthDerivative_smooth g q hm hq ρ a b ha hb c d χ hc hd v w z t s).symm


end IndexTheory.Index.Spin4.H4ChartDerivatives4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H4ChartDerivatives4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open BundleDiracComposition4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w z : EuStd)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The outer coordinate weak derivative of the actual completed third
cutoff derivative is this ordered fourth derivative. ONE original smooth H4
sequence supplies both original Euclidean L2 limits. -/
theorem positiveFourthDerivative_hasWeakPartialDeriv
    (k : Fin (Module.finrank ℝ E4))
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb) :
    ∀ L : positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (positiveFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd
        v w z (EuclideanSpace.single k 1) u x))
      (fun x => L (H3ChartDerivatives4.positiveThirdDerivative g q hm hq ρ a b ha hb
        c d χ hc hd v w z
        (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb u) x)) Set.univ := by
  have seq : ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => HermitianSectionH4.graphMap (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u.val) :=
    HermitianSectionH4.exists_smooth_sequence (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb u
  obtain ⟨s, hs⟩ := seq
  have ht : Tendsto
      (fun n => HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume k
    (fun n => (HermitianSectionH4.thirdDerivativeCoordinates_contDiff I c d
      χ.contMDiff hc hd (toSection I (riemannianVolumeMeasure I M g) (s n)) v w z).of_le (by simp))
    (fun n => HermitianSectionH3.thirdDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w z)
    (fun n => HermitianSectionH4.fourthDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w z (EuclideanSpace.single k 1))
  · have h :=
      ((H3ChartDerivatives4.positiveThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z).continuous.tendsto _).comp
        (((HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb).continuous.tendsto u).comp ht)
    have he (n : ℕ) :
        H3ChartDerivatives4.positiveThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z
          (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I g ρ a b ha hb
            (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors)
              (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n))) =
        HermitianSectionH3.thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z
          (toSection I (riemannianVolumeMeasure I M g) (s n)) :=
      (congrArg (H3ChartDerivatives4.positiveThirdDerivative g q hm hq ρ a b ha hb
        c d χ hc hd v w z)
        (HermitianSectionH4.toH3_smoothEmbedding (F := positiveSpinors)
          (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n))).trans
        (H3ChartDerivatives4.positiveThirdDerivative_smooth g q hm hq ρ a b ha hb
          c d χ hc hd v w z (s n))
    simpa only [Function.comp_def, he, HermitianSectionH3.thirdDerivativeL2Linear,
      HermitianSectionH3.thirdDerivativeCoordinatesLinear,
      HermitianSectionH2.secondDerivativeCoordinatesLinear,
      HermitianSectionH1.derivativeCoordinatesLinear, LinearMap.coe_mk, AddHom.coe_mk] using h
  · have h := ((positiveFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd
      v w z (EuclideanSpace.single k 1)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def, positiveFourthDerivative_smooth,
      HermitianSectionH4.fourthDerivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- On a defining partition cutoff, the arbitrary-cutoff extension is the
literal ordered H4 graph coordinate, with inner i, then k, then l, and outer m. -/
theorem positiveFourthDerivative_defining_coordinate
    (j : J) (i k l m : Fin (Module.finrank ℝ E4)) :
    positiveFourthDerivative (C := C) g q hm hq ρ a b ha hb
      (a j) (b j) ⟨ρ j, (ρ j).contMDiff⟩ (ha j) (hb j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) =
      HermitianSectionH4.fourthJetCoordinate (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb j i k l m := by
  symm
  apply positiveFourthDerivative_unique
  intro s
  exact HermitianSectionH4.fourthJetCoordinate_smoothEmbedding (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb s j i k l m

/-- The outer coordinate weak derivative of the actual completed third
cutoff derivative is this ordered fourth derivative. ONE original smooth H4
sequence supplies both original Euclidean L2 limits. -/
theorem negativeFourthDerivative_hasWeakPartialDeriv
    (k : Fin (Module.finrank ℝ E4))
    (u : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb) :
    ∀ L : negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (negativeFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd
        v w z (EuclideanSpace.single k 1) u x))
      (fun x => L (H3ChartDerivatives4.negativeThirdDerivative g q hm hq ρ a b ha hb
        c d χ hc hd v w z
        (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb u) x)) Set.univ := by
  have seq : ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => HermitianSectionH4.graphMap (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u.val) :=
    HermitianSectionH4.exists_smooth_sequence (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha hb u
  obtain ⟨s, hs⟩ := seq
  have ht : Tendsto
      (fun n => HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume k
    (fun n => (HermitianSectionH4.thirdDerivativeCoordinates_contDiff I c d
      χ.contMDiff hc hd (toSection I (riemannianVolumeMeasure I M g) (s n)) v w z).of_le (by simp))
    (fun n => HermitianSectionH3.thirdDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w z)
    (fun n => HermitianSectionH4.fourthDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w z (EuclideanSpace.single k 1))
  · have h :=
      ((H3ChartDerivatives4.negativeThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z).continuous.tendsto _).comp
        (((HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb).continuous.tendsto u).comp ht)
    have he (n : ℕ) :
        H3ChartDerivatives4.negativeThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z
          (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I g ρ a b ha hb
            (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors)
              (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n))) =
        HermitianSectionH3.thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z
          (toSection I (riemannianVolumeMeasure I M g) (s n)) :=
      (congrArg (H3ChartDerivatives4.negativeThirdDerivative g q hm hq ρ a b ha hb
        c d χ hc hd v w z)
        (HermitianSectionH4.toH3_smoothEmbedding (F := negativeSpinors)
          (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n))).trans
        (H3ChartDerivatives4.negativeThirdDerivative_smooth g q hm hq ρ a b ha hb
          c d χ hc hd v w z (s n))
    simpa only [Function.comp_def, he, HermitianSectionH3.thirdDerivativeL2Linear,
      HermitianSectionH3.thirdDerivativeCoordinatesLinear,
      HermitianSectionH2.secondDerivativeCoordinatesLinear,
      HermitianSectionH1.derivativeCoordinatesLinear, LinearMap.coe_mk, AddHom.coe_mk] using h
  · have h := ((negativeFourthDerivative g q hm hq ρ a b ha hb c d χ hc hd
      v w z (EuclideanSpace.single k 1)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def, negativeFourthDerivative_smooth,
      HermitianSectionH4.fourthDerivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- On a defining partition cutoff, the arbitrary-cutoff extension is the
literal ordered H4 graph coordinate, with inner i, then k, then l, and outer m. -/
theorem negativeFourthDerivative_defining_coordinate
    (j : J) (i k l m : Fin (Module.finrank ℝ E4)) :
    negativeFourthDerivative (C := C) g q hm hq ρ a b ha hb
      (a j) (b j) ⟨ρ j, (ρ j).contMDiff⟩ (ha j) (hb j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) =
      HermitianSectionH4.fourthJetCoordinate (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb j i k l m := by
  symm
  apply negativeFourthDerivative_unique
  intro s
  exact HermitianSectionH4.fourthJetCoordinate_smoothEmbedding (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb s j i k l m

end IndexTheory.Index.Spin4.H4ChartDerivatives4
