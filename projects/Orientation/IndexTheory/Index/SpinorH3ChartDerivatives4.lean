import IndexTheory.Index.SpinorH3UpperRealization4
import IndexTheory.Index.SpinorSmoothH3Peetre4
import IndexTheory.Index.SpinorH2ChartDerivatives4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.H3ChartDerivatives4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH3 HermitianSectionChartL2 WeakDirac4
open BundleDiracComposition4 SmoothH3Peetre4 H3Dirac4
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

private theorem scalar_third_bound (x n d y B P Q : ℝ)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hy : 0 ≤ y)
    (hx : x ≤ B * (n+d)) (hn : n ≤ y) (hd : d ≤ P*y) :
    x ≤ B*(1+P+Q)*y := by
  have h := hx.trans (mul_le_mul_of_nonneg_left (add_le_add hn hd) hB)
  nlinarith only [h, mul_nonneg hB (mul_nonneg hQ hy)]

include q hm hq in
/-- A fixed arbitrary cutoff and ordered direction triple have one uniform
third-derivative bound before both families of original smooth H3 sections. -/
theorem exists_arbitrary_cutoff_thirdDerivative_le_H3 :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I g ρ a b ha hb s‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower : ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          B * (‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
              I g ρ a b ha hb s‖ +
            ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
              I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          B * (‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
              I g ρ a b ha hb s‖ +
            ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
              I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    exists_reference_thirdJet_bound (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w z
  obtain ⟨B,hB,hp,hn⟩ := lower
  have upperP := exists_positive_smooth_H3_H2_bound (C := C) g q hm hq A R ρ a b ha hb
  have upperN := exists_negative_smooth_H3_H2_bound (C := C) g q hm hq A R ρ a b ha hb
  obtain ⟨P,hP,hDp⟩ := upperP
  obtain ⟨N,hN,hDn⟩ := upperN
  refine ⟨B*(1+P+N),mul_nonneg hB (by positivity),?_,?_⟩
  · intro s
    have hh := toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s)
    exact scalar_third_bound _ _ _ _ B P N hB hN (norm_nonneg _) (hp s) hh (hDp s)
  · intro s
    have hh := toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s)
    have hs := scalar_third_bound _ _ _ _ B N P hB hP (norm_nonneg _) (hn s) hh (hDn s)
    have he (y : ℝ) : B*(1+N+P)*y = B*(1+P+N)*y := by ring
    exact hs.trans_eq (he _)

include q hm hq in
/-- Original smooth H3 density gives the unique bounded ordered third-cutoff map.
The uniform bound is produced from geometry, not supplied as a premise. -/
theorem exists_unique_positive_H3_cutoff_thirdDerivative :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp positiveSpinors 2 (volume : Measure EuStd),
        (∀ s : PositiveSmoothL2 C g,
          T (smoothEmbeddingH3 I g ρ a b ha hb s) =
            thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)) ∧ ‖T‖ ≤ K := by
  have bounds : ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) :=
    exists_arbitrary_cutoff_thirdDerivative_le_H3 (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w z
  obtain ⟨K,hK,hbound,_⟩ := bounds
  let f : PositiveSmoothL2 C g →ₗ[ℂ] Lp positiveSpinors 2 (volume : Measure EuStd) :=
    thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z
  let e := smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH3 I g ρ a b ha hb
  have hbnd (s : PositiveSmoothL2 C g) : ‖f s‖ ≤ K * ‖e s‖ := hbound s
  refine ⟨K,hK,f.extendOfNorm e,⟨?_,?_⟩,?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  · set_option backward.isDefEq.respectTransparency false in
    exact LinearMap.opNorm_extendOfNorm_le (f := f) (e := e) hdense hK hbnd
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T
      (by apply LinearMap.ext; intro s; exact hT.1 s)).symm

/-- Actual third-cutoff derivative on literal H3: differentiate first along v,
then along w, then along z, with the exact original Euclidean measure. -/
def positiveThirdDerivative :
    H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure EuStd) :=
  (exists_unique_positive_H3_cutoff_thirdDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w z).choose_spec.2.choose

@[simp] theorem positiveThirdDerivative_smooth (s : PositiveSmoothL2 C g) :
    positiveThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z
      (smoothEmbeddingH3 I g ρ a b ha hb s) =
        thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s) :=
  (exists_unique_positive_H3_cutoff_thirdDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w z).choose_spec.2.choose_spec.1.1 s

/-- Smooth agreement uniquely determines the completed map on the SAME H3. -/
theorem positiveThirdDerivative_unique
    (T : H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (hT : ∀ s : PositiveSmoothL2 C g,
      T (smoothEmbeddingH3 I g ρ a b ha hb s) =
        thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)) :
    T = positiveThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH3 I g ρ a b ha hb)
    (isClosed_eq T.continuous
      (positiveThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z).continuous)
  intro s
  exact (hT s).trans (positiveThirdDerivative_smooth g q hm hq ρ a b ha hb c d χ hc hd v w z s).symm

include q hm hq in
/-- Original smooth H3 density gives the unique bounded ordered third-cutoff map.
The uniform bound is produced from geometry, not supplied as a premise. -/
theorem exists_unique_negative_H3_cutoff_thirdDerivative :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp negativeSpinors 2 (volume : Measure EuStd),
        (∀ s : NegativeSmoothL2 C g,
          T (smoothEmbeddingH3 I g ρ a b ha hb s) =
            thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)) ∧ ‖T‖ ≤ K := by
  have bounds : ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) :=
    exists_arbitrary_cutoff_thirdDerivative_le_H3 (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w z
  obtain ⟨K,hK,_,hbound⟩ := bounds
  let f : NegativeSmoothL2 C g →ₗ[ℂ] Lp negativeSpinors 2 (volume : Measure EuStd) :=
    thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z
  let e := smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH3 I g ρ a b ha hb
  have hbnd (s : NegativeSmoothL2 C g) : ‖f s‖ ≤ K * ‖e s‖ := hbound s
  refine ⟨K,hK,f.extendOfNorm e,⟨?_,?_⟩,?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  · set_option backward.isDefEq.respectTransparency false in
    exact LinearMap.opNorm_extendOfNorm_le (f := f) (e := e) hdense hK hbnd
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T
      (by apply LinearMap.ext; intro s; exact hT.1 s)).symm

/-- Actual third-cutoff derivative on literal H3: differentiate first along v,
then along w, then along z, with the exact original Euclidean measure. -/
def negativeThirdDerivative :
    H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure EuStd) :=
  (exists_unique_negative_H3_cutoff_thirdDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w z).choose_spec.2.choose

@[simp] theorem negativeThirdDerivative_smooth (s : NegativeSmoothL2 C g) :
    negativeThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z
      (smoothEmbeddingH3 I g ρ a b ha hb s) =
        thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s) :=
  (exists_unique_negative_H3_cutoff_thirdDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w z).choose_spec.2.choose_spec.1.1 s

/-- Smooth agreement uniquely determines the completed map on the SAME H3. -/
theorem negativeThirdDerivative_unique
    (T : H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (hT : ∀ s : NegativeSmoothL2 C g,
      T (smoothEmbeddingH3 I g ρ a b ha hb s) =
        thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w z (toSection I _ s)) :
    T = negativeThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH3 I g ρ a b ha hb)
    (isClosed_eq T.continuous
      (negativeThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd v w z).continuous)
  intro s
  exact (hT s).trans (negativeThirdDerivative_smooth g q hm hq ρ a b ha hb c d χ hc hd v w z s).symm


end IndexTheory.Index.Spin4.H3ChartDerivatives4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H3ChartDerivatives4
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
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v w : EuStd)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The outer coordinate weak derivative of the actual completed second
cutoff derivative is this ordered third derivative. ONE original smooth H3
sequence supplies both original Euclidean L2 limits. -/
theorem positiveThirdDerivative_hasWeakPartialDeriv
    (k : Fin (Module.finrank ℝ E4))
    (u : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb) :
    ∀ L : positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (positiveThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd
        v w (EuclideanSpace.single k 1) u x))
      (fun x => L (H2ChartDerivatives4.positiveSecondDerivative g q hm hq ρ a b ha hb
        c d χ hc hd v w
        (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb u) x)) Set.univ := by
  have seq : ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => HermitianSectionH3.graphMap (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u.val) :=
    HermitianSectionH3.exists_smooth_sequence (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb u
  obtain ⟨s, hs⟩ := seq
  have ht : Tendsto
      (fun n => HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume k
    (fun n => (HermitianSectionH3.secondDerivativeCoordinates_contDiff I c d
      χ.contMDiff hc hd (toSection I (riemannianVolumeMeasure I M g) (s n)) v w).of_le (by simp))
    (fun n => HermitianSectionH2.secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w)
    (fun n => HermitianSectionH3.thirdDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w (EuclideanSpace.single k 1))
  · have h :=
      ((H2ChartDerivatives4.positiveSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w).continuous.tendsto _).comp
        (((HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb).continuous.tendsto u).comp ht)
    have he (n : ℕ) :
        H2ChartDerivatives4.positiveSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w
          (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I g ρ a b ha hb
            (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors)
              (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n))) =
        HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd v w
          (toSection I (riemannianVolumeMeasure I M g) (s n)) :=
      (congrArg (H2ChartDerivatives4.positiveSecondDerivative g q hm hq ρ a b ha hb
        c d χ hc hd v w)
        (HermitianSectionH3.toH2_smoothEmbedding (F := positiveSpinors)
          (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n))).trans
        (H2ChartDerivatives4.positiveSecondDerivative_smooth g q hm hq ρ a b ha hb
          c d χ hc hd v w (s n))
    simpa only [Function.comp_def, he, HermitianSectionH2.secondDerivativeL2Linear,
      LinearMap.coe_mk, AddHom.coe_mk] using h
  · have h := ((positiveThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd
      v w (EuclideanSpace.single k 1)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def, positiveThirdDerivative_smooth,
      HermitianSectionH3.thirdDerivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- On a defining partition cutoff, the arbitrary-cutoff extension is the
literal ordered H3 graph coordinate, with inner i, middle k and outer l. -/
theorem positiveThirdDerivative_defining_coordinate
    (j : J) (i k l : Fin (Module.finrank ℝ E4)) :
    positiveThirdDerivative (C := C) g q hm hq ρ a b ha hb
      (a j) (b j) ⟨ρ j, (ρ j).contMDiff⟩ (ha j) (hb j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
      HermitianSectionH3.thirdJetCoordinate (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb j i k l := by
  symm
  apply positiveThirdDerivative_unique
  intro s
  exact HermitianSectionH3.thirdJetCoordinate_smoothEmbedding (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb s j i k l

/-- The outer coordinate weak derivative of the actual completed second
cutoff derivative is this ordered third derivative. ONE original smooth H3
sequence supplies both original Euclidean L2 limits. -/
theorem negativeThirdDerivative_hasWeakPartialDeriv
    (k : Fin (Module.finrank ℝ E4))
    (u : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb) :
    ∀ L : negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (negativeThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd
        v w (EuclideanSpace.single k 1) u x))
      (fun x => L (H2ChartDerivatives4.negativeSecondDerivative g q hm hq ρ a b ha hb
        c d χ hc hd v w
        (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb u) x)) Set.univ := by
  have seq : ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => HermitianSectionH3.graphMap (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u.val) :=
    HermitianSectionH3.exists_smooth_sequence (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha hb u
  obtain ⟨s, hs⟩ := seq
  have ht : Tendsto
      (fun n => HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume k
    (fun n => (HermitianSectionH3.secondDerivativeCoordinates_contDiff I c d
      χ.contMDiff hc hd (toSection I (riemannianVolumeMeasure I M g) (s n)) v w).of_le (by simp))
    (fun n => HermitianSectionH2.secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w)
    (fun n => HermitianSectionH3.thirdDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w (EuclideanSpace.single k 1))
  · have h :=
      ((H2ChartDerivatives4.negativeSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w).continuous.tendsto _).comp
        (((HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb).continuous.tendsto u).comp ht)
    have he (n : ℕ) :
        H2ChartDerivatives4.negativeSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w
          (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I g ρ a b ha hb
            (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors)
              (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n))) =
        HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd v w
          (toSection I (riemannianVolumeMeasure I M g) (s n)) :=
      (congrArg (H2ChartDerivatives4.negativeSecondDerivative g q hm hq ρ a b ha hb
        c d χ hc hd v w)
        (HermitianSectionH3.toH2_smoothEmbedding (F := negativeSpinors)
          (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n))).trans
        (H2ChartDerivatives4.negativeSecondDerivative_smooth g q hm hq ρ a b ha hb
          c d χ hc hd v w (s n))
    simpa only [Function.comp_def, he, HermitianSectionH2.secondDerivativeL2Linear,
      LinearMap.coe_mk, AddHom.coe_mk] using h
  · have h := ((negativeThirdDerivative g q hm hq ρ a b ha hb c d χ hc hd
      v w (EuclideanSpace.single k 1)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def, negativeThirdDerivative_smooth,
      HermitianSectionH3.thirdDerivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- On a defining partition cutoff, the arbitrary-cutoff extension is the
literal ordered H3 graph coordinate, with inner i, middle k and outer l. -/
theorem negativeThirdDerivative_defining_coordinate
    (j : J) (i k l : Fin (Module.finrank ℝ E4)) :
    negativeThirdDerivative (C := C) g q hm hq ρ a b ha hb
      (a j) (b j) ⟨ρ j, (ρ j).contMDiff⟩ (ha j) (hb j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
      HermitianSectionH3.thirdJetCoordinate (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb j i k l := by
  symm
  apply negativeThirdDerivative_unique
  intro s
  exact HermitianSectionH3.thirdJetCoordinate_smoothEmbedding (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb s j i k l

end IndexTheory.Index.Spin4.H3ChartDerivatives4
