import IndexTheory.Index.SpinorH2Dirac4
import IndexTheory.Index.SpinorSmoothH2Peetre4
import IndexTheory.Index.SpinorH1ChartDerivatives4

/-! Actual arbitrary-cutoff second derivatives on the literal minimal H2,
with independently chosen base and bundle centers. Uniform bounds are derived
from actual reference geometric Dirac estimates. Weak meanings use one original
smooth H2 approximation; no maximal weak-H2 realization is assumed. -/
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.H2ChartDerivatives4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionChartL2 WeakDirac4
open BundleDiracComposition4 SmoothH2Peetre4 SmoothH2DiracUpper4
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

private local instance positiveH2NormedSpace :
    NormedSpace ℂ (H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance
private local instance negativeH2NormedSpace :
    NormedSpace ℂ (H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance

private theorem scalar_upper_combine (B P N x : ℝ) (hB : 0 ≤ B) (hN : 0 ≤ N) (hx : 0 ≤ x) :
    B * (x + P*x) ≤ B * (1+P+N) * x := by
  nlinarith [mul_nonneg hB (mul_nonneg hN hx)]

include q hm hq in
/-- A fixed arbitrary cutoff and ordered direction pair have ONE uniform
second-derivative bound for both literal chiral H2 norms, before all sections. -/
theorem exists_arbitrary_cutoff_secondDerivative_le_H2 :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower : ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          B * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    exists_reference_secondJet_bound (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w
  obtain ⟨B,hB,hp,hn⟩ := lower
  have upperP : ∃ P : ℝ, 0 ≤ P ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ ≤
        P * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    exists_positive_smooth_H2_H1_bound (C := C) g q hm hq A R ρ a b ha hb
  have upperN : ∃ N : ℝ, 0 ≤ N ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ ≤
        N * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    exists_negative_smooth_H2_H1_bound (C := C) g q hm hq A R ρ a b ha hb
  obtain ⟨P,hP,hDp⟩ := upperP
  obtain ⟨N,hN,hDn⟩ := upperN
  refine ⟨B * (1 + P + N),mul_nonneg hB (by positivity),?_,?_⟩
  · intro s
    have hh : ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
      H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s
    calc
      _ ≤ B * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
          P * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) :=
        (hp s).trans (mul_le_mul_of_nonneg_left (add_le_add hh (hDp s)) hB)
      _ ≤ _ := scalar_upper_combine B P N _ hB hN (norm_nonneg _)
  · intro s
    have hh : ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
      H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s
    calc
      _ ≤ B * (‖smoothEmbeddingH2 I g ρ a b ha hb s‖ +
          N * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) :=
        (hn s).trans (mul_le_mul_of_nonneg_left (add_le_add hh (hDn s)) hB)
      _ ≤ _ := by
        have h := scalar_upper_combine B N P ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ hB hP (norm_nonneg _)
        simpa only [add_right_comm 1 N P] using h



include q hm hq in
/-- Original smooth H2 density gives the unique bounded ordered second-cutoff map.
The uniform bound is produced from geometry, not supplied as a premise. -/
theorem exists_unique_positive_H2_cutoff_secondDerivative :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp positiveSpinors 2 (volume : Measure EuStd),
        (∀ s : PositiveSmoothL2 C g,
          T (smoothEmbeddingH2 I g ρ a b ha hb s) =
            secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)) ∧ ‖T‖ ≤ K := by
  have bounds : ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) :=
    exists_arbitrary_cutoff_secondDerivative_le_H2 (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w
  obtain ⟨K,hK,hbound,_⟩ := bounds
  let f : PositiveSmoothL2 C g →ₗ[ℂ] Lp positiveSpinors 2 (volume : Measure EuStd) :=
    secondDerivativeL2Linear I c d χ.contMDiff hc hd v w
  let e := smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH2 I g ρ a b ha hb
  have hbnd (s : PositiveSmoothL2 C g) : ‖f s‖ ≤ K * ‖e s‖ := hbound s
  refine ⟨K,hK,f.extendOfNorm e,⟨?_,?_⟩,?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  · set_option backward.isDefEq.respectTransparency false in
    exact LinearMap.opNorm_extendOfNorm_le (f := f) (e := e) hdense hK hbnd
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T
      (by apply LinearMap.ext; intro s; exact hT.1 s)).symm

/-- Actual second-cutoff derivative on literal H2: first differentiate along v,
then along w, with the exact original Euclidean measure. -/
def positiveSecondDerivative :
    H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure EuStd) :=
  (exists_unique_positive_H2_cutoff_secondDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w).choose_spec.2.choose

@[simp] theorem positiveSecondDerivative_smooth (s : PositiveSmoothL2 C g) :
    positiveSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w
      (smoothEmbeddingH2 I g ρ a b ha hb s) =
        secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s) :=
  (exists_unique_positive_H2_cutoff_secondDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w).choose_spec.2.choose_spec.1.1 s

/-- Smooth agreement uniquely determines the completed map on the SAME H2. -/
theorem positiveSecondDerivative_unique
    (T : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure EuStd))
    (hT : ∀ s : PositiveSmoothL2 C g,
      T (smoothEmbeddingH2 I g ρ a b ha hb s) =
        secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)) :
    T = positiveSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH2 I g ρ a b ha hb)
    (isClosed_eq T.continuous
      (positiveSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w).continuous)
  intro s
  rw [hT,positiveSecondDerivative_smooth]

include q hm hq in
/-- Original smooth H2 density gives the unique bounded ordered second-cutoff map.
The uniform bound is produced from geometry, not supplied as a premise. -/
theorem exists_unique_negative_H2_cutoff_secondDerivative :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp negativeSpinors 2 (volume : Measure EuStd),
        (∀ s : NegativeSmoothL2 C g,
          T (smoothEmbeddingH2 I g ρ a b ha hb s) =
            secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)) ∧ ‖T‖ ≤ K := by
  have bounds : ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) :=
    exists_arbitrary_cutoff_secondDerivative_le_H2 (C := C) g q hm hq ρ a b ha hb c d χ hc hd v w
  obtain ⟨K,hK,_,hbound⟩ := bounds
  let f : NegativeSmoothL2 C g →ₗ[ℂ] Lp negativeSpinors 2 (volume : Measure EuStd) :=
    secondDerivativeL2Linear I c d χ.contMDiff hc hd v w
  let e := smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH2 I g ρ a b ha hb
  have hbnd (s : NegativeSmoothL2 C g) : ‖f s‖ ≤ K * ‖e s‖ := hbound s
  refine ⟨K,hK,f.extendOfNorm e,⟨?_,?_⟩,?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  · set_option backward.isDefEq.respectTransparency false in
    exact LinearMap.opNorm_extendOfNorm_le (f := f) (e := e) hdense hK hbnd
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T
      (by apply LinearMap.ext; intro s; exact hT.1 s)).symm

/-- Actual second-cutoff derivative on literal H2: first differentiate along v,
then along w, with the exact original Euclidean measure. -/
def negativeSecondDerivative :
    H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure EuStd) :=
  (exists_unique_negative_H2_cutoff_secondDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w).choose_spec.2.choose

@[simp] theorem negativeSecondDerivative_smooth (s : NegativeSmoothL2 C g) :
    negativeSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w
      (smoothEmbeddingH2 I g ρ a b ha hb s) =
        secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s) :=
  (exists_unique_negative_H2_cutoff_secondDerivative (C := C) g q hm hq ρ a b ha hb
    c d χ hc hd v w).choose_spec.2.choose_spec.1.1 s

/-- Smooth agreement uniquely determines the completed map on the SAME H2. -/
theorem negativeSecondDerivative_unique
    (T : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure EuStd))
    (hT : ∀ s : NegativeSmoothL2 C g,
      T (smoothEmbeddingH2 I g ρ a b ha hb s) =
        secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)) :
    T = negativeSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH2 I g ρ a b ha hb)
    (isClosed_eq T.continuous
      (negativeSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd v w).continuous)
  intro s
  rw [hT,negativeSecondDerivative_smooth]


/-- The outer coordinate derivative of the actual completed first derivative is
this ordered second derivative. ONE original smooth H2 sequence supplies both
Lp limits. The existing H1 first derivative may use any smooth compatible A. -/
theorem positiveSecondDerivative_hasWeakPartialDeriv
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
    (k : Fin (Module.finrank ℝ E4))
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    ∀ L : positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (positiveSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd
        v (EuclideanSpace.single k 1) u x))
      (fun x => L (H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd
        v (toH1 I g ρ a b ha hb u) x)) Set.univ := by
  have seq : ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => HermitianSectionH2.graphMap I g ρ a b ha hb (s n)) atTop (𝓝 u.val) :=
    HermitianSectionH2.exists_smooth_sequence (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb u
  obtain ⟨s,hs⟩ := seq
  have ht : Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n))
      atTop (𝓝 u) := tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume k
    (fun n => (derivativeCoordinates_contDiff I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v).of_le (by simp))
    (fun n => chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v)
    (fun n => secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v (EuclideanSpace.single k 1))
  · have h := ((H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd v).continuous.tendsto _).comp
      (((toH1 I g ρ a b ha hb).continuous.tendsto u).comp ht)
    have he (n : ℕ) :
        H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd v
          (toH1 I g ρ a b ha hb (smoothEmbeddingH2 I g ρ a b ha hb (s n))) =
        derivativeL2Linear I c d χ.contMDiff hc hd v
          (toSection I (riemannianVolumeMeasure I M g) (s n)) := by
      change H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd v
        (smoothEmbeddingH1 I g ρ a b ha hb (s n)) = _
      exact H1ChartDerivatives4.positiveDerivative_smooth A g q R ρ a b ha hb c d χ hc hd v (s n)
    simpa only [Function.comp_def,he,derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk] using h
  · have h := ((positiveSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd
      v (EuclideanSpace.single k 1)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def,positiveSecondDerivative_smooth,secondDerivativeL2Linear,
      LinearMap.coe_mk,AddHom.coe_mk] using h

/-- On every defining partition cutoff, the arbitrary-cutoff extension is
exactly the existing ordered H2 graph coordinate; no new jet carrier is used. -/
theorem positiveSecondDerivative_defining_coordinate
    (j : J) (i k : Fin (Module.finrank ℝ E4)) :
    positiveSecondDerivative (C := C) g q hm hq ρ a b ha hb
      (a j) (b j) ⟨ρ j,(ρ j).contMDiff⟩ (ha j) (hb j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) =
      secondJetCoordinate (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb j i k := by
  symm
  apply positiveSecondDerivative_unique
  intro s
  exact secondJetCoordinate_smoothEmbedding I g ρ a b ha hb s j i k

/-- The outer coordinate derivative of the actual completed first derivative is
this ordered second derivative. ONE original smooth H2 sequence supplies both
Lp limits. The existing H1 first derivative may use any smooth compatible A. -/
theorem negativeSecondDerivative_hasWeakPartialDeriv
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
    (k : Fin (Module.finrank ℝ E4))
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    ∀ L : negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (negativeSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd
        v (EuclideanSpace.single k 1) u x))
      (fun x => L (H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd
        v (toH1 I g ρ a b ha hb u) x)) Set.univ := by
  have seq : ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => HermitianSectionH2.graphMap I g ρ a b ha hb (s n)) atTop (𝓝 u.val) :=
    HermitianSectionH2.exists_smooth_sequence (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb u
  obtain ⟨s,hs⟩ := seq
  have ht : Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n))
      atTop (𝓝 u) := tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume k
    (fun n => (derivativeCoordinates_contDiff I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v).of_le (by simp))
    (fun n => chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v)
    (fun n => secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v (EuclideanSpace.single k 1))
  · have h := ((H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd v).continuous.tendsto _).comp
      (((toH1 I g ρ a b ha hb).continuous.tendsto u).comp ht)
    have he (n : ℕ) :
        H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd v
          (toH1 I g ρ a b ha hb (smoothEmbeddingH2 I g ρ a b ha hb (s n))) =
        derivativeL2Linear I c d χ.contMDiff hc hd v
          (toSection I (riemannianVolumeMeasure I M g) (s n)) := by
      change H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd v
        (smoothEmbeddingH1 I g ρ a b ha hb (s n)) = _
      exact H1ChartDerivatives4.negativeDerivative_smooth A g q R ρ a b ha hb c d χ hc hd v (s n)
    simpa only [Function.comp_def,he,derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk] using h
  · have h := ((negativeSecondDerivative g q hm hq ρ a b ha hb c d χ hc hd
      v (EuclideanSpace.single k 1)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def,negativeSecondDerivative_smooth,secondDerivativeL2Linear,
      LinearMap.coe_mk,AddHom.coe_mk] using h

/-- On every defining partition cutoff, the arbitrary-cutoff extension is
exactly the existing ordered H2 graph coordinate; no new jet carrier is used. -/
theorem negativeSecondDerivative_defining_coordinate
    (j : J) (i k : Fin (Module.finrank ℝ E4)) :
    negativeSecondDerivative (C := C) g q hm hq ρ a b ha hb
      (a j) (b j) ⟨ρ j,(ρ j).contMDiff⟩ (ha j) (hb j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) =
      secondJetCoordinate (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb j i k := by
  symm
  apply negativeSecondDerivative_unique
  intro s
  exact secondJetCoordinate_smoothEmbedding I g ρ a b ha hb s j i k

end IndexTheory.Index.Spin4.H2ChartDerivatives4
