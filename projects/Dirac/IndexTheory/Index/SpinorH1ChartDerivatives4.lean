import IndexTheory.Index.SpinorConnectionH1Equivalence4
import Mathlib.Analysis.Normed.Operator.Extend
import IndexTheory.Index.VectorWeakDerivative

/-! Actual arbitrary-cutoff derivatives on the ORIGINAL completed H1.
Uniform estimates are produced from the genuine connection-energy comparisons.
The resulting bounded maps agree with actual derivatives on original smooth
sections. Identification as weak derivatives is proved below from one original smooth approximating sequence. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H1ChartDerivatives4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ConnectionH1Comparison4 ConnectionH1ReverseComparison4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
  (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed arbitrary cutoff/direction has a uniform derivative bound in the
SAME old H1 norm; the bound is chosen before the original smooth section. -/
theorem exists_positive_arbitrary_cutoff_derivative_le_oldH1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖derivativeL2Linear I c d χ.contMDiff hc hd v
        (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
      K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  obtain ⟨B,hB,hderivative⟩ :=
    exists_positive_derivativeL2_le_energy A g q R c d χ hc hd v
  obtain ⟨E,hE,henergy,_⟩ :=
    exists_two_sided_connection_H1_bound A g q R ρ a b ha hb
  refine ⟨B * E,mul_nonneg hB hE,?_⟩
  intro s
  exact (hderivative s).trans
    ((mul_le_mul_of_nonneg_left (henergy s).2 hB).trans_eq (mul_assoc B E _).symm)

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed arbitrary cutoff/direction has a uniform derivative bound in the
SAME old H1 norm; the bound is chosen before the original smooth section. -/
theorem exists_negative_arbitrary_cutoff_derivative_le_oldH1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖derivativeL2Linear I c d χ.contMDiff hc hd v
        (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
      K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  obtain ⟨B,hB,hderivative⟩ :=
    exists_negative_derivativeL2_le_energy A g q R c d χ hc hd v
  obtain ⟨E,hE,_,henergy⟩ :=
    exists_two_sided_connection_H1_bound A g q R ρ a b ha hb
  refine ⟨B * E,mul_nonneg hB hE,?_⟩
  intro s
  exact (hderivative s).trans
    ((mul_le_mul_of_nonneg_left (henergy s).2 hB).trans_eq (mul_assoc B E _).symm)


include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Actual unique bounded arbitrary-cutoff derivative on the SAME original H1.
This is not yet identification as the weak derivative or higher regularity. -/
theorem exists_unique_positive_oldH1_cutoff_derivative :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp positiveSpinors 2 (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))),
        (∀ s : PositiveSmoothL2 C g,
          T (smoothEmbeddingH1 I g ρ a b ha hb s) =
            derivativeL2Linear I c d χ.contMDiff hc hd v
              (toSection I (riemannianVolumeMeasure I M g) s)) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,hbound⟩ :=
    exists_positive_arbitrary_cutoff_derivative_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  let f : PositiveSmoothL2 C g →ₗ[ℂ]
      Lp positiveSpinors 2 (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))) :=
    derivativeL2Linear I c d χ.contMDiff hc hd v
  let e := smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH1 I g ρ a b ha hb
  have hbnd (s : PositiveSmoothL2 C g) : ‖f s‖ ≤ K * ‖e s‖ := hbound s
  refine ⟨K,hK,f.extendOfNorm e,⟨?_,?_⟩,?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  · exact LinearMap.opNorm_extendOfNorm_le hdense hK hbnd
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T (by apply LinearMap.ext; intro s; exact hT.1 s)).symm

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Actual unique bounded arbitrary-cutoff derivative on the SAME original H1.
This is not yet identification as the weak derivative or higher regularity. -/
theorem exists_unique_negative_oldH1_cutoff_derivative :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp negativeSpinors 2 (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))),
        (∀ s : NegativeSmoothL2 C g,
          T (smoothEmbeddingH1 I g ρ a b ha hb s) =
            derivativeL2Linear I c d χ.contMDiff hc hd v
              (toSection I (riemannianVolumeMeasure I M g) s)) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,hbound⟩ :=
    exists_negative_arbitrary_cutoff_derivative_le_oldH1 A g q R ρ a b ha hb c d χ hc hd v
  let f : NegativeSmoothL2 C g →ₗ[ℂ]
      Lp negativeSpinors 2 (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))) :=
    derivativeL2Linear I c d χ.contMDiff hc hd v
  let e := smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH1 I g ρ a b ha hb
  have hbnd (s : NegativeSmoothL2 C g) : ‖f s‖ ≤ K * ‖e s‖ := hbound s
  refine ⟨K,hK,f.extendOfNorm e,⟨?_,?_⟩,?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  · exact LinearMap.opNorm_extendOfNorm_le hdense hK hbnd
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T (by apply LinearMap.ext; intro s; exact hT.1 s)).symm


/-- The actual bounded coordinate derivative on the fixed original H1. -/
def positiveDerivative :
    H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))) :=
  (exists_unique_positive_oldH1_cutoff_derivative A g q R ρ a b ha hb c d χ hc hd v).choose_spec.2.choose

@[simp] theorem positiveDerivative_smooth (s : PositiveSmoothL2 C g) :
    positiveDerivative A g q R ρ a b ha hb c d χ hc hd v
      (smoothEmbeddingH1 I g ρ a b ha hb s) =
        derivativeL2Linear I c d χ.contMDiff hc hd v
          (toSection I (riemannianVolumeMeasure I M g) s) :=
  (exists_unique_positive_oldH1_cutoff_derivative A g q R ρ a b ha hb c d χ hc hd v).choose_spec.2.choose_spec.1.1 s

/-- Original smooth density uniquely determines the same completed derivative. -/
theorem positiveDerivative_unique
    (T : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))))
    (hT : ∀ s : PositiveSmoothL2 C g,
      T (smoothEmbeddingH1 I g ρ a b ha hb s) =
        derivativeL2Linear I c d χ.contMDiff hc hd v
          (toSection I (riemannianVolumeMeasure I M g) s)) :
    T = positiveDerivative A g q R ρ a b ha hb c d χ hc hd v := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (isClosed_eq T.continuous
      (positiveDerivative A g q R ρ a b ha hb c d χ hc hd v).continuous)
  intro s
  rw [hT, positiveDerivative_smooth]

/-- The actual bounded coordinate derivative on the fixed original H1. -/
def negativeDerivative :
    H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))) :=
  (exists_unique_negative_oldH1_cutoff_derivative A g q R ρ a b ha hb c d χ hc hd v).choose_spec.2.choose

@[simp] theorem negativeDerivative_smooth (s : NegativeSmoothL2 C g) :
    negativeDerivative A g q R ρ a b ha hb c d χ hc hd v
      (smoothEmbeddingH1 I g ρ a b ha hb s) =
        derivativeL2Linear I c d χ.contMDiff hc hd v
          (toSection I (riemannianVolumeMeasure I M g) s) :=
  (exists_unique_negative_oldH1_cutoff_derivative A g q R ρ a b ha hb c d χ hc hd v).choose_spec.2.choose_spec.1.1 s

/-- Original smooth density uniquely determines the same completed derivative. -/
theorem negativeDerivative_unique
    (T : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))))
    (hT : ∀ s : NegativeSmoothL2 C g,
      T (smoothEmbeddingH1 I g ρ a b ha hb s) =
        derivativeL2Linear I c d χ.contMDiff hc hd v
          (toSection I (riemannianVolumeMeasure I M g) s)) :
    T = negativeDerivative A g q R ρ a b ha hb c d χ hc hd v := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (isClosed_eq T.continuous
      (negativeDerivative A g q R ρ a b ha hb c d χ hc hd v).continuous)
  intro s
  rw [hT, negativeDerivative_smooth]

/-- The named bounded derivative is an actual weak partial derivative of the
arbitrary-cutoff chartL2 image of the SAME original H1 section. Every real
functional is tested; values and derivatives use one original smooth sequence. -/
theorem positiveDerivative_hasWeakPartialDeriv
    (i : Fin (Module.finrank ℝ E4))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    ∀ L : positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (positiveDerivative A g q R ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single i 1) u x))
      (fun x => L (chartL2 I g c d χ.contMDiff hc hd
        (inclusion I g ρ a b ha hb u) x)) Set.univ := by
  obtain ⟨s, hs⟩ := exists_smooth_sequence I g ρ a b ha hb u
  have ht : Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n))
      atTop (𝓝 u) := tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume i
    (fun n => (chartCoordinates_contDiff I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n))).of_le (by simp))
    (fun n => chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)))
    (fun n => chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) (EuclideanSpace.single i 1))
  · have h := ((chartL2 I g c d χ.contMDiff hc hd).continuous.tendsto _).comp
      (((inclusion I g ρ a b ha hb).continuous.tendsto u).comp ht)
    simpa only [Function.comp_def, inclusion_smoothEmbedding, chartL2_smoothEmbedding,
      smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk] using h
  · have h := ((positiveDerivative A g q R ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def, positiveDerivative_smooth, derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- The named bounded derivative is an actual weak partial derivative of the
arbitrary-cutoff chartL2 image of the SAME original H1 section. Every real
functional is tested; values and derivatives use one original smooth sequence. -/
theorem negativeDerivative_hasWeakPartialDeriv
    (i : Fin (Module.finrank ℝ E4))
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    ∀ L : negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (negativeDerivative A g q R ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single i 1) u x))
      (fun x => L (chartL2 I g c d χ.contMDiff hc hd
        (inclusion I g ρ a b ha hb u) x)) Set.univ := by
  obtain ⟨s, hs⟩ := exists_smooth_sequence I g ρ a b ha hb u
  have ht : Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n))
      atTop (𝓝 u) := tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume i
    (fun n => (chartCoordinates_contDiff I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n))).of_le (by simp))
    (fun n => chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)))
    (fun n => chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (s n)) (EuclideanSpace.single i 1))
  · have h := ((chartL2 I g c d χ.contMDiff hc hd).continuous.tendsto _).comp
      (((inclusion I g ρ a b ha hb).continuous.tendsto u).comp ht)
    simpa only [Function.comp_def, inclusion_smoothEmbedding, chartL2_smoothEmbedding,
      smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk] using h
  · have h := ((negativeDerivative A g q R ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1)).continuous.tendsto u).comp ht
    simpa only [Function.comp_def, negativeDerivative_smooth, derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk] using h

end IndexTheory.Index.Spin4.H1ChartDerivatives4
