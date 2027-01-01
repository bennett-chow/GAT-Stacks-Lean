import IndexTheory.Index.SpinorDiracH1Bound4
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import IndexTheory.Index.SpinorH1ChartDerivatives4
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Operator.Extend


/-! The actual finite-dimensional vector-valued four-dimensional Sobolev
inequality, with the derivative controlled by its genuine coordinate partials. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.EuclideanSobolevFour
open MeasureTheory
open scoped ContDiff ENNReal NNReal

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "dirs" => (fun i : Fin n => EuclideanSpace.single i (1 : ℝ))

/-- The full operator norm is bounded by the sum of its actual coordinate values. -/
theorem norm_le_sum_coordinate (L : E →L[ℝ] F) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (dirs i)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  exact (Spin4.DiracChartEstimate4.norm_apply_le_norm_mul_sum_coordinate L v).trans_eq
    (mul_comm _ _)

/-- A single genuine Sobolev constant controls all compact smooth vector functions.
Both L4 membership and all coordinate L2 derivative memberships are produced. -/
theorem exists_uniform_L4_le_coordinate_L2 [FiniteDimensional ℝ F] (hn : n = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∃ hu4 : MemLp u 4 volume,
      ∃ hd2 : ∀ i : Fin n, MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume,
        ‖hu4.toLp u‖ ≤ C * ∑ i : Fin n, ‖(hd2 i).toLp _‖ := by
  classical
  let C : ℝ≥0 := SNormLESNormFDerivOfEqConst F (volume : Measure E) 2
  refine ⟨C,C.coe_nonneg,?_⟩
  intro u hu hc
  have hu4 : MemLp u 4 volume := hu.continuous.memLp_of_hasCompactSupport hc
  have hd2 : MemLp (fderiv ℝ u) 2 volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hdi (i : Fin n) : MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (dirs i))
  have hdim : Module.finrank ℝ E = 4 := by simpa using hn
  have hGNS := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E)
    (hu.of_le (by simp) : ContDiff ℝ 1 u) hc
    (p := (2 : ℝ≥0)) (p' := (4 : ℝ≥0)) (by norm_num)
    (by rw [hdim]; norm_num) (by rw [hdim]; norm_num)
  have hreal : ‖hu4.toLp u‖ ≤ (C : ℝ) * ‖hd2.toLp (fderiv ℝ u)‖ := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) hd2.ne) hGNS
    simpa [Lp.norm_toLp, ENNReal.toReal_mul, C] using h
  have hcoord : ‖hd2.toLp (fderiv ℝ u)‖ ≤ ∑ i : Fin n, ‖(hdi i).toLp _‖ := by
    have hzero : MemLp (fun _ : E => (0 : F)) 2 volume := MemLp.zero
    have h := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum
      (B := 1) (by norm_num) hd2 hzero hdi (fun x => by
        simpa only [norm_zero, zero_add, one_mul] using norm_le_sum_coordinate (fderiv ℝ u x))
    simpa [Lp.norm_toLp] using h
  exact ⟨hu4,hdi,hreal.trans (mul_le_mul_of_nonneg_left hcoord C.coe_nonneg)⟩

end IndexTheory.Index.EuclideanSobolevFour


/-! Ordinary L4 coordinates of original smooth sections and their completion.
The L4 representative is compared with the existing chartL2 using one original
smooth sequence and uniqueness of convergence in measure, never an identification
between the two Lp carriers. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionChartL4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open scoped Manifold ContDiff Topology ENNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F] in
/-- The literal smooth cutoff coordinates have an ordinary full-volume L4 class. -/
theorem chartCoordinates_memLp_four (c d : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
    (s : ContMDiffSection I F ∞ V) :
    MemLp (chartCoordinatesLinear I c d χ s) 4 volume :=
  (chartCoordinates_contDiff I c d hχ hc hd s).continuous.memLp_of_hasCompactSupport
    (chartCoordinates_hasCompactSupport I c d hc s)

/-- Actual cutoff coordinates, with ordinary Euclidean L4 as target. This is
complex linear on the original smooth-section carrier. -/
def smoothChartL4 (g : SmoothRiemannianMetric I M)
    (a b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] Lp F 4 (volume : Measure EuStd) where
  toFun s := (chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ s)).toLp
    (chartCoordinatesLinear I a b ρ (toSection I _ s))
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ (s + t))).coeFn_toLp,
      (chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ s)).coeFn_toLp,
      (chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ t)).coeFn_toLp,
      Lp.coeFn_add
        ((chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ s)).toLp _)
        ((chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ t)).toLp _)]
      with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((chartCoordinatesLinear I a b ρ).map_add (toSection I _ s) (toSection I _ t)) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ (z • s))).coeFn_toLp,
      (chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ s)).coeFn_toLp,
      Lp.coeFn_smul z ((chartCoordinates_memLp_four I a b hρ hρa hρb (toSection I _ s)).toLp _)]
      with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((chartCoordinatesLinear I a b ρ).map_smul z (toSection I _ s)) y

omit [UnitaryAtlas F V] [SecondCountableTopology F] in
/-- Both ordinary Lp classes represent the SAME actual smooth chart coordinates. -/
theorem smoothChartL4_ae_smoothChartL2 (g : SmoothRiemannianMetric I M)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    (smoothChartL4 I g c d hχ hc hd s : EuStd → F) =ᵐ[volume]
      (smoothChartL2 I g c d hχ hc hd s : EuStd → F) :=
  (chartCoordinates_memLp_four I c d hχ hc hd (toSection I _ s)).coeFn_toLp.trans
    (chartCoordinates_memLp I c d hχ hc hd (toSection I _ s)).coeFn_toLp.symm

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hc : tsupport χ ⊆ (chartAt H c).source)
  (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)

/-- A proved smooth estimate extends uniquely to ORIGINAL H1. One original
smooth sequence identifies its L4 representative with the SAME existing
chartL2 of the old inclusion; the Lp carriers themselves remain distinct. -/
theorem exists_unique_completed_chartL4_of_bound [CompleteSpace F]
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ‖smoothChartL4 I g c d hχ hc hd s‖ ≤ K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) :
    ∃! T : H1 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
        Lp F 4 (volume : Measure EuStd),
      (∀ s, T (smoothEmbeddingH1 I g ρ a b ha hb s) = smoothChartL4 I g c d hχ hc hd s) ∧
      (∀ u, (T u : EuStd → F) =ᵐ[volume]
        (chartL2 I g c d hχ hc hd (inclusion I g ρ a b ha hb u) : EuStd → F)) ∧
      ‖T‖ ≤ K := by
  let f := smoothChartL4 I g c d hχ hc hd
  let e := smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH1 I g ρ a b ha hb
  have hbnd : ∀ s, ‖f s‖ ≤ K * ‖e s‖ := hbound
  let T := f.extendOfNorm e
  have hT (s) : T (e s) = f s := LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  refine ⟨T,⟨hT,?_,LinearMap.opNorm_extendOfNorm_le hdense hK hbnd⟩,?_⟩
  · intro u
    obtain ⟨s,hs⟩ := exists_smooth_sequence I g ρ a b ha hb u
    have ht : Tendsto (fun n => e (s n)) atTop (𝓝 u) := tendsto_subtype_rng.mpr hs
    have hfour := tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto u).comp ht)
    have htwo := tendstoInMeasure_of_tendsto_Lp
      (((chartL2 I g c d hχ hc hd).continuous.tendsto _).comp
        (((inclusion I g ρ a b ha hb).continuous.tendsto u).comp ht))
    have hsame (n : ℕ) : (T (e (s n)) : EuStd → F) =ᵐ[volume]
        (chartL2 I g c d hχ hc hd (inclusion I g ρ a b ha hb (e (s n))) : EuStd → F) := by
      rw [hT]
      change (smoothChartL4 I g c d hχ hc hd (s n) : EuStd → F) =ᵐ[volume] _
      rw [inclusion_smoothEmbedding,chartL2_smoothEmbedding]
      exact smoothChartL4_ae_smoothChartL2 I g c d hχ hc hd (s n)
    exact tendstoInMeasure_ae_unique (hfour.congr_left hsame) htwo
  · intro Q hQ
    exact (LinearMap.extendOfNorm_unique hdense K hbnd Q
      (by apply LinearMap.ext; intro s; exact hQ.1 s)).symm

end IndexTheory.Index.HermitianSectionChartL4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ChartL4Four
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionChartL4 WeakDirac4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include A q R in
/-- A genuine four-dimensional chart Sobolev estimate on ORIGINAL positive H1.
The coordinate derivatives, Sobolev constant, and bound are produced internally. -/
theorem exists_positive_smooth_chartL4_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothChartL4 I g c d χ.contMDiff hc hd s‖ ≤
        K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  classical
  have hGNS := EuclideanSobolevFour.exists_uniform_L4_le_coordinate_L2
    (n := Module.finrank ℝ E4) (F := positiveSpinors) (by simp)
  rcases hGNS with ⟨B,hB,hSob⟩
  have hDInfo (i : Fin (Module.finrank ℝ E4)) :=
    H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd (dirs i)
  choose D hD hDer using hDInfo
  refine ⟨B * ∑ i, D i,mul_nonneg hB (Finset.sum_nonneg fun i _ => hD i),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let u : EuStd → positiveSpinors := chartCoordinatesLinear I c d χ (toSection I μ s)
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ s)
  have huc := chartCoordinates_hasCompactSupport I c d hc (toSection I μ s)
  have hS := hSob u hu huc
  rcases hS with ⟨hu4,hd2,hineq⟩
  have hj (i : Fin (Module.finrank ℝ E4)) :
      ‖(hd2 i).toLp _‖ ≤ D i * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := hDer i s
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i)
  have hscalar (x : ℝ) : B * (∑ i, D i * x) = (B * ∑ i, D i) * x := by
    rw [← Finset.sum_mul, mul_assoc]
  exact hineq.trans ((mul_le_mul_of_nonneg_left hsum hB).trans_eq (hscalar _))

include A q R in
/-- The actual positive original-H1 chart map into ordinary L4. Its representative
agrees AE with the existing ordinary chartL2 of the SAME old inclusion. -/
theorem exists_unique_positive_chartL4 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ] Lp positiveSpinors 4 (volume : Measure EuStd),
      (∀ s : PositiveSmoothL2 C g,
        T (smoothEmbeddingH1 I g ρ a b ha hb s) = smoothChartL4 I g c d χ.contMDiff hc hd s) ∧
      (∀ u, (T u : EuStd → positiveSpinors) =ᵐ[volume]
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) : EuStd → positiveSpinors)) ∧
      ‖T‖ ≤ K := by
  have hB := exists_positive_smooth_chartL4_bound A g q R ρ a b ha hb c d χ hc hd
  rcases hB with ⟨K,hK,hbound⟩
  exact ⟨K,hK,exists_unique_completed_chartL4_of_bound I g ρ a b ha hb c d χ.contMDiff hc hd hK hbound⟩


include A q R in
/-- A genuine four-dimensional chart Sobolev estimate on ORIGINAL negative H1.
The coordinate derivatives, Sobolev constant, and bound are produced internally. -/
theorem exists_negative_smooth_chartL4_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothChartL4 I g c d χ.contMDiff hc hd s‖ ≤
        K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  classical
  have hGNS := EuclideanSobolevFour.exists_uniform_L4_le_coordinate_L2
    (n := Module.finrank ℝ E4) (F := negativeSpinors) (by simp)
  rcases hGNS with ⟨B,hB,hSob⟩
  have hDInfo (i : Fin (Module.finrank ℝ E4)) :=
    H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd (dirs i)
  choose D hD hDer using hDInfo
  refine ⟨B * ∑ i, D i,mul_nonneg hB (Finset.sum_nonneg fun i _ => hD i),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let u : EuStd → negativeSpinors := chartCoordinatesLinear I c d χ (toSection I μ s)
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ s)
  have huc := chartCoordinates_hasCompactSupport I c d hc (toSection I μ s)
  have hS := hSob u hu huc
  rcases hS with ⟨hu4,hd2,hineq⟩
  have hj (i : Fin (Module.finrank ℝ E4)) :
      ‖(hd2 i).toLp _‖ ≤ D i * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := hDer i s
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i)
  have hscalar (x : ℝ) : B * (∑ i, D i * x) = (B * ∑ i, D i) * x := by
    rw [← Finset.sum_mul, mul_assoc]
  exact hineq.trans ((mul_le_mul_of_nonneg_left hsum hB).trans_eq (hscalar _))

include A q R in
/-- The actual negative original-H1 chart map into ordinary L4. Its representative
agrees AE with the existing ordinary chartL2 of the SAME old inclusion. -/
theorem exists_unique_negative_chartL4 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ] Lp negativeSpinors 4 (volume : Measure EuStd),
      (∀ s : NegativeSmoothL2 C g,
        T (smoothEmbeddingH1 I g ρ a b ha hb s) = smoothChartL4 I g c d χ.contMDiff hc hd s) ∧
      (∀ u, (T u : EuStd → negativeSpinors) =ᵐ[volume]
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) : EuStd → negativeSpinors)) ∧
      ‖T‖ ≤ K := by
  have hB := exists_negative_smooth_chartL4_bound A g q R ρ a b ha hb c d χ hc hd
  rcases hB with ⟨K,hK,hbound⟩
  exact ⟨K,hK,exists_unique_completed_chartL4_of_bound I g ρ a b ha hb c d χ.contMDiff hc hd hK hbound⟩

end IndexTheory.Index.Spin4.ChartL4Four
