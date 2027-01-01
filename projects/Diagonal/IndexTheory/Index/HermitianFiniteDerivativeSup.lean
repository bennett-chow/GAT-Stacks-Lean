import IndexTheory.Index.HermitianH3DefiningSup
import IndexTheory.Index.HermitianSectionH5
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianFiniteDerivativeSup
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 OrderedThirdMorrey
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

private theorem triple_sum_const_four {n : ℕ} (hn : n = 4) (c : ℝ) :
    (∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, c) = 64 * c := by
  subst n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

private theorem sum_const_four {n : ℕ} (hn : n = 4) (c : ℝ) :
    (∑ _i : Fin n, c) = 4 * c := by
  subst n
  simp

private theorem second_operator_apply {D Y : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : D → Y} (hf : ContDiff ℝ ∞ f) (v w x : D) :
    (fderiv ℝ (fderiv ℝ f) x w) v =
      fderiv ℝ (fun z => fderiv ℝ f z v) x w := by
  have hdu := (hf.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ f))
  exact (congrArg (fun A : D →L[ℝ] Y => A w)
    (((ContinuousLinearMap.apply ℝ Y v).hasFDerivAt.comp x
      (hdu.differentiable (by simp) x).hasFDerivAt).fderiv)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

local notation "dirs" => (fun i : Fin (Module.finrank ℝ E) => EuclideanSpace.single i (1 : ℝ))

variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)


omit [FiniteDimensional ℝ F] [SecondCountableTopology F] in
private theorem fourth_coordinate_norm_le
    (u : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb)
    (j : J) (v k l m : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH4.fourthJetCoordinate I g ρ a b ha hb j v k l m u‖ ≤ ‖u‖ := by
  change ‖u.val.snd (j,v,k,l,m)‖ ≤ ‖u.val‖
  exact (PiLp.norm_apply_le _ _).trans (WithLp.norm_snd_le _ u.val)

omit [FiniteDimensional ℝ F] [SecondCountableTopology F] in
private theorem fifth_coordinate_norm_le
    (u : HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb)
    (j : J) (v w k l m : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH5.fifthJetCoordinate I g ρ a b ha hb j v w k l m u‖ ≤ ‖u‖ := by
  change ‖u.val.snd (j,v,w,k,l,m)‖ ≤ ‖u.val‖
  exact (PiLp.norm_apply_le _ _).trans (WithLp.norm_snd_le _ u.val)

set_option backward.isDefEq.respectTransparency true in
omit [SecondCountableTopology F] in
/-- The ORIGINAL H4 graph norm bounds every first directional derivative of
an actual defining cutoff. One constant precedes the section and direction.
Only genuine ordered fourth graph coordinates enter the estimate. -/
theorem exists_defining_firstDerivative_sup_le_H4
    (hdim : Module.finrank ℝ E = 4) (j : J) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)),
      ∀ (v : Fin (Module.finrank ℝ E)) x,
        ‖HermitianSectionH1.derivativeCoordinatesLinear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (dirs v) (toSection (F := F) (V := V) I _ s) x‖ ≤
          K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport (ρ j)
  have hk : IsCompact (tsupport (ρ j)) := (isClosed_tsupport _).isCompact
  have hK : IsCompact K := by
    have hh := (image_extChartAt_compact_subset_target_of_subset (I := I) hk (ha j)).1
    simpa only [K,Set.image_image] using hh.image toEuclidean.continuous
  have morrey := exists_uniform_sup_le_ordered_third_L2 hdim K hK F
  let A : ℝ := morrey.choose
  have hA : 0 ≤ A := morrey.choose_spec.1
  have hAll := morrey.choose_spec.2
  refine ⟨A * 64,mul_nonneg hA (by norm_num),?_⟩
  intro s v x
  let f := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection (F := F) (V := V) I _ s)
  have hf := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
    (toSection (F := F) (V := V) I _ s)
  have hsupp : tsupport f ⊆ K :=
    pushed_tsupport_subset I (a j) hk (ha j) (cutoffCoordinates_tsupport I (b j) (ρ j) _)
  have hdf : ContDiff ℝ ∞ (fun y => fderiv ℝ f y (dirs v)) :=
    (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hm (i k l : Fin (Module.finrank ℝ E)) :=
    HermitianSectionH4.fourthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection (F := F) (V := V) I _ s) (dirs v) (dirs l) (dirs i) (dirs k)
  have hbound := hAll (fun y => fderiv ℝ f y (dirs v)) hdf
    ((tsupport_fderiv_apply_subset ℝ (dirs v)).trans hsupp) hm x
  have hjet (i k l : Fin (Module.finrank ℝ E)) : ‖(hm i k l).toLp _‖ ≤
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ :=
    fourth_coordinate_norm_le (F := F) (V := V) I g ρ a b ha hb
      (HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s) j v l i k
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hjet i k l
  have hsum' := hsum.trans_eq (triple_sum_const_four hdim _)
  exact hbound.trans ((mul_le_mul_of_nonneg_left hsum' hA).trans_eq (mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency true in
omit [SecondCountableTopology F] in
/-- The ORIGINAL H5 graph norm bounds every ordered second directional
coordinate of a defining cutoff. The same fixed support supplies one constant
before the section and both directions; no mixed-derivative commutation occurs. -/
theorem exists_defining_secondDerivative_sup_le_H5
    (hdim : Module.finrank ℝ E = 4) (j : J) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)),
      ∀ (v w : Fin (Module.finrank ℝ E)) x,
        ‖HermitianSectionH2.secondDerivativeCoordinatesLinear I (a j) (b j)
          (ρ j).contMDiff (ha j) (hb j) (dirs v) (dirs w)
          (toSection (F := F) (V := V) I _ s) x‖ ≤
          K * ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport (ρ j)
  have hk : IsCompact (tsupport (ρ j)) := (isClosed_tsupport _).isCompact
  have hK : IsCompact K := by
    have hh := (image_extChartAt_compact_subset_target_of_subset (I := I) hk (ha j)).1
    simpa only [K,Set.image_image] using hh.image toEuclidean.continuous
  have morrey := exists_uniform_sup_le_ordered_third_L2 hdim K hK F
  let A : ℝ := morrey.choose
  have hA : 0 ≤ A := morrey.choose_spec.1
  have hAll := morrey.choose_spec.2
  refine ⟨A * 64,mul_nonneg hA (by norm_num),?_⟩
  intro s v w x
  let f := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection (F := F) (V := V) I _ s)
  have hsupp : tsupport f ⊆ K :=
    pushed_tsupport_subset I (a j) hk (ha j) (cutoffCoordinates_tsupport I (b j) (ρ j) _)
  have hdf := HermitianSectionH3.secondDerivativeCoordinates_contDiff I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection (F := F) (V := V) I _ s) (dirs v) (dirs w)
  have hm (i k l : Fin (Module.finrank ℝ E)) :=
    HermitianSectionH5.fifthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection (F := F) (V := V) I _ s)
      (dirs v) (dirs w) (dirs l) (dirs i) (dirs k)
  have hbound := hAll (fun y => fderiv ℝ (fun z => fderiv ℝ f z (dirs v)) y (dirs w)) hdf
    ((tsupport_fderiv_apply_subset ℝ (dirs w)).trans
      ((tsupport_fderiv_apply_subset ℝ (dirs v)).trans hsupp)) hm x
  have hjet (i k l : Fin (Module.finrank ℝ E)) : ‖(hm i k l).toLp _‖ ≤
      ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ :=
    fifth_coordinate_norm_le (F := F) (V := V) I g ρ a b ha hb
      (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s) j v w l i k
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hjet i k l
  have hsum' := hsum.trans_eq (triple_sum_const_four hdim _)
  exact hbound.trans ((mul_le_mul_of_nonneg_left hsum' hA).trans_eq (mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency true in
omit [SecondCountableTopology F] in
/-- The full first real operator derivative, with its existing operator norm,
is bounded by the SAME original H4 norm. This finite assembly loses only a
factor four; it introduces no derivative permutation. -/
theorem exists_defining_firstOperator_sup_le_H4
    (hdim : Module.finrank ℝ E = 4) (j : J) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) x,
        ‖fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ρ j)
          (toSection (F := F) (V := V) I _ s)) x‖ ≤
          K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  have h := exists_defining_firstDerivative_sup_le_H4 (F := F) (V := V)
    I g ρ a b ha hb hdim j
  refine ⟨4 * h.choose,mul_nonneg (by norm_num) h.choose_spec.1,?_⟩
  intro s x
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h.choose_spec.2 s v x
  exact (EuclideanSobolevFour.norm_le_sum_coordinate _).trans
    ((hsum.trans_eq (sum_const_four hdim _)).trans_eq (mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency true in
omit [SecondCountableTopology F] in
/-- The full ordered second real operator derivative is bounded by the SAME
original H5 norm. Evaluation is transported through a fixed continuous linear
map; weak mixed derivatives are never commuted. -/
theorem exists_defining_secondOperator_sup_le_H5
    (hdim : Module.finrank ℝ E = 4) (j : J) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) x,
        ‖fderiv ℝ (fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ρ j)
          (toSection (F := F) (V := V) I _ s))) x‖ ≤
          K * ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  have h := exists_defining_secondDerivative_sup_le_H5 (F := F) (V := V)
    I g ρ a b ha hb hdim j
  refine ⟨4 * (4 * h.choose),mul_nonneg (by norm_num)
    (mul_nonneg (by norm_num) h.choose_spec.1),?_⟩
  intro s x
  let f := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection (F := F) (V := V) I _ s)
  have hf := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
    (toSection (F := F) (V := V) I _ s)
  have hcoord (w v : Fin (Module.finrank ℝ E)) :
      ‖fderiv ℝ (fderiv ℝ f) x (dirs w) (dirs v)‖ ≤
        h.choose * ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ :=
    (congrArg norm (second_operator_apply hf (dirs v) (dirs w) x)).le.trans
      (h.choose_spec.2 s v w x)
  have hfirst (w : Fin (Module.finrank ℝ E)) :
      ‖fderiv ℝ (fderiv ℝ f) x (dirs w)‖ ≤
        (4 * h.choose) * ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ :=
    (EuclideanSobolevFour.norm_le_sum_coordinate _).trans
      (((Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hcoord w v).trans_eq
        (sum_const_four hdim _)).trans_eq (mul_assoc _ _ _).symm)
  exact (EuclideanSobolevFour.norm_le_sum_coordinate _).trans
    (((Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hfirst w).trans_eq
      (sum_const_four hdim _)).trans_eq (mul_assoc _ _ _).symm)

end IndexTheory.Index.HermitianFiniteDerivativeSup
#lint- only unusedArguments simpNF synTaut
