import IndexTheory.Index.OrderedThirdMorrey
import IndexTheory.Index.HermitianSectionH3

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianH3DefiningSup
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH3 OrderedThirdMorrey
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

private theorem triple_sum_const_four {n : ℕ} (hn : n = 4) (c : ℝ) :
    (∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, c) = 64 * c := by
  subst n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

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

/-- Generic genuine ordered third cutoff coordinates control the pointwise chart norm. -/
theorem exists_cutoff_sup_le_third_jets (hd : Module.finrank ℝ E = 4)
    (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : ContMDiffSection I F ∞ V), ∀ x,
      ‖chartCoordinatesLinear I a b χ s x‖ ≤
        A * ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ‖thirdDerivativeL2Linear I a b hχ ha hb (dirs k) (dirs i) (dirs j) s‖ := by
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ
  have hk : IsCompact (tsupport χ) := (isClosed_tsupport _).isCompact
  have hK : IsCompact K := by
    have hh := (image_extChartAt_compact_subset_target_of_subset (I := I) hk ha).1
    simpa only [K, Set.image_image] using hh.image toEuclidean.continuous
  obtain ⟨A,hA,hAll⟩ := exists_uniform_sup_le_ordered_third_L2 hd K hK F
  refine ⟨A,hA,fun s => ?_⟩
  exact hAll (chartCoordinatesLinear I a b χ s)
    (chartCoordinates_contDiff I a b hχ ha hb s)
    (pushed_tsupport_subset I a hk ha (cutoffCoordinates_tsupport I b χ s))
    (fun i j k => thirdDerivativeCoordinates_memLp I a b hχ ha hb s (dirs k) (dirs i) (dirs j))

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
/-- Every literal defining third coordinate is a contraction of the ORIGINAL H3 norm. -/
theorem thirdJetCoordinate_norm_le (u : H3 (F := F) (V := V) I g ρ a b ha hb)
    (j : J) (i k l : Fin (Module.finrank ℝ E)) :
    ‖thirdJetCoordinate I g ρ a b ha hb j i k l u‖ ≤ ‖u‖ := by
  change ‖u.val.snd (j,i,k,l)‖ ≤ ‖u.val‖
  exact (PiLp.norm_apply_le _ _).trans (WithLp.norm_snd_le _ u.val)

set_option backward.isDefEq.respectTransparency true in
omit [SecondCountableTopology F] in
/-- A defining chart uses the literal graph-coordinate contraction, without any Dirac estimate. -/
theorem exists_defining_chart_sup_le_H3 (hd : Module.finrank ℝ E = 4) (j : J) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)), ∀ x,
        ‖chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection (F := F) (V := V) I _ s) x‖ ≤
          K * ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  have hex := exists_cutoff_sup_le_third_jets (F := F) (V := V) I hd (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j)
  let A : ℝ := hex.choose
  have hA : 0 ≤ A := hex.choose_spec.1
  have hbnd := hex.choose_spec.2
  refine ⟨A * 64, mul_nonneg hA (by norm_num), ?_⟩
  intro s x
  have hjet (i k l : Fin (Module.finrank ℝ E)) :
      ‖thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (dirs i) (dirs k) (dirs l) (toSection (F := F) (V := V) I _ s)‖ ≤
        ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ := by
    exact thirdJetCoordinate_norm_le (F := F) (V := V) I g ρ a b ha hb
      (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s) j i k l
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hjet l i k
  have hsum' : (∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E),
        ‖thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (dirs l) (dirs i) (dirs k) (toSection (F := F) (V := V) I _ s)‖) ≤
        64 * ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ := by
    exact hsum.trans_eq (triple_sum_const_four hd _)
  exact (hbnd (toSection (F := F) (V := V) I _ s) x).trans
    ((mul_le_mul_of_nonneg_left hsum' hA).trans_eq (mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency true in
include ha hb in
omit [FiniteDimensional ℝ F] [SecondCountableTopology F] [T2Space M]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] in
/-- Actual finite partition reconstruction gives a global fiber norm estimate.
The input is a family of bounds on the original defining cutoff charts. -/
theorem pointwise_norm_le_sum_chart_bounds
    (s : ContMDiffSection I F ∞ V) (K : J → ℝ) (hK : ∀ j, 0 ≤ K j)
    (N : ℝ) (hN : 0 ≤ N)
    (hbound : ∀ j y, ‖chartCoordinatesLinear (F := F) (V := V) I
      (a j) (b j) (ρ j) s y‖ ≤ K j * N) (x : M) :
    ‖s x‖ ≤ (∑ j, K j) * N := by
  have each (j : J) : ρ j x * ‖s x‖ ≤ K j * N := by
    by_cases hx : ρ j x = 0
    · rw [hx, zero_mul]
      exact mul_nonneg (hK j) hN
    · have hxsupp : x ∈ tsupport (ρ j) := subset_tsupport _ hx
      have hxs : x ∈ (extChartAt I (a j)).source := by
        simpa only [extChartAt_source] using ha j hxsupp
      have hyt : toEuclidean (extChartAt I (a j) x) ∈ chartTargetEuclid (I := I) (a j) :=
        ⟨extChartAt I (a j) x, (extChartAt I (a j)).map_source hxs, rfl⟩
      have hh := hbound j (toEuclidean (extChartAt I (a j) x))
      change ‖pushed I (a j) (cutoffCoordinates I (b j) (ρ j) s)
        (toEuclidean (extChartAt I (a j) x))‖ ≤ _ at hh
      rw [pushed_apply_of_mem I (a j) _ hyt,
        ContinuousLinearEquiv.symm_apply_apply, (extChartAt I (a j)).left_inv hxs] at hh
      simpa only [cutoffCoordinates, norm_smul, Real.norm_of_nonneg (ρ.nonneg j x),
        (trivializationAt F V (b j)).coe_linearMapAt_of_mem (R := ℂ) (hb j hxsupp),
        HermitianSectionLocalL2.norm_trivializationAt (b j) x (hb j hxsupp)] using hh
  have hsum : (∑ j, ρ j x) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  calc
    ‖s x‖ = (∑ j, ρ j x) * ‖s x‖ := by rw [hsum, one_mul]
    _ = ∑ j, ρ j x * ‖s x‖ := Finset.sum_mul _ _ _
    _ ≤ ∑ j, K j * N := Finset.sum_le_sum (fun j _ => each j)
    _ = (∑ j, K j) * N := (Finset.sum_mul _ _ _).symm

set_option backward.isDefEq.respectTransparency true in
omit [SecondCountableTopology F] in
/-- In real dimension four, the ORIGINAL H3 norm controls the actual global
pointwise fiber norm of every original smooth section. The constant precedes
the section. The proof uses defining third coordinates and finite partition
reconstruction, without a Dirac estimate or an arbitrary-cutoff reconstruction. -/
theorem exists_global_sup_le_H3 (hd : Module.finrank ℝ E = 4) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)), ∀ x,
        ‖toSection (F := F) (V := V) I _ s x‖ ≤
          K * ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  classical
  have hex (j : J) := exists_defining_chart_sup_le_H3 (F := F) (V := V)
    I g ρ a b ha hb hd j
  let K : J → ℝ := fun j => (hex j).choose
  have hK (j : J) : 0 ≤ K j := (hex j).choose_spec.1
  refine ⟨∑ j, K j, Finset.sum_nonneg (fun j _ => hK j), ?_⟩
  intro s x
  exact pointwise_norm_le_sum_chart_bounds (F := F) (V := V) I ρ a b ha hb
    (toSection (F := F) (V := V) I _ s) K hK
    ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ (norm_nonneg _)
    (fun j y => (hex j).choose_spec.2 s y) x

end IndexTheory.Index.HermitianH3DefiningSup
