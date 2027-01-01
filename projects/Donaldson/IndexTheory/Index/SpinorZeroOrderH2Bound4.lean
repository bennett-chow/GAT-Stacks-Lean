import IndexTheory.Index.SecondMatrixProduct
import IndexTheory.Index.SpinorH2Dirac4
import IndexTheory.Index.SpinorSmoothH2Peetre4

/-! Fixed smooth zero-order multipliers on the literal minimal H2. -/
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.ZeroOrderH2
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] [SecondCountableTopology G]
  {V W : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
  [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℂ (W x)] [∀ x, NormedSpace ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I] [UnitaryAtlas G W]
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
  (hbV : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (hbW : ∀ j, tsupport (ρ j) ⊆ (trivializationAt G W (b j)).baseSet)


omit [SecondCountableTopology F] [SecondCountableTopology G]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
/-- A genuine smooth pointwise bundle map with fixed smooth compact local
matrices is bounded on literal H2. Every input defining derivative remains
present; no H2 bound or weak-jet realization is supplied. -/
theorem exists_smooth_map_H2_bound
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hT : ∀ s, ‖T s‖ ≤ K₀ * ‖s‖)
    (B : J → EuStd → F →L[ℝ] G)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hBc : ∀ j, HasCompactSupport (B j))
    (hcoord : ∀ s j, chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s)) =
      fun y => B j y (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
      ‖smoothEmbeddingH2 I g ρ a b ha hbW (T s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hbV s‖ := by
  classical
  obtain ⟨K₁,hK₁,h₁⟩ := ZeroOrderH1.exists_smooth_map_oldH1_bound
    I g ρ a b ha hbV hbW T hK₀ hT B hB hBc hcoord
  choose K hK hb using fun ji : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
    SecondMatrixProduct.exists_secondJet_bound (B ji.1) (hB ji.1) (hBc ji.1)
      (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
  have hc (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
      (ji : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) :
      ‖secondDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
        (ha ji.1) (hbW ji.1) (EuclideanSpace.single ji.2.1 1)
        (EuclideanSpace.single ji.2.2 1) (toSection I _ (T s))‖ ≤
      (4*K ji) * ‖smoothEmbeddingH2 I g ρ a b ha hbV s‖ := by
    rcases ji with ⟨j,i,k⟩
    let v : EuStd := EuclideanSpace.single i 1
    let w : EuStd := EuclideanSpace.single k 1
    let u := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
    have hu := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s)
    have huL := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s)
    have hvL := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s) v
    have hwL := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s) w
    have hvwL := secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s) v w
    have hout := secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) (toSection I _ (T s)) v w
    rw [hcoord s j] at hout
    have hh := SecondMatrixProduct.second_product_toLp_le (hB j) v w (hK (j,i,k))
      (hb (j,i,k)) hu huL hvL hwL hvwL hout
    have hdeq : (fun y => fderiv ℝ (fun z => fderiv ℝ (fun x => B j x (u x)) z v) y w) =
        (fun y => fderiv ℝ (fun z => fderiv ℝ
          (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s))) z v) y w) := by
      rw [hcoord s j]
    have hnorm : ‖hout.toLp _‖ =
        ‖secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) v w (toSection I _ (T s))‖ := by
      simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
      rw [hdeq]
    rw [hnorm] at hh
    have hN := H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hbV s
    have h₀ := (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,none)).trans hN
    have hv := (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,some i)).trans hN
    have hw := (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,some k)).trans hN
    have hvw := H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hbV s j i k
    change ‖secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) v w (toSection I _ (T s))‖ ≤ _
    change ‖secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) v w (toSection I _ (T s))‖ ≤
      K (j,i,k) * (‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) s‖ +
      ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) v (toSection I _ s)‖ +
      ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) w (toSection I _ s)‖ +
      ‖secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) v w (toSection I _ s)‖) at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add h₀ hv) hw) hvw) (hK (j,i,k))).trans_eq (by ring))
  refine ⟨K₁ + ∑ ji, 4*K ji,
    add_nonneg hK₁ (Finset.sum_nonneg fun ji _ => mul_nonneg (by norm_num) (hK ji)),?_⟩
  intro s
  have hrough := SmoothH2Assembly.smoothEmbeddingH2_norm_le_H1_add_secondJets I g ρ a b ha hbW (T s)
  have hfirst := (h₁ s).trans (mul_le_mul_of_nonneg_left
    (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hbV s) hK₁)
  exact hrough.trans ((add_le_add hfirst (Finset.sum_le_sum fun ji _ => hc s ji)).trans_eq
    (by rw [add_mul,Finset.sum_mul]))



private local instance sourceH2NormedSpace :
    NormedSpace ℂ (H2 (F := F) (V := V) I g ρ a b ha hbV) := by
  unfold H2 h2Submodule
  infer_instance
private local instance targetH2NormedSpace :
    NormedSpace ℂ (H2 (F := G) (V := W) I g ρ a b ha hbW) := by
  unfold H2 h2Submodule
  infer_instance

omit [SecondCountableTopology F] [SecondCountableTopology G]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
/-- Extend a genuinely proved smooth H2 bound uniquely. The map retains the
actual original L2 action and commutes with EVERY oldH1 extension having the
same smooth action, so choices of the prior bounded extension do not matter. -/
theorem exists_unique_completed_map [CompleteSpace G]
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (T₀ : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
      L2Space (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (hT₀ : ∀ s, T₀ (smoothEmbedding I _ s) = smoothEmbedding I _ (T s))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s, ‖smoothEmbeddingH2 I g ρ a b ha hbW (T s)‖ ≤
      K * ‖smoothEmbeddingH2 I g ρ a b ha hbV s‖) :
    ∃! T₂ : H2 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
        H2 (F := G) (V := W) I g ρ a b ha hbW,
      (∀ s, T₂ (smoothEmbeddingH2 I g ρ a b ha hbV s) =
        smoothEmbeddingH2 I g ρ a b ha hbW (T s)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
          HermitianSectionH1.H1 (F := G) (V := W) I g ρ a b ha hbW,
        (∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hbV s) =
          smoothEmbeddingH1 I g ρ a b ha hbW (T s)) →
        ∀ u, toH1 I g ρ a b ha hbW (T₂ u) = T₁ (toH1 I g ρ a b ha hbV u)) ∧
      (∀ u, HermitianSectionH2.inclusion I g ρ a b ha hbW (T₂ u) =
        T₀ (HermitianSectionH2.inclusion I g ρ a b ha hbV u)) ∧ ‖T₂‖ ≤ K := by
  let f := (smoothEmbeddingH2 I g ρ a b ha hbW).comp T
  let e := smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hbV
  have hdense : DenseRange e := denseRange_smoothEmbeddingH2 I g ρ a b ha hbV
  have hbnd : ∀ s, ‖f s‖ ≤ K * ‖e s‖ := hbound
  let T₂ := f.extendOfNorm e
  have hT₂ (s) : T₂ (e s) = f s := LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  refine ⟨T₂,⟨hT₂,?_,?_,?_⟩,?_⟩
  · intro T₁ hT₁ u
    apply isClosed_property hdense
      (isClosed_eq ((toH1 I g ρ a b ha hbW).continuous.comp T₂.continuous)
        (T₁.continuous.comp (toH1 I g ρ a b ha hbV).continuous))
    intro s
    change toH1 I g ρ a b ha hbW (T₂ (e s)) = T₁ (toH1 I g ρ a b ha hbV (e s))
    rw [hT₂]
    change toH1 I g ρ a b ha hbW (smoothEmbeddingH2 I g ρ a b ha hbW (T s)) = _
    rw [toH1_smoothEmbedding,toH1_smoothEmbedding,hT₁]
  · intro u
    apply isClosed_property hdense
      (isClosed_eq ((HermitianSectionH2.inclusion I g ρ a b ha hbW).continuous.comp T₂.continuous)
        (T₀.continuous.comp (HermitianSectionH2.inclusion I g ρ a b ha hbV).continuous))
    intro s
    change HermitianSectionH2.inclusion I g ρ a b ha hbW (T₂ (e s)) =
      T₀ (HermitianSectionH2.inclusion I g ρ a b ha hbV (e s))
    rw [hT₂]
    change HermitianSectionH2.inclusion I g ρ a b ha hbW (smoothEmbeddingH2 I g ρ a b ha hbW (T s)) = _
    rw [HermitianSectionH2.inclusion_smoothEmbedding,HermitianSectionH2.inclusion_smoothEmbedding,hT₀]
  · set_option backward.isDefEq.respectTransparency false in
    exact LinearMap.opNorm_extendOfNorm_le (f := f) (e := e) hdense hK hbnd
  · intro Q hQ
    apply ContinuousLinearMap.ext
    intro u
    apply isClosed_property hdense (isClosed_eq Q.continuous T₂.continuous)
    intro s
    exact (hQ.1 s).trans (hT₂ s).symm

end IndexTheory.Index.ZeroOrderH2
namespace IndexTheory.Index.Spin4.ZeroOrderH2Four
set_option backward.isDefEq.respectTransparency false
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH2
open ZeroOrderH1Four
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open VariationCompact4 VariationWeitzenbock4 WeakLocalization4 ChartCoefficients4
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
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (β : SmoothRealOneForm (I := I) (M := M))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

private local instance positiveH2NormedSpace :
    NormedSpace ℂ (H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance
private local instance negativeH2NormedSpace :
    NormedSpace ℂ (H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance

/-- Both actual smooth determinant-variation maps are bounded in the SAME
original H2 norms, uniformly before the sections. The geometry, compact
matrix extensions and product rule produce the constants. -/
theorem exists_uniform_variationSmooth_H2_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) := by
  have l2bound : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      (∀ s : PositiveSmoothL2 C g, ‖positiveVariationSmooth g q hm hq β s‖ ≤ K₀ * ‖s‖) ∧
      (∀ s : NegativeSmoothL2 C g, ‖negativeVariationSmooth g q hm hq β s‖ ≤ K₀ * ‖s‖) :=
    exists_uniform_variationSmooth_bound (C := C) g q hm hq β
  obtain ⟨K₀,hK₀,hp,hn⟩ := l2bound
  choose Bp hBp hBpc hBpcoord using fun j =>
    exists_positiveVariation_compactMatrix (C := C) g q hm hq β (a j) (b j) (ρ j) (ha j) (hb j)
  choose Bn hBn hBnc hBncoord using fun j =>
    exists_negativeVariation_compactMatrix (C := C) g q hm hq β (a j) (b j) (ρ j) (ha j) (hb j)
  have positiveBound : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    ZeroOrderH2.exists_smooth_map_H2_bound
    (F := positiveSpinors) (V := C.positiveCore.Fiber) (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb
    (positiveVariationSmooth g q hm hq β) hK₀ hp Bp hBp hBpc (fun s j => hBpcoord j s)
  obtain ⟨Kp,hKp,hpb⟩ := positiveBound
  have negativeBound : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    ZeroOrderH2.exists_smooth_map_H2_bound
    (F := negativeSpinors) (V := C.negativeCore.Fiber) (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb
    (negativeVariationSmooth g q hm hq β) hK₀ hn Bn hBn hBnc (fun s j => hBncoord j s)
  obtain ⟨Kn,hKn,hnb⟩ := negativeBound
  exact ⟨max Kp Kn,hKp.trans (le_max_left _ _),
    fun s => (hpb s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun s => (hnb s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

set_option maxHeartbeats 16000000 in
/-- In particular, the literal Clifford correction of a smooth scalar cutoff
is bounded on original H2, with the same cutoff normalization as weak localization. -/
theorem exists_uniform_cutoffSymbolSmooth_H2_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) := by
  have bound : ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb (positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb (negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) :=
    exists_uniform_variationSmooth_H2_bound (C := C) g q hm hq (cutoffDifferential hχ) ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := bound
  refine ⟨‖(-2 * Complex.I : ℂ)‖ * K,mul_nonneg (norm_nonneg _) hK,?_,?_⟩
  · intro s
    change ‖smoothEmbeddingH2 I g ρ a b ha hb
      ((-2 * Complex.I : ℂ) • positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤ _
    rw [map_smul,norm_smul]
    exact (mul_le_mul_of_nonneg_left (hp s) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  · intro s
    change ‖smoothEmbeddingH2 I g ρ a b ha hb
      ((-2 * Complex.I : ℂ) • negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤ _
    rw [map_smul,norm_smul]
    exact (mul_le_mul_of_nonneg_left (hn s) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm


open HermitianScalarMultiplier BundleDiracComposition4 WeakDirac4

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 16000000 in
private theorem positive_smoothMultiplier_H2_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower : ∃ P : ℝ, 0 ≤ P ∧
      (∀ s : PositiveSmoothL2 C g, ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ P *
        (‖positiveSmoothEmbedding C g s‖ + ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g, ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ P *
        (‖negativeSmoothEmbedding C g s‖ + ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    SmoothH2Peetre4.simultaneous_reference_smooth_H2_Peetre (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  obtain ⟨M₀,hM₀⟩ := (isCompact_range hχ.continuous.abs).bddAbove
  let B := max M₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hχB : ∀ x, |χ x| ≤ B := fun x => (hM₀ (mem_range_self x)).trans (le_max_left _ _)
  have scalarBound : ∃ S : ℝ, 0 ≤ S ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          S * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          S * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) :=
    ZeroOrderH1Four.exists_uniform_smoothMultiplier_oldH1_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨S,hS,hsp,hsn⟩ := scalarBound
  have cutoffBound : ∃ Kc : ℝ, 0 ≤ Kc ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          Kc * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          Kc * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) :=
    ZeroOrderH1Four.exists_uniform_cutoffSymbolSmooth_oldH1_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kc,hKc,hcp,hcn⟩ := cutoffBound
  have upperP : ∃ Dp : ℝ, 0 ≤ Dp ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ ≤
        Dp * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    SmoothH2DiracUpper4.exists_positive_smooth_H2_H1_bound (C := C) g q hm hq A R ρ a b ha hb
  have upperN : ∃ Dn : ℝ, 0 ≤ Dn ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ ≤
        Dn * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    SmoothH2DiracUpper4.exists_negative_smooth_H2_H1_bound (C := C) g q hm hq A R ρ a b ha hb
  obtain ⟨Dp,hDp,hDpbound⟩ := upperP
  obtain ⟨Dn,hDn,hDnbound⟩ := upperN
  let D := max Dp Dn
  have hD : 0 ≤ D := hDp.trans (le_max_left _ _)
  refine ⟨P * (B + S*D + Kc),mul_nonneg hP
    (add_nonneg (add_nonneg hB (mul_nonneg hS hD)) hKc),?_⟩
  intro s
  have hs1 := H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s
  have hs := (ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb s).trans hs1
  have hc := (hcp s).trans (mul_le_mul_of_nonneg_left hs1 hKc)
  have hd := (hDpbound s).trans (mul_le_mul_of_nonneg_right (le_max_left Dp Dn) (norm_nonneg _))
  have hms := (norm_smoothMultiplier_le I (riemannianVolumeMeasure I M g) hχ B hB hχB s).trans
    (mul_le_mul_of_nonneg_left hs hB)
  have hmd := (hsn (positiveTestOperator A g q hm R s)).trans (mul_le_mul_of_nonneg_left hd hS)
  have hmsL2 : ‖positiveSmoothEmbedding C g
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
      B * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
    rw [(positiveSmoothEmbedding C g).norm_map]
    exact hms
  have hcEq := congrArg (smoothEmbeddingH1 I g ρ a b ha hb)
    (positiveTestOperator_cutoff (C := C) g q hm hq hχ A R s)
  have hcut : ‖smoothEmbeddingH1 I g ρ a b ha hb
      (positiveTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))‖ ≤
      ‖smoothEmbeddingH1 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveTestOperator A g q hm R s))‖ +
      ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ := by
    exact (congrArg norm (hcEq.trans (map_add _ _ _))).trans_le (norm_add_le _ _)
  exact (hp (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)).trans
    ((mul_le_mul_of_nonneg_left
      (add_le_add hmsL2 (hcut.trans (add_le_add hmd hc))) hP).trans_eq
        (by dsimp only [D]; ring))

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 16000000 in
private theorem negative_smoothMultiplier_H2_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower : ∃ P : ℝ, 0 ≤ P ∧
      (∀ s : PositiveSmoothL2 C g, ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ P *
        (‖positiveSmoothEmbedding C g s‖ + ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g, ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ P *
        (‖negativeSmoothEmbedding C g s‖ + ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    SmoothH2Peetre4.simultaneous_reference_smooth_H2_Peetre (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  obtain ⟨M₀,hM₀⟩ := (isCompact_range hχ.continuous.abs).bddAbove
  let B := max M₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hχB : ∀ x, |χ x| ≤ B := fun x => (hM₀ (mem_range_self x)).trans (le_max_left _ _)
  have scalarBound : ∃ S : ℝ, 0 ≤ S ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          S * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          S * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) :=
    ZeroOrderH1Four.exists_uniform_smoothMultiplier_oldH1_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨S,hS,hsp,hsn⟩ := scalarBound
  have cutoffBound : ∃ Kc : ℝ, 0 ≤ Kc ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          Kc * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          Kc * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) :=
    ZeroOrderH1Four.exists_uniform_cutoffSymbolSmooth_oldH1_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kc,hKc,hcp,hcn⟩ := cutoffBound
  have upperP : ∃ Dp : ℝ, 0 ≤ Dp ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ ≤
        Dp * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    SmoothH2DiracUpper4.exists_positive_smooth_H2_H1_bound (C := C) g q hm hq A R ρ a b ha hb
  have upperN : ∃ Dn : ℝ, 0 ≤ Dn ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ ≤
        Dn * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    SmoothH2DiracUpper4.exists_negative_smooth_H2_H1_bound (C := C) g q hm hq A R ρ a b ha hb
  obtain ⟨Dp,hDp,hDpbound⟩ := upperP
  obtain ⟨Dn,hDn,hDnbound⟩ := upperN
  let D := max Dp Dn
  have hD : 0 ≤ D := hDp.trans (le_max_left _ _)
  refine ⟨P * (B + S*D + Kc),mul_nonneg hP
    (add_nonneg (add_nonneg hB (mul_nonneg hS hD)) hKc),?_⟩
  intro s
  have hs1 := H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s
  have hs := (ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb s).trans hs1
  have hc := (hcn s).trans (mul_le_mul_of_nonneg_left hs1 hKc)
  have hd := (hDnbound s).trans (mul_le_mul_of_nonneg_right (le_max_right Dp Dn) (norm_nonneg _))
  have hms := (norm_smoothMultiplier_le I (riemannianVolumeMeasure I M g) hχ B hB hχB s).trans
    (mul_le_mul_of_nonneg_left hs hB)
  have hmd := (hsp (negativeTestOperator A g q hm R s)).trans (mul_le_mul_of_nonneg_left hd hS)
  have hmsL2 : ‖negativeSmoothEmbedding C g
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
      B * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
    rw [(negativeSmoothEmbedding C g).norm_map]
    exact hms
  have hcEq := congrArg (smoothEmbeddingH1 I g ρ a b ha hb)
    (negativeTestOperator_cutoff (C := C) g q hm hq hχ A R s)
  have hcut : ‖smoothEmbeddingH1 I g ρ a b ha hb
      (negativeTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))‖ ≤
      ‖smoothEmbeddingH1 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeTestOperator A g q hm R s))‖ +
      ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ := by
    exact (congrArg norm (hcEq.trans (map_add _ _ _))).trans_le (norm_add_le _ _)
  exact (hn (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)).trans
    ((mul_le_mul_of_nonneg_left
      (add_le_add hmsL2 (hcut.trans (add_le_add hmd hc))) hP).trans_eq
        (by dsimp only [D]; ring))

include q hm hq in
set_option backward.isDefEq.respectTransparency true in
/-- Fixed real smooth scalar multiplication is bounded on literal H2. The
actual reference H2 Peetre estimate, true cutoff commutator and already proved
H1 multiplier/Dirac bounds produce the constant before all sections. -/
theorem exists_uniform_smoothMultiplier_H2_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) := by
  have positiveBound : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    positive_smoothMultiplier_H2_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kp,hKp,hp⟩ := positiveBound
  have negativeBound : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH2 I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    negative_smoothMultiplier_H2_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kn,hKn,hn⟩ := negativeBound
  exact ⟨max Kp Kn,hKp.trans (le_max_left _ _),
    fun s => (hp s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun s => (hn s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩


/-- Unique actual completed variation multiplier on SAME H2, with exact
oldH1 compatibility and the already constructed original L2 action. -/
theorem exists_unique_positiveVariationH2 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₂ :
        H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g, T₂ (smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothEmbeddingH2 I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
          HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) →
        ∀ u, toH1 I g ρ a b ha hb (T₂ u) = T₁ (toH1 I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH2.inclusion I g ρ a b ha hb (T₂ u) =
        positiveVariationL2 g q hm hq β (HermitianSectionH2.inclusion I g ρ a b ha hb u)) ∧ ‖T₂‖ ≤ K := by
  have bound := exists_uniform_variationSmooth_H2_bound (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,hp,_⟩ := bound
  exact ⟨K,hK,ZeroOrderH2.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber) (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveVariationSmooth g q hm hq β) (positiveVariationL2 g q hm hq β) (positiveVariationL2_smooth g q hm hq β) hK hp⟩

/-- Unique actual completed variation multiplier on SAME H2, with exact
oldH1 compatibility and the already constructed original L2 action. -/
theorem exists_unique_negativeVariationH2 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₂ :
        H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g, T₂ (smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothEmbeddingH2 I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
          HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) →
        ∀ u, toH1 I g ρ a b ha hb (T₂ u) = T₁ (toH1 I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH2.inclusion I g ρ a b ha hb (T₂ u) =
        negativeVariationL2 g q hm hq β (HermitianSectionH2.inclusion I g ρ a b ha hb u)) ∧ ‖T₂‖ ≤ K := by
  have bound := exists_uniform_variationSmooth_H2_bound (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,_,hp⟩ := bound
  exact ⟨K,hK,ZeroOrderH2.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber) (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeVariationSmooth g q hm hq β) (negativeVariationL2 g q hm hq β) (negativeVariationL2_smooth g q hm hq β) hK hp⟩

/-- Unique actual completed cutoffsymbol multiplier on SAME H2, with exact
oldH1 compatibility and the already constructed original L2 action. -/
theorem exists_unique_positiveCutoffSymbolH2 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₂ :
        H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g, T₂ (smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothEmbeddingH2 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
          HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, toH1 I g ρ a b ha hb (T₂ u) = T₁ (toH1 I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH2.inclusion I g ρ a b ha hb (T₂ u) =
        positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH2.inclusion I g ρ a b ha hb u)) ∧ ‖T₂‖ ≤ K := by
  have bound := exists_uniform_cutoffSymbolSmooth_H2_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,hp,_⟩ := bound
  exact ⟨K,hK,ZeroOrderH2.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber) (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveCutoffSymbolSmooth g q hm hq hχ) (positiveCutoffSymbolL2 g q hm hq hχ) (positiveCutoffSymbolL2_smooth g q hm hq hχ) hK hp⟩

/-- Unique actual completed cutoffsymbol multiplier on SAME H2, with exact
oldH1 compatibility and the already constructed original L2 action. -/
theorem exists_unique_negativeCutoffSymbolH2 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₂ :
        H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g, T₂ (smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothEmbeddingH2 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
          HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, toH1 I g ρ a b ha hb (T₂ u) = T₁ (toH1 I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH2.inclusion I g ρ a b ha hb (T₂ u) =
        negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH2.inclusion I g ρ a b ha hb u)) ∧ ‖T₂‖ ≤ K := by
  have bound := exists_uniform_cutoffSymbolSmooth_H2_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,_,hp⟩ := bound
  exact ⟨K,hK,ZeroOrderH2.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber) (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeCutoffSymbolSmooth g q hm hq hχ) (negativeCutoffSymbolL2 g q hm hq hχ) (negativeCutoffSymbolL2_smooth g q hm hq hχ) hK hp⟩

include q hm hq in

/-- Unique actual completed scalar multiplier on SAME H2, with exact
oldH1 compatibility and the already constructed original L2 action. -/
theorem exists_unique_positiveScalarH2 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₂ :
        H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g, T₂ (smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothEmbeddingH2 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
          HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, toH1 I g ρ a b ha hb (T₂ u) = T₁ (toH1 I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH2.inclusion I g ρ a b ha hb (T₂ u) =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH2.inclusion I g ρ a b ha hb u)) ∧ ‖T₂‖ ≤ K := by
  have bound := exists_uniform_smoothMultiplier_H2_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,hp,_⟩ := bound
  exact ⟨K,hK,ZeroOrderH2.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber) (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ) (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (multiplierL2_smooth I (riemannianVolumeMeasure I M g) hχ) hK hp⟩

include q hm hq in

/-- Unique actual completed scalar multiplier on SAME H2, with exact
oldH1 compatibility and the already constructed original L2 action. -/
theorem exists_unique_negativeScalarH2 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₂ :
        H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g, T₂ (smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothEmbeddingH2 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
          HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, toH1 I g ρ a b ha hb (T₂ u) = T₁ (toH1 I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH2.inclusion I g ρ a b ha hb (T₂ u) =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH2.inclusion I g ρ a b ha hb u)) ∧ ‖T₂‖ ≤ K := by
  have bound := exists_uniform_smoothMultiplier_H2_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,_,hp⟩ := bound
  exact ⟨K,hK,ZeroOrderH2.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber) (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ) (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (multiplierL2_smooth I (riemannianVolumeMeasure I M g) hχ) hK hp⟩

end IndexTheory.Index.Spin4.ZeroOrderH2Four
