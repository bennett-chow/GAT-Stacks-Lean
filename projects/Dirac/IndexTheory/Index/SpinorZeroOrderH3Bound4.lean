import IndexTheory.Index.ThirdMatrixProduct
import IndexTheory.Index.SpinorH3ChartDerivatives4
import IndexTheory.Index.SpinorZeroOrderH2Bound4
import IndexTheory.Index.SmoothH3Assembly
import IndexTheory.Index.SpinorH3UpperRealization4
import IndexTheory.Index.SpinorSmoothH3Peetre4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.ZeroOrderH3
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH3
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
private theorem ordered_coordinate_norm_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l : Fin (Module.finrank ℝ E))
    (hj : ∀ r, MemLp (ThirdMatrixProduct.orderedJets (EuclideanSpace.single i 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
      (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) r) 2 volume)
    (r : Fin 8) :
    ‖(hj r).toLp _‖ ≤ ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
  have h₂ := toH2_norm_le (F := F) (V := V) I g ρ a b ha hbV
    (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s)
  have h₁ := (H2JetNorm.smooth_oldH1_le_H2 (F := F) (V := V) I g ρ a b ha hbV s).trans h₂
  have h₀ := (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,none)).trans h₁
  have hf (r : Fin (Module.finrank ℝ E)) :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,some r)).trans h₁
  have hs (r t : Fin (Module.finrank ℝ E)) :=
    (H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hbV s j r t).trans h₂
  have ht : ‖thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
      (toSection I _ s)‖ ≤ ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
    change ‖(HermitianSectionH3.graphMap I g ρ a b ha hbV s).snd (j,i,k,l)‖ ≤ ‖HermitianSectionH3.graphMap I g ρ a b ha hbV s‖
    exact (PiLp.norm_apply_le _ (j,i,k,l)).trans (WithLp.norm_snd_le _ _)
  fin_cases r
  · exact h₀
  · exact hf i
  · exact hf k
  · exact hf l
  · exact hs i k
  · exact hs i l
  · exact hs k l
  · exact ht

private theorem sum_eight_le {f : Fin 8 → ℝ} {x : ℝ} (h : ∀ i, f i ≤ x) :
    (∑ i, f i) ≤ 8*x := by
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

private theorem finite_bound_assembly {ι : Type*} [Fintype ι] (B : ℝ) (K : ι → ℝ) (x : ℝ) :
    B*x + (∑ i, (8*K i)*x) = (B+∑ i,8*K i)*x := by
  rw [add_mul,Finset.sum_mul]

omit [SecondCountableTopology F] [SecondCountableTopology G]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
/-- A genuine fixed smooth bundle map with actual compact smooth coordinate
matrices is bounded on the original H3. All eight ordered input jets are
controlled by the literal defining graph norm, with one constant before s. -/
theorem exists_smooth_map_H3_bound
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hT : ∀ s, ‖T s‖ ≤ K₀ * ‖s‖)
    (B : J → EuStd → F →L[ℝ] G)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hBc : ∀ j, HasCompactSupport (B j))
    (hcoord : ∀ s j, chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s)) =
      fun y => B j y (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
      ‖smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
        K * ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
  classical
  have hbase := ZeroOrderH2.exists_smooth_map_H2_bound
    I g ρ a b ha hbV hbW T hK₀ hT B hB hBc hcoord
  obtain ⟨K₂,hK₂,h₂⟩ := hbase
  choose K hK hKB using fun ji : J × (Fin (Module.finrank ℝ E) ×
      (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) =>
    ThirdMatrixProduct.exists_thirdJet_bound (B ji.1) (hB ji.1) (hBc ji.1)
      (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
      (EuclideanSpace.single ji.2.2.2 1)
  have hc (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
      (ji : J × (Fin (Module.finrank ℝ E) ×
        (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) :
      ‖thirdDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
        (ha ji.1) (hbW ji.1) (EuclideanSpace.single ji.2.1 1)
        (EuclideanSpace.single ji.2.2.1 1) (EuclideanSpace.single ji.2.2.2 1)
        (toSection I _ (T s))‖ ≤
      (8*K ji)*‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
    rcases ji with ⟨j,i,k,l⟩
    let v : EuStd := EuclideanSpace.single i 1
    let w : EuStd := EuclideanSpace.single k 1
    let t : EuStd := EuclideanSpace.single l 1
    let u := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
    have hu := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s)
    have huc := chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ s)
    have hj (r : Fin 8) : MemLp (ThirdMatrixProduct.orderedJets v w t u r) 2 volume :=
      ThirdMatrixProduct.orderedJets_memLp hu huc v w t r
    have hout := thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j)
      (toSection I _ (T s)) v w t
    rw [hcoord s j] at hout
    have hh := ThirdMatrixProduct.third_product_toLp_le (hB j) v w t (hK (j,i,k,l))
      (hKB (j,i,k,l)) hu hj hout
    have hdeq : (fun y => fderiv ℝ (fun z => fderiv ℝ (fun x =>
        fderiv ℝ (fun y => B j y (u y)) x v) z w) y t) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ (fun x =>
        fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s))) x v) z w) y t) := by
      rw [hcoord s j]
    have hnorm : ‖hout.toLp _‖ =
        ‖thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) v w t (toSection I _ (T s))‖ := by
      simp only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
      rw [hdeq]
    have hnorms (r : Fin 8) : ‖(hj r).toLp _‖ ≤
        ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s‖ :=
      ordered_coordinate_norm_le_H3 I g ρ a b ha hbV s j i k l hj r
    have hsum := sum_eight_le hnorms
    have he (a x : ℝ) : a*(8*x) = (8*a)*x := by ring
    exact (hnorm.symm.trans_le hh).trans
      ((mul_le_mul_of_nonneg_left hsum (hK (j,i,k,l))).trans_eq (he _ _))
  refine ⟨K₂+∑ ji,8*K ji,
    add_nonneg hK₂ (Finset.sum_nonneg fun ji _ => mul_nonneg (by norm_num) (hK ji)),?_⟩
  intro s
  have hr := SmoothH3Assembly.smoothEmbeddingH3_norm_le_H2_add_thirdJets I g ρ a b ha hbW (T s)
  have hn := toH2_norm_le (F := F) (V := V) I g ρ a b ha hbV
    (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s)
  have hlow := (h₂ s).trans (mul_le_mul_of_nonneg_left hn hK₂)
  exact hr.trans ((add_le_add hlow (Finset.sum_le_sum fun ji _ => hc s ji)).trans_eq
    (finite_bound_assembly K₂ K _))

end IndexTheory.Index.ZeroOrderH3

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ZeroOrderH3
open Bundle MeasureTheory Filter Set
open HermitianSectionL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

private theorem dense_extension
    {S X Y : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (e : S →ₗ[ℂ] X) (f : S →ₗ[ℂ] Y) (hdense : DenseRange e)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ s, ‖f s‖ ≤ K * ‖e s‖) :
    ∃! D : X →L[ℂ] Y, (∀ s, D (e s) = f s) ∧ ‖D‖ ≤ K := by
  let D := f.extendOfNorm e
  have hD (s) : D (e s) = f s := LinearMap.extendOfNorm_eq hdense ⟨K, hbound⟩ s
  refine ⟨D, ⟨hD, LinearMap.opNorm_extendOfNorm_le hdense hK hbound⟩, ?_⟩
  intro Q hQ
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property hdense (isClosed_eq Q.continuous D.continuous)
  intro s
  exact (hQ.1 s).trans (hD s).symm

private theorem dense_diagram
    {S X Y Z : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : S →ₗ[ℂ] X) (f : S →ₗ[ℂ] Y) (hdense : DenseRange e)
    (D : X →L[ℂ] Y) (hD : ∀ s, D (e s) = f s)
    (J : Y →L[ℂ] Z) (Q : X →L[ℂ] Z)
    (hcomm : ∀ s, J (f s) = Q (e s)) : ∀ u, J (D u) = Q u := by
  intro u
  apply isClosed_property hdense
    (isClosed_eq (J.continuous.comp D.continuous) Q.continuous)
  intro s
  exact (congrArg J (hD s)).trans (hcomm s)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
  {V W : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
  [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℂ (W x)] [∀ x, Module ℝ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I] [UnitaryAtlas G W]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance completionVolumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance completionVolumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hbV : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (hbW : ∀ j, tsupport (ρ j) ⊆ (trivializationAt G W (b j)).baseSet)

/-- Extend a proved smooth H3 bound on the original bundle carriers. Every
matching bounded H2 or H1 extension commutes with this unique extension, and
the original L2 operator is retained by the literal H3 inclusion. -/
theorem exists_unique_completed_map [CompleteSpace G]
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (T₀ : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
      L2Space (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (hT₀ : ∀ s, T₀ (smoothEmbedding (F := F) (V := V) I
        (riemannianVolumeMeasure I M g) s) =
      smoothEmbedding (F := G) (V := W) I (riemannianVolumeMeasure I M g) (T s))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
        K * ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s‖) :
    ∃! T₃ : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
        HermitianSectionH3.H3 (F := G) (V := W) I g ρ a b ha hbW,
      (∀ s, T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s) =
        HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW (T s)) ∧
      (∀ T₂ : HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
          HermitianSectionH2.H2 (F := G) (V := W) I g ρ a b ha hbW,
        (∀ s, T₂ (HermitianSectionH2.smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hbV s) =
          HermitianSectionH2.smoothEmbeddingH2 (F := G) (V := W) I g ρ a b ha hbW (T s)) →
        ∀ u, HermitianSectionH3.toH2 (F := G) (V := W) I g ρ a b ha hbW (T₃ u) =
          T₂ (HermitianSectionH3.toH2 (F := F) (V := V) I g ρ a b ha hbV u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
          HermitianSectionH1.H1 (F := G) (V := W) I g ρ a b ha hbW,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hbV s) =
          HermitianSectionH1.smoothEmbeddingH1 (F := G) (V := W) I g ρ a b ha hbW (T s)) →
        ∀ u, HermitianSectionH3.toH1 (F := G) (V := W) I g ρ a b ha hbW (T₃ u) =
          T₁ (HermitianSectionH3.toH1 (F := F) (V := V) I g ρ a b ha hbV u)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := G) (V := W) I g ρ a b ha hbW (T₃ u) =
        T₀ (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hbV u)) ∧
      ‖T₃‖ ≤ K := by
  let e := HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV
  let f := (HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW).comp T
  have hdense : DenseRange e :=
    HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV
  have hExt := dense_extension e f hdense hK hbound
  obtain ⟨T₃, ⟨hT₃, hnorm⟩, huniq⟩ := hExt
  refine ⟨T₃, ⟨hT₃, ?_, ?_, ?_, hnorm⟩, ?_⟩
  · intro T₂ hT₂
    exact dense_diagram e f hdense T₃ hT₃
      (HermitianSectionH3.toH2 (F := G) (V := W) I g ρ a b ha hbW)
      (T₂.comp (HermitianSectionH3.toH2 (F := F) (V := V) I g ρ a b ha hbV))
      (fun s =>
        (HermitianSectionH3.toH2_smoothEmbedding (F := G) (V := W) I g ρ a b ha hbW (T s)).trans
          ((hT₂ s).symm.trans (congrArg T₂
            (HermitianSectionH3.toH2_smoothEmbedding (F := F) (V := V) I g ρ a b ha hbV s).symm)))
  · intro T₁ hT₁
    exact dense_diagram e f hdense T₃ hT₃
      (HermitianSectionH3.toH1 (F := G) (V := W) I g ρ a b ha hbW)
      (T₁.comp (HermitianSectionH3.toH1 (F := F) (V := V) I g ρ a b ha hbV))
      (fun s =>
        (HermitianSectionH3.toH1_smoothEmbedding (F := G) (V := W) I g ρ a b ha hbW (T s)).trans
          ((hT₁ s).symm.trans (congrArg T₁
            (HermitianSectionH3.toH1_smoothEmbedding (F := F) (V := V) I g ρ a b ha hbV s).symm)))
  · exact dense_diagram e f hdense T₃ hT₃
      (HermitianSectionH3.inclusion (F := G) (V := W) I g ρ a b ha hbW)
      (T₀.comp (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hbV))
      (fun s =>
        (HermitianSectionH3.inclusion_smoothEmbedding (F := G) (V := W) I g ρ a b ha hbW (T s)).trans
          ((hT₀ s).symm.trans (congrArg T₀
            (HermitianSectionH3.inclusion_smoothEmbedding (F := F) (V := V) I g ρ a b ha hbV s).symm)))
  · intro Q hQ
    exact huniq Q ⟨hQ.1, hQ.2.2.2.2⟩

end IndexTheory.Index.ZeroOrderH3

namespace IndexTheory.Index.Spin4.ZeroOrderH3Four
set_option backward.isDefEq.respectTransparency false
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH3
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

/-- Both actual smooth determinant-variation maps are bounded in the SAME
original H3 norms, uniformly before the sections. The geometry, compact
matrix extensions and product rule produce the constants. -/
theorem exists_uniform_variationSmooth_H3_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH3 I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH3 I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) := by
  have l2bound : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      (∀ s : PositiveSmoothL2 C g, ‖positiveVariationSmooth g q hm hq β s‖ ≤ K₀ * ‖s‖) ∧
      (∀ s : NegativeSmoothL2 C g, ‖negativeVariationSmooth g q hm hq β s‖ ≤ K₀ * ‖s‖) :=
    exists_uniform_variationSmooth_bound (C := C) g q hm hq β
  obtain ⟨K₀,hK₀,hp,hn⟩ := l2bound
  choose Bp hBp hBpc hBpcoord using fun j =>
    exists_positiveVariation_compactMatrix (C := C) g q hm hq β (a j) (b j) (ρ j) (ha j) (hb j)
  choose Bn hBn hBnc hBncoord using fun j =>
    exists_negativeVariation_compactMatrix (C := C) g q hm hq β (a j) (b j) (ρ j) (ha j) (hb j)
  have positiveBound := ZeroOrderH3.exists_smooth_map_H3_bound
    (F := positiveSpinors) (V := C.positiveCore.Fiber) (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb
    (positiveVariationSmooth g q hm hq β) hK₀ hp Bp hBp hBpc (fun s j => hBpcoord j s)
  obtain ⟨Kp,hKp,hpb⟩ := positiveBound
  have negativeBound := ZeroOrderH3.exists_smooth_map_H3_bound
    (F := negativeSpinors) (V := C.negativeCore.Fiber) (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb
    (negativeVariationSmooth g q hm hq β) hK₀ hn Bn hBn hBnc (fun s j => hBncoord j s)
  obtain ⟨Kn,hKn,hnb⟩ := negativeBound
  exact ⟨max Kp Kn,hKp.trans (le_max_left _ _),
    fun s => (hpb s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun s => (hnb s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

set_option maxHeartbeats 3000000 in
/-- In particular, the literal Clifford correction of a smooth scalar cutoff
is bounded on original H3, with the same cutoff normalization as weak localization. -/
theorem exists_uniform_cutoffSymbolSmooth_H3_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH3 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH3 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) := by
  have bound : ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH3 I g ρ a b ha hb (positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH3 I g ρ a b ha hb (negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) :=
    exists_uniform_variationSmooth_H3_bound (C := C) g q hm hq (cutoffDifferential hχ) ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := bound
  refine ⟨‖(-2 * Complex.I : ℂ)‖ * K,mul_nonneg (norm_nonneg _) hK,?_,?_⟩
  · intro s
    change ‖smoothEmbeddingH3 I g ρ a b ha hb
      ((-2 * Complex.I : ℂ) • positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤ _
    have he := (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).map_smul (-2 * Complex.I : ℂ)
        (positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)
    have hnorm_eq := (congrArg norm he).trans (norm_smul _ _)
    exact hnorm_eq.trans_le ((mul_le_mul_of_nonneg_left (hp s) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  · intro s
    change ‖smoothEmbeddingH3 I g ρ a b ha hb
      ((-2 * Complex.I : ℂ) • negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤ _
    have he := (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb).map_smul (-2 * Complex.I : ℂ)
        (negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)
    have hnorm_eq := (congrArg norm he).trans (norm_smul _ _)
    exact hnorm_eq.trans_le ((mul_le_mul_of_nonneg_left (hn s) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)


private theorem scalar_multiplier_assembly (P B S D K x : ℝ) :
    P*(B*x+(S*(D*x)+K*x)) = (P*(B+S*D+K))*x := by ring

open HermitianScalarMultiplier BundleDiracComposition4 WeakDirac4

private theorem continuous_scalar_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → ℝ) (hf : Continuous f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  have hc : IsCompact (Set.range (fun x : X => |f x|)) := isCompact_range hf.abs
  have hbdd := hc.bddAbove
  obtain ⟨M₀, hM₀⟩ := hbdd
  refine ⟨max M₀ 0, le_max_right _ _, fun x => ?_⟩
  exact (hM₀ (mem_range_self x)).trans (le_max_left _ _)

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
private theorem positive_smoothMultiplier_H3_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
        K * ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower := SmoothH3Peetre4.simultaneous_reference_smooth_H3_Peetre (I := I) (M := M) (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  have scalarMagnitude := continuous_scalar_bound χ hχ.continuous
  obtain ⟨B, hB, hχB⟩ := scalarMagnitude
  have scalarBound := ZeroOrderH2Four.exists_uniform_smoothMultiplier_H2_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨S,hS,hsp,hsn⟩ := scalarBound
  have cutoffBound := ZeroOrderH2Four.exists_uniform_cutoffSymbolSmooth_H2_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kc,hKc,hcp,hcn⟩ := cutoffBound
  have upperP := H3Dirac4.exists_positive_smooth_H3_H2_bound (C := C) g q hm hq A R ρ a b ha hb
  have upperN := H3Dirac4.exists_negative_smooth_H3_H2_bound (C := C) g q hm hq A R ρ a b ha hb
  obtain ⟨Dp,hDp,hDpbound⟩ := upperP
  obtain ⟨Dn,hDn,hDnbound⟩ := upperN
  let D := max Dp Dn
  have hD : 0 ≤ D := hDp.trans (le_max_left _ _)
  refine ⟨P * (B + S*D + Kc),mul_nonneg hP
    (add_nonneg (add_nonneg hB (mul_nonneg hS hD)) hKc),?_⟩
  intro s
  have hs1 := HermitianSectionH3.toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
  have hs := ((ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb s).trans
    (H2JetNorm.smooth_oldH1_le_H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)).trans hs1
  have hc := (hcp s).trans (mul_le_mul_of_nonneg_left hs1 hKc)
  have hd := (hDpbound s).trans (mul_le_mul_of_nonneg_right (le_max_left Dp Dn) (norm_nonneg _))
  have hms := (norm_smoothMultiplier_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ B hB hχB s).trans
    (mul_le_mul_of_nonneg_left hs hB)
  have hmd := (hsn (positiveTestOperator A g q hm R s)).trans (mul_le_mul_of_nonneg_left hd hS)
  have hmsL2 : ‖positiveSmoothEmbedding C g
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
      B * ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := ((positiveSmoothEmbedding C g).norm_map _).trans_le hms
  have hcEq := congrArg (HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (positiveTestOperator_cutoff (C := C) g q hm hq hχ A R s)
  have hcut : ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (positiveTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))‖ ≤
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveTestOperator A g q hm R s))‖ +
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ := by
    exact (congrArg norm (hcEq.trans (map_add _ _ _))).trans_le (norm_add_le _ _)
  exact (hp (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)).trans
    ((mul_le_mul_of_nonneg_left
      (add_le_add hmsL2 (hcut.trans (add_le_add hmd hc))) hP).trans_eq
        (scalar_multiplier_assembly P B S D Kc _))
include q hm hq in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
private theorem negative_smoothMultiplier_H3_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
        K * ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower := SmoothH3Peetre4.simultaneous_reference_smooth_H3_Peetre (I := I) (M := M) (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  have scalarMagnitude := continuous_scalar_bound χ hχ.continuous
  obtain ⟨B, hB, hχB⟩ := scalarMagnitude
  have scalarBound := ZeroOrderH2Four.exists_uniform_smoothMultiplier_H2_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨S,hS,hsp,hsn⟩ := scalarBound
  have cutoffBound := ZeroOrderH2Four.exists_uniform_cutoffSymbolSmooth_H2_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kc,hKc,hcp,hcn⟩ := cutoffBound
  have upperP := H3Dirac4.exists_positive_smooth_H3_H2_bound (C := C) g q hm hq A R ρ a b ha hb
  have upperN := H3Dirac4.exists_negative_smooth_H3_H2_bound (C := C) g q hm hq A R ρ a b ha hb
  obtain ⟨Dp,hDp,hDpbound⟩ := upperP
  obtain ⟨Dn,hDn,hDnbound⟩ := upperN
  let D := max Dp Dn
  have hD : 0 ≤ D := hDp.trans (le_max_left _ _)
  refine ⟨P * (B + S*D + Kc),mul_nonneg hP
    (add_nonneg (add_nonneg hB (mul_nonneg hS hD)) hKc),?_⟩
  intro s
  have hs1 := HermitianSectionH3.toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
  have hs := ((ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb s).trans
    (H2JetNorm.smooth_oldH1_le_H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)).trans hs1
  have hc := (hcn s).trans (mul_le_mul_of_nonneg_left hs1 hKc)
  have hd := (hDnbound s).trans (mul_le_mul_of_nonneg_right (le_max_right Dp Dn) (norm_nonneg _))
  have hms := (norm_smoothMultiplier_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ B hB hχB s).trans
    (mul_le_mul_of_nonneg_left hs hB)
  have hmd := (hsp (negativeTestOperator A g q hm R s)).trans (mul_le_mul_of_nonneg_left hd hS)
  have hmsL2 : ‖negativeSmoothEmbedding C g
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
      B * ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := ((negativeSmoothEmbedding C g).norm_map _).trans_le hms
  have hcEq := congrArg (HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (negativeTestOperator_cutoff (C := C) g q hm hq hχ A R s)
  have hcut : ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (negativeTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))‖ ≤
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeTestOperator A g q hm R s))‖ +
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ := by
    exact (congrArg norm (hcEq.trans (map_add _ _ _))).trans_le (norm_add_le _ _)
  exact (hn (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)).trans
    ((mul_le_mul_of_nonneg_left
      (add_le_add hmsL2 (hcut.trans (add_le_add hmd hc))) hP).trans_eq
        (scalar_multiplier_assembly P B S D Kc _))

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Fixed real smooth scalar multiplication is bounded on literal H3. The
actual reference H3 Peetre estimate, true cutoff commutator and already proved
H2 multiplier and H3 Dirac bounds produce the constant before all sections. -/
theorem exists_uniform_smoothMultiplier_H3_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH3 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH3 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          K * ‖smoothEmbeddingH3 I g ρ a b ha hb s‖) := by
  have positiveBound :=
    positive_smoothMultiplier_H3_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kp,hKp,hp⟩ := positiveBound
  have negativeBound :=
    negative_smoothMultiplier_H3_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kn,hKn,hn⟩ := negativeBound
  exact ⟨max Kp Kn,hKp.trans (le_max_left _ _),
    fun s => (hp s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun s => (hn s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩



/-- The actual fixed smooth variation map extends uniquely on original H3,
with the same smooth action and exact original H2, H1 and L2 diagrams. -/
theorem exists_unique_positiveVariationH3 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₃ : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) ∧
      (∀ T₂ : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₂ (HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) →
        ∀ u, HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = T₂ (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) →
        ∀ u, HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = T₁ (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = positiveVariationL2 g q hm hq β (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₃‖ ≤ K := by
  have bound := exists_uniform_variationSmooth_H3_bound (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,hp,_⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH3.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber)
    (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveVariationSmooth g q hm hq β) (positiveVariationL2 g q hm hq β) (positiveVariationL2_smooth g q hm hq β) hK hp

/-- The actual fixed smooth variation map extends uniquely on original H3,
with the same smooth action and exact original H2, H1 and L2 diagrams. -/
theorem exists_unique_negativeVariationH3 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₃ : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) ∧
      (∀ T₂ : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₂ (HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) →
        ∀ u, HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = T₂ (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) →
        ∀ u, HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = T₁ (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = negativeVariationL2 g q hm hq β (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₃‖ ≤ K := by
  have bound := exists_uniform_variationSmooth_H3_bound (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,_,hp⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH3.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber)
    (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeVariationSmooth g q hm hq β) (negativeVariationL2 g q hm hq β) (negativeVariationL2_smooth g q hm hq β) hK hp

/-- The actual fixed smooth cutoffsymbol map extends uniquely on original H3,
with the same smooth action and exact original H2, H1 and L2 diagrams. -/
theorem exists_unique_positiveCutoffSymbolH3 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₃ : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) ∧
      (∀ T₂ : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₂ (HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = T₂ (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = T₁ (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₃‖ ≤ K := by
  have bound := exists_uniform_cutoffSymbolSmooth_H3_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,hp,_⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH3.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber)
    (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveCutoffSymbolSmooth g q hm hq hχ) (positiveCutoffSymbolL2 g q hm hq hχ) (positiveCutoffSymbolL2_smooth g q hm hq hχ) hK hp

/-- The actual fixed smooth cutoffsymbol map extends uniquely on original H3,
with the same smooth action and exact original H2, H1 and L2 diagrams. -/
theorem exists_unique_negativeCutoffSymbolH3 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₃ : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) ∧
      (∀ T₂ : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₂ (HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = T₂ (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = T₁ (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₃‖ ≤ K := by
  have bound := exists_uniform_cutoffSymbolSmooth_H3_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,_,hp⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH3.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber)
    (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeCutoffSymbolSmooth g q hm hq hχ) (negativeCutoffSymbolL2 g q hm hq hχ) (negativeCutoffSymbolL2_smooth g q hm hq hχ) hK hp

include q hm hq in
/-- The actual fixed smooth scalar map extends uniquely on original H3,
with the same smooth action and exact original H2, H1 and L2 diagrams. -/
theorem exists_unique_positiveScalarH3 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₃ : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) ∧
      (∀ T₂ : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₂ (HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = T₂ (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = T₁ (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₃ u) = multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₃‖ ≤ K := by
  have bound := exists_uniform_smoothMultiplier_H3_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,hp,_⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH3.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber)
    (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ) (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (multiplierL2_smooth I (riemannianVolumeMeasure I M g) hχ) hK hp

include q hm hq in
/-- The actual fixed smooth scalar map extends uniquely on original H3,
with the same smooth action and exact original H2, H1 and L2 diagrams. -/
theorem exists_unique_negativeScalarH3 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₃ : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) ∧
      (∀ T₂ : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₂ (HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = T₂ (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = T₁ (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₃ u) = multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₃‖ ≤ K := by
  have bound := exists_uniform_smoothMultiplier_H3_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,_,hp⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH3.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber)
    (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ) (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (multiplierL2_smooth I (riemannianVolumeMeasure I M g) hχ) hK hp


end IndexTheory.Index.Spin4.ZeroOrderH3Four
