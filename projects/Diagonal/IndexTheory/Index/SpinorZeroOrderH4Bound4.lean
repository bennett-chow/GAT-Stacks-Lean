import IndexTheory.Index.FourthMatrixProduct
import IndexTheory.Index.SpinorZeroOrderH3Bound4
import IndexTheory.Index.SpinorH4UpperRealization4
import IndexTheory.Index.SpinorSmoothH4Peetre4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.ZeroOrderH4
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH3 HermitianSectionH4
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


private theorem all_sixteen_le (f : Fin 16 → ℝ) (B : ℝ)
    (h0 : f 0 ≤ B) (h1 : f 1 ≤ B) (h2 : f 2 ≤ B) (h3 : f 3 ≤ B)
    (h4 : f 4 ≤ B) (h5 : f 5 ≤ B) (h6 : f 6 ≤ B) (h7 : f 7 ≤ B)
    (h8 : f 8 ≤ B) (h9 : f 9 ≤ B) (h10 : f 10 ≤ B) (h11 : f 11 ≤ B)
    (h12 : f 12 ≤ B) (h13 : f 13 ≤ B) (h14 : f 14 ≤ B) (h15 : f 15 ≤ B)
    (r : Fin 16) : f r ≤ B := by
  fin_cases r <;> assumption

omit [SecondCountableTopology F] [SecondCountableTopology G]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
private theorem ordered_coordinate_norm_le_H4
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l m : Fin (Module.finrank ℝ E))
    (hj : ∀ r, MemLp (FourthMatrixProduct.orderedJets (EuclideanSpace.single i 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
      (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) r) 2 volume)
    (r : Fin 16) :
    ‖(hj r).toLp _‖ ≤ ‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
  have h₃ := HermitianSectionH4.toH3_norm_le (F := F) (V := V) I g ρ a b ha hbV
    (smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s)
  have h₂ := (HermitianSectionH3.toH2_norm_le (F := F) (V := V) I g ρ a b ha hbV
    (HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s)).trans h₃
  have h₁ := (H2JetNorm.smooth_oldH1_le_H2 (F := F) (V := V) I g ρ a b ha hbV s).trans h₂
  have h₀ := (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,none)).trans h₁
  have hf (r : Fin (Module.finrank ℝ E)) :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,some r)).trans h₁
  have hs (r t : Fin (Module.finrank ℝ E)) :=
    (H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hbV s j r t).trans h₂
  have ht (r t v : Fin (Module.finrank ℝ E)) :
      ‖thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j)
        (EuclideanSpace.single r 1) (EuclideanSpace.single t 1) (EuclideanSpace.single v 1)
        (toSection I _ s)‖ ≤ ‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
    have hh : ‖(HermitianSectionH3.graphMap I g ρ a b ha hbV s).snd (j,r,t,v)‖ ≤
        ‖HermitianSectionH3.graphMap I g ρ a b ha hbV s‖ :=
      (PiLp.norm_apply_le _ (j,r,t,v)).trans (WithLp.norm_snd_le _ _)
    exact hh.trans h₃
  have hfour : ‖fourthDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
      (EuclideanSpace.single m 1) (toSection I _ s)‖ ≤
      ‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
    change ‖(HermitianSectionH4.graphMap I g ρ a b ha hbV s).snd (j,i,k,l,m)‖ ≤
      ‖HermitianSectionH4.graphMap I g ρ a b ha hbV s‖
    exact (PiLp.norm_apply_le _ (j,i,k,l,m)).trans (WithLp.norm_snd_le _ _)
  exact all_sixteen_le (fun z => ‖(hj z).toLp _‖)
    ‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖
    h₀ (hf i) (hf k) (hf l) (hs i k) (hs i l) (hs k l) (ht i k l)
    (hf m) (hs i m) (hs k m) (hs l m) (ht i k m) (ht i l m) (ht k l m) hfour r

private theorem scalar_graph_norm_bound {T : Type*} [Fintype T]
    (x y : ℝ) (v : T → ℝ) (hy : 0 ≤ y)
    (hv : ∀ t, 0 ≤ v t) (heq : x^2 = y^2 + ∑ t, (v t)^2) :
    x ≤ y + ∑ t, v t := by
  have hs := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => hv t)
  have hs2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun t _ => hv t)
  nlinarith only [heq,hs2,hy,hs,mul_nonneg hy hs]

omit [SecondCountableTopology F] [SecondCountableTopology G]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
private theorem smooth_H4_norm_le_H3_add_fourthJets
    (s : SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g)) :
    ‖HermitianSectionH4.smoothEmbeddingH4 (F := G) (V := W) I g ρ a b ha hbW s‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW s‖ +
        ∑ ji, ‖(HermitianSectionH4.graphMap I g ρ a b ha hbW s).snd ji‖ := by
  exact scalar_graph_norm_bound _ _ _ (norm_nonneg _) (fun _ => norm_nonneg _)
    (HermitianSectionH4.smoothEmbeddingH4_norm_sq I g ρ a b ha hbW s)

private theorem sum_sixteen_le {f : Fin 16 → ℝ} {x : ℝ} (h : ∀ i, f i ≤ x) :
    (∑ i, f i) ≤ 16*x := by
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

private theorem finite_bound_assembly {ι : Type*} [Fintype ι] (B : ℝ) (K : ι → ℝ) (x : ℝ) :
    B*x + (∑ i, (16*K i)*x) = (B+∑ i,16*K i)*x := by
  rw [add_mul,Finset.sum_mul]

omit [SecondCountableTopology F] [SecondCountableTopology G]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
/-- A genuine fixed smooth bundle map with actual compact smooth coordinate
matrices is bounded on the original H4. All sixteen ordered input jets are
controlled by the literal defining graph norm, with one constant before s. -/
theorem exists_smooth_map_H4_bound
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hT : ∀ s, ‖T s‖ ≤ K₀ * ‖s‖)
    (B : J → EuStd → F →L[ℝ] G)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hBc : ∀ j, HasCompactSupport (B j))
    (hcoord : ∀ s j, chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s)) =
      fun y => B j y (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
      ‖smoothEmbeddingH4 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
        K * ‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
  classical
  have hbase := ZeroOrderH3.exists_smooth_map_H3_bound
    I g ρ a b ha hbV hbW T hK₀ hT B hB hBc hcoord
  obtain ⟨K₂,hK₂,h₂⟩ := hbase
  choose K hK hKB using fun ji : J × (Fin (Module.finrank ℝ E) ×
      (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) =>
    FourthMatrixProduct.exists_fourthJet_bound (B ji.1) (hB ji.1) (hBc ji.1)
      (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
      (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2 1)
  have hc (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
      (ji : J × (Fin (Module.finrank ℝ E) ×
        (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))))) :
      ‖fourthDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
        (ha ji.1) (hbW ji.1) (EuclideanSpace.single ji.2.1 1)
        (EuclideanSpace.single ji.2.2.1 1) (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2 1)
        (toSection I _ (T s))‖ ≤
      (16*K ji)*‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
    rcases ji with ⟨j,i,k,l,m⟩
    let v : EuStd := EuclideanSpace.single i 1
    let w : EuStd := EuclideanSpace.single k 1
    let t : EuStd := EuclideanSpace.single l 1
    let r : EuStd := EuclideanSpace.single m 1
    let u := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
    have hu := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s)
    have huc := chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ s)
    have hj (z : Fin 16) : MemLp (FourthMatrixProduct.orderedJets v w t r u z) 2 volume :=
      FourthMatrixProduct.orderedJets_memLp hu huc v w t r z
    have hout := fourthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j)
      (toSection I _ (T s)) v w t r
    change MemLp (FourthMatrixProduct.directional r (FourthMatrixProduct.directional t
      (FourthMatrixProduct.directional w (FourthMatrixProduct.directional v
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s))))))) 2 volume at hout
    rw [hcoord s j] at hout
    have hh := FourthMatrixProduct.fourth_product_toLp_le (hB j) v w t r (hK (j,i,k,l,m))
      (hKB (j,i,k,l,m)) hu hj hout
    have hnorm : ‖hout.toLp _‖ =
        ‖fourthDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) v w t r (toSection I _ (T s))‖ := by
      simp only [fourthDerivativeL2Linear, HermitianSectionH3.thirdDerivativeCoordinatesLinear,
        HermitianSectionH2.secondDerivativeCoordinatesLinear, HermitianSectionH1.derivativeCoordinatesLinear,
        LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
      rw [hcoord s j]
    have hnorms (r : Fin 16) : ‖(hj r).toLp _‖ ≤
        ‖smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖ :=
      ordered_coordinate_norm_le_H4 I g ρ a b ha hbV s j i k l m hj r
    have hsum := sum_sixteen_le hnorms
    have he (a x : ℝ) : a*(16*x) = (16*a)*x := by ring
    exact (hnorm.symm.trans_le hh).trans
      ((mul_le_mul_of_nonneg_left hsum (hK (j,i,k,l,m))).trans_eq (he _ _))
  refine ⟨K₂+∑ ji,16*K ji,
    add_nonneg hK₂ (Finset.sum_nonneg fun ji _ => mul_nonneg (by norm_num) (hK ji)),?_⟩
  intro s
  have hr := smooth_H4_norm_le_H3_add_fourthJets I g ρ a b ha hbW (T s)
  have hn := toH3_norm_le (F := F) (V := V) I g ρ a b ha hbV
    (smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s)
  have hlow := (h₂ s).trans (mul_le_mul_of_nonneg_left hn hK₂)
  exact hr.trans ((add_le_add hlow (Finset.sum_le_sum fun ji _ => hc s ji)).trans_eq
    (finite_bound_assembly K₂ K _))

end IndexTheory.Index.ZeroOrderH4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ZeroOrderH4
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

/-- Extend a proved smooth H4 bound on the original bundle carriers. Every
matching bounded H3 or H1 extension commutes with this unique extension, and
the original L2 operator is retained by the literal H4 inclusion. -/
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
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
        K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖) :
    ∃! T₄ : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
        HermitianSectionH4.H4 (F := G) (V := W) I g ρ a b ha hbW,
      (∀ s, T₄ (HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s) =
        HermitianSectionH4.smoothEmbeddingH4 (F := G) (V := W) I g ρ a b ha hbW (T s)) ∧
      (∀ T₃ : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
          HermitianSectionH3.H3 (F := G) (V := W) I g ρ a b ha hbW,
        (∀ s, T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hbV s) =
          HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW (T s)) →
        ∀ u, HermitianSectionH4.toH3 (F := G) (V := W) I g ρ a b ha hbW (T₄ u) =
          T₃ (HermitianSectionH4.toH3 (F := F) (V := V) I g ρ a b ha hbV u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
          HermitianSectionH1.H1 (F := G) (V := W) I g ρ a b ha hbW,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hbV s) =
          HermitianSectionH1.smoothEmbeddingH1 (F := G) (V := W) I g ρ a b ha hbW (T s)) →
        ∀ u, HermitianSectionH4.toH1 (F := G) (V := W) I g ρ a b ha hbW (T₄ u) =
          T₁ (HermitianSectionH4.toH1 (F := F) (V := V) I g ρ a b ha hbV u)) ∧
      (∀ u, HermitianSectionH4.inclusion (F := G) (V := W) I g ρ a b ha hbW (T₄ u) =
        T₀ (HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hbV u)) ∧
      ‖T₄‖ ≤ K := by
  let e := HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV
  let f := (HermitianSectionH4.smoothEmbeddingH4 (F := G) (V := W) I g ρ a b ha hbW).comp T
  have hdense : DenseRange e :=
    HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV
  have hExt := dense_extension e f hdense hK hbound
  obtain ⟨T₄, ⟨hT₄, hnorm⟩, huniq⟩ := hExt
  refine ⟨T₄, ⟨hT₄, ?_, ?_, ?_, hnorm⟩, ?_⟩
  · intro T₃ hT₃
    exact dense_diagram e f hdense T₄ hT₄
      (HermitianSectionH4.toH3 (F := G) (V := W) I g ρ a b ha hbW)
      (T₃.comp (HermitianSectionH4.toH3 (F := F) (V := V) I g ρ a b ha hbV))
      (fun s =>
        (HermitianSectionH4.toH3_smoothEmbedding (F := G) (V := W) I g ρ a b ha hbW (T s)).trans
          ((hT₃ s).symm.trans (congrArg T₃
            (HermitianSectionH4.toH3_smoothEmbedding (F := F) (V := V) I g ρ a b ha hbV s).symm)))
  · intro T₁ hT₁
    exact dense_diagram e f hdense T₄ hT₄
      (HermitianSectionH4.toH1 (F := G) (V := W) I g ρ a b ha hbW)
      (T₁.comp (HermitianSectionH4.toH1 (F := F) (V := V) I g ρ a b ha hbV))
      (fun s =>
        (HermitianSectionH4.toH1_smoothEmbedding (F := G) (V := W) I g ρ a b ha hbW (T s)).trans
          ((hT₁ s).symm.trans (congrArg T₁
            (HermitianSectionH4.toH1_smoothEmbedding (F := F) (V := V) I g ρ a b ha hbV s).symm)))
  · exact dense_diagram e f hdense T₄ hT₄
      (HermitianSectionH4.inclusion (F := G) (V := W) I g ρ a b ha hbW)
      (T₀.comp (HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hbV))
      (fun s =>
        (HermitianSectionH4.inclusion_smoothEmbedding (F := G) (V := W) I g ρ a b ha hbW (T s)).trans
          ((hT₀ s).symm.trans (congrArg T₀
            (HermitianSectionH4.inclusion_smoothEmbedding (F := F) (V := V) I g ρ a b ha hbV s).symm)))
  · intro Q hQ
    exact huniq Q ⟨hQ.1, hQ.2.2.2.2⟩

end IndexTheory.Index.ZeroOrderH4

namespace IndexTheory.Index.Spin4.ZeroOrderH4Four
set_option backward.isDefEq.respectTransparency false
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionH3 HermitianSectionH4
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
original H4 norms, uniformly before the sections. The geometry, compact
matrix extensions and product rule produce the constants. -/
theorem exists_uniform_variationSmooth_H4_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  have l2bound : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      (∀ s : PositiveSmoothL2 C g, ‖positiveVariationSmooth g q hm hq β s‖ ≤ K₀ * ‖s‖) ∧
      (∀ s : NegativeSmoothL2 C g, ‖negativeVariationSmooth g q hm hq β s‖ ≤ K₀ * ‖s‖) :=
    exists_uniform_variationSmooth_bound (C := C) g q hm hq β
  obtain ⟨K₀,hK₀,hp,hn⟩ := l2bound
  choose Bp hBp hBpc hBpcoord using fun j =>
    exists_positiveVariation_compactMatrix (C := C) g q hm hq β (a j) (b j) (ρ j) (ha j) (hb j)
  choose Bn hBn hBnc hBncoord using fun j =>
    exists_negativeVariation_compactMatrix (C := C) g q hm hq β (a j) (b j) (ρ j) (ha j) (hb j)
  have positiveBound := ZeroOrderH4.exists_smooth_map_H4_bound
    (F := positiveSpinors) (V := C.positiveCore.Fiber) (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb
    (positiveVariationSmooth g q hm hq β) hK₀ hp Bp hBp hBpc (fun s j => hBpcoord j s)
  obtain ⟨Kp,hKp,hpb⟩ := positiveBound
  have negativeBound := ZeroOrderH4.exists_smooth_map_H4_bound
    (F := negativeSpinors) (V := C.negativeCore.Fiber) (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb
    (negativeVariationSmooth g q hm hq β) hK₀ hn Bn hBn hBnc (fun s j => hBncoord j s)
  obtain ⟨Kn,hKn,hnb⟩ := negativeBound
  exact ⟨max Kp Kn,hKp.trans (le_max_left _ _),
    fun s => (hpb s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun s => (hnb s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

set_option maxHeartbeats 3000000 in
/-- In particular, the literal Clifford correction of a smooth scalar cutoff
is bounded on original H4, with the same cutoff normalization as weak localization. -/
theorem exists_uniform_cutoffSymbolSmooth_H4_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  have bound : ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) :=
    exists_uniform_variationSmooth_H4_bound (C := C) g q hm hq (cutoffDifferential hχ) ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := bound
  refine ⟨‖(-2 * Complex.I : ℂ)‖ * K,mul_nonneg (norm_nonneg _) hK,?_,?_⟩
  · intro s
    change ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      ((-2 * Complex.I : ℂ) • positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤ _
    have he := (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).map_smul (-2 * Complex.I : ℂ)
        (positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)
    have hnorm_eq := (congrArg norm he).trans (norm_smul _ _)
    exact hnorm_eq.trans_le ((mul_le_mul_of_nonneg_left (hp s) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  · intro s
    change ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      ((-2 * Complex.I : ℂ) • negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤ _
    have he := (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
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
private theorem positive_smoothMultiplier_H4_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
        K * ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower := SmoothH4Peetre4.simultaneous_reference_smooth_H4_Peetre (I := I) (M := M) (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  have scalarMagnitude := continuous_scalar_bound χ hχ.continuous
  obtain ⟨B, hB, hχB⟩ := scalarMagnitude
  have scalarBound := ZeroOrderH3Four.exists_uniform_smoothMultiplier_H3_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨S,hS,hsp,hsn⟩ := scalarBound
  have cutoffBound := ZeroOrderH3Four.exists_uniform_cutoffSymbolSmooth_H3_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kc,hKc,hcp,hcn⟩ := cutoffBound
  have upperP := H4Dirac4.exists_positive_smooth_H4_H3_bound (C := C) g q hm hq A R ρ a b ha hb
  have upperN := H4Dirac4.exists_negative_smooth_H4_H3_bound (C := C) g q hm hq A R ρ a b ha hb
  obtain ⟨Dp,hDp,hDpbound⟩ := upperP
  obtain ⟨Dn,hDn,hDnbound⟩ := upperN
  let D := max Dp Dn
  have hD : 0 ≤ D := hDp.trans (le_max_left _ _)
  refine ⟨P * (B + S*D + Kc),mul_nonneg hP
    (add_nonneg (add_nonneg hB (mul_nonneg hS hD)) hKc),?_⟩
  intro s
  have hs1 := HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
  have hs : ‖s‖ ≤ ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ :=
    ((positiveSmoothEmbedding C g).norm_map s).symm.trans_le
      (HermitianSectionH4.inclusion_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s))
  have hc := (hcp s).trans (mul_le_mul_of_nonneg_left hs1 hKc)
  have hd := (hDpbound s).trans (mul_le_mul_of_nonneg_right (le_max_left Dp Dn) (norm_nonneg _))
  have hms := (norm_smoothMultiplier_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ B hB hχB s).trans
    (mul_le_mul_of_nonneg_left hs hB)
  have hmd := (hsn (positiveTestOperator A g q hm R s)).trans (mul_le_mul_of_nonneg_left hd hS)
  have hmsL2 : ‖positiveSmoothEmbedding C g
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
      B * ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := ((positiveSmoothEmbedding C g).norm_map _).trans_le hms
  have hcEq := congrArg (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (positiveTestOperator_cutoff (C := C) g q hm hq hχ A R s)
  have hcut : ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (positiveTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveTestOperator A g q hm R s))‖ +
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ := by
    exact (congrArg norm (hcEq.trans (map_add _ _ _))).trans_le (norm_add_le _ _)
  exact (hp (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)).trans
    ((mul_le_mul_of_nonneg_left
      (add_le_add hmsL2 (hcut.trans (add_le_add hmd hc))) hP).trans_eq
        (scalar_multiplier_assembly P B S D Kc _))
include q hm hq in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
private theorem negative_smoothMultiplier_H4_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
        K * ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower := SmoothH4Peetre4.simultaneous_reference_smooth_H4_Peetre (I := I) (M := M) (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hp,hn⟩ := lower
  have scalarMagnitude := continuous_scalar_bound χ hχ.continuous
  obtain ⟨B, hB, hχB⟩ := scalarMagnitude
  have scalarBound := ZeroOrderH3Four.exists_uniform_smoothMultiplier_H3_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨S,hS,hsp,hsn⟩ := scalarBound
  have cutoffBound := ZeroOrderH3Four.exists_uniform_cutoffSymbolSmooth_H3_bound
    (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kc,hKc,hcp,hcn⟩ := cutoffBound
  have upperP := H4Dirac4.exists_positive_smooth_H4_H3_bound (C := C) g q hm hq A R ρ a b ha hb
  have upperN := H4Dirac4.exists_negative_smooth_H4_H3_bound (C := C) g q hm hq A R ρ a b ha hb
  obtain ⟨Dp,hDp,hDpbound⟩ := upperP
  obtain ⟨Dn,hDn,hDnbound⟩ := upperN
  let D := max Dp Dn
  have hD : 0 ≤ D := hDp.trans (le_max_left _ _)
  refine ⟨P * (B + S*D + Kc),mul_nonneg hP
    (add_nonneg (add_nonneg hB (mul_nonneg hS hD)) hKc),?_⟩
  intro s
  have hs1 := HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
  have hs : ‖s‖ ≤ ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ :=
    ((negativeSmoothEmbedding C g).norm_map s).symm.trans_le
      (HermitianSectionH4.inclusion_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s))
  have hc := (hcn s).trans (mul_le_mul_of_nonneg_left hs1 hKc)
  have hd := (hDnbound s).trans (mul_le_mul_of_nonneg_right (le_max_right Dp Dn) (norm_nonneg _))
  have hms := (norm_smoothMultiplier_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ B hB hχB s).trans
    (mul_le_mul_of_nonneg_left hs hB)
  have hmd := (hsp (negativeTestOperator A g q hm R s)).trans (mul_le_mul_of_nonneg_left hd hS)
  have hmsL2 : ‖negativeSmoothEmbedding C g
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
      B * ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := ((negativeSmoothEmbedding C g).norm_map _).trans_le hms
  have hcEq := congrArg (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (negativeTestOperator_cutoff (C := C) g q hm hq hχ A R s)
  have hcut : ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (negativeTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeTestOperator A g q hm R s))‖ +
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ := by
    exact (congrArg norm (hcEq.trans (map_add _ _ _))).trans_le (norm_add_le _ _)
  exact (hn (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)).trans
    ((mul_le_mul_of_nonneg_left
      (add_le_add hmsL2 (hcut.trans (add_le_add hmd hc))) hP).trans_eq
        (scalar_multiplier_assembly P B S D Kc _))

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Fixed real smooth scalar multiplication is bounded on literal H4. The
actual reference H4 Peetre estimate, true cutoff commutator and already proved
H3 multiplier and H4 Dirac bounds produce the constant before all sections. -/
theorem exists_uniform_smoothMultiplier_H4_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          K * ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  have positiveBound :=
    positive_smoothMultiplier_H4_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kp,hKp,hp⟩ := positiveBound
  have negativeBound :=
    negative_smoothMultiplier_H4_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨Kn,hKn,hn⟩ := negativeBound
  exact ⟨max Kp Kn,hKp.trans (le_max_left _ _),
    fun s => (hp s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun s => (hn s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩



/-- The actual fixed smooth variation map extends uniquely on original H4,
with the same smooth action and exact original H3, H1 and L2 diagrams. -/
theorem exists_unique_positiveVariationH4 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₄ : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        T₄ (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) ∧
      (∀ T₃ : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) →
        ∀ u, HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = T₃ (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) →
        ∀ u, HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = T₁ (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = positiveVariationL2 g q hm hq β (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₄‖ ≤ K := by
  have bound := exists_uniform_variationSmooth_H4_bound (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,hp,_⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH4.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber)
    (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveVariationSmooth g q hm hq β) (positiveVariationL2 g q hm hq β) (positiveVariationL2_smooth g q hm hq β) hK hp

/-- The actual fixed smooth variation map extends uniquely on original H4,
with the same smooth action and exact original H3, H1 and L2 diagrams. -/
theorem exists_unique_negativeVariationH4 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₄ : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        T₄ (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) ∧
      (∀ T₃ : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) →
        ∀ u, HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = T₃ (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) →
        ∀ u, HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = T₁ (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = negativeVariationL2 g q hm hq β (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₄‖ ≤ K := by
  have bound := exists_uniform_variationSmooth_H4_bound (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,_,hp⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH4.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber)
    (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeVariationSmooth g q hm hq β) (negativeVariationL2 g q hm hq β) (negativeVariationL2_smooth g q hm hq β) hK hp

/-- The actual fixed smooth cutoffsymbol map extends uniquely on original H4,
with the same smooth action and exact original H3, H1 and L2 diagrams. -/
theorem exists_unique_positiveCutoffSymbolH4 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₄ : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        T₄ (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) ∧
      (∀ T₃ : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = T₃ (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = T₁ (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₄‖ ≤ K := by
  have bound := exists_uniform_cutoffSymbolSmooth_H4_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,hp,_⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH4.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber)
    (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveCutoffSymbolSmooth g q hm hq hχ) (positiveCutoffSymbolL2 g q hm hq hχ) (positiveCutoffSymbolL2_smooth g q hm hq hχ) hK hp

/-- The actual fixed smooth cutoffsymbol map extends uniquely on original H4,
with the same smooth action and exact original H3, H1 and L2 diagrams. -/
theorem exists_unique_negativeCutoffSymbolH4 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₄ : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        T₄ (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) ∧
      (∀ T₃ : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = T₃ (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) →
        ∀ u, HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = T₁ (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₄‖ ≤ K := by
  have bound := exists_uniform_cutoffSymbolSmooth_H4_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,_,hp⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH4.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber)
    (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeCutoffSymbolSmooth g q hm hq hχ) (negativeCutoffSymbolL2 g q hm hq hχ) (negativeCutoffSymbolL2_smooth g q hm hq hχ) hK hp

include q hm hq in
/-- The actual fixed smooth scalar map extends uniquely on original H4,
with the same smooth action and exact original H3, H1 and L2 diagrams. -/
theorem exists_unique_positiveScalarH4 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₄ : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        T₄ (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) ∧
      (∀ T₃ : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = T₃ (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = T₁ (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T₄ u) = multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₄‖ ≤ K := by
  have bound := exists_uniform_smoothMultiplier_H4_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,hp,_⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH4.exists_unique_completed_map
    (F := positiveSpinors) (V := C.positiveCore.Fiber)
    (G := positiveSpinors) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ) (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (multiplierL2_smooth I (riemannianVolumeMeasure I M g) hχ) hK hp

include q hm hq in
/-- The actual fixed smooth scalar map extends uniquely on original H4,
with the same smooth action and exact original H3, H1 and L2 diagrams. -/
theorem exists_unique_negativeScalarH4 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T₄ : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        T₄ (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) ∧
      (∀ T₃ : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₃ (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = T₃ (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ T₁ : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        (∀ s, T₁ (HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) = HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) →
        ∀ u, HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = T₁ (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧
      (∀ u, HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T₄ u) = multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧ ‖T₄‖ ≤ K := by
  have bound := exists_uniform_smoothMultiplier_H4_bound (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨K,hK,_,hp⟩ := bound
  refine ⟨K,hK,?_⟩
  exact ZeroOrderH4.exists_unique_completed_map
    (F := negativeSpinors) (V := C.negativeCore.Fiber)
    (G := negativeSpinors) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ) (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (multiplierL2_smooth I (riemannianVolumeMeasure I M g) hχ) hK hp


end IndexTheory.Index.Spin4.ZeroOrderH4Four
