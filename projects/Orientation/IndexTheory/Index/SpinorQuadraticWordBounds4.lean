import IndexTheory.Index.SpinorQuadraticSmoothSection4
import IndexTheory.Index.SpinorFourthWordBounds4
import IndexTheory.Index.FiniteMixedProducts

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.QuadraticWordBounds4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open FiniteWordEmbeddings OrderedWordNorm FiniteMixedProducts
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem transfer_product_bound {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f h : EuclideanSpace ℝ (Fin n) → F} (he : f = h)
    (A S T x y : ℝ) (hbnd : MemLp h 2 volume ∧ l2Size h ≤ A*(S*x)*(T*y)) :
    MemLp f 2 volume ∧ l2Size f ≤ (A*S*T)*x*y := by
  subst h
  exact ⟨hbnd.1,hbnd.2.trans_eq (by ring)⟩

private def sourceNorm (s : PositiveSmoothL2 C g) : ℝ :=
  ‖HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖

/-- Actual quadratic polarization has all arbitrary-cutoff ordered words through
three in L2, with ONE constant before both original smooth spinor H4 inputs. -/
theorem exists_cutoff_words_le_H4_product
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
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
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : PositiveSmoothL2 C g,
      ∀ r, r ≤ 3 → ∀ α : Fin r → Fin (Module.finrank ℝ E4),
        MemLp (orderedPartial r α
          (chartCoordinatesLinear I c d χ (polarized C g q hm hq s t))) 2 volume ∧
        l2Size (orderedPartial r α
          (chartCoordinatesLinear I c d χ (polarized C g q hm hq s t))) ≤
          K * sourceNorm g ρ a b ha hb s *
            sourceNorm g ρ a b ha hb t := by
  have hη := exists_nested_chart_identity C g q hm hq c d χ hc hd
  let η := hη.choose
  have hηc := hη.choose_spec.1
  have hηd := hη.choose_spec.2.1
  have hid := hη.choose_spec.2.2.2.2
  have hSall := SpinorFourthWordBounds4.exists_arbitrary_cutoff_words_le_H4
    (C := C) g q hm hq ρ a b ha hb c d η hηc hηd
  let S := hSall.choose
  have hS := hSall.choose_spec.1
  have hs := hSall.choose_spec.2.1
  have hTall := SpinorFourthWordBounds4.exists_arbitrary_cutoff_words_le_H4
    (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  let T := hTall.choose
  have hT := hTall.choose_spec.1
  have ht := hTall.choose_spec.2.1
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I c x)) '' tsupport (η : M → ℝ)
  have hK : IsCompact K := by
    have hk := (image_extChartAt_compact_subset_target_of_subset (I := I)
      (isClosed_tsupport (η : M → ℝ)).isCompact hηc).1
    simpa only [K,Set.image_image] using hk.image toEuclidean.continuous
  obtain ⟨A,hA,hprod⟩ := exists_uniform_bilinear_ordered_product_bound polarization
    (by simp) K hK
  refine ⟨A*S*T,mul_nonneg (mul_nonneg hA hS) hT,?_⟩
  intro s t r hr α
  have hsup : tsupport (chartCoordinatesLinear I c d η s) ⊆ K :=
    pushed_tsupport_subset I c (isClosed_tsupport (η : M → ℝ)).isCompact hηc
      (cutoffCoordinates_tsupport I d η s)
  have h := hprod (chartCoordinatesLinear I c d η s)
    (chartCoordinatesLinear I c d χ t)
    (chartCoordinates_contDiff I c d η.contMDiff hηc hηd s)
    (chartCoordinates_contDiff I c d χ.contMDiff hc hd t) hsup
    (chartCoordinates_hasCompactSupport I c d hc t) 3 (by omega)
    _ _ (mul_nonneg hS (norm_nonneg _)) (mul_nonneg hT (norm_nonneg _))
    (hs s) (fun k hk β => ht t k (by omega) β) r hr α
  exact transfer_product_bound (congrArg (orderedPartial r α) (hid s t))
    A S T (sourceNorm g ρ a b ha hb s) (sourceNorm g ρ a b ha hb t) h

end IndexTheory.Index.Spin4.QuadraticWordBounds4
