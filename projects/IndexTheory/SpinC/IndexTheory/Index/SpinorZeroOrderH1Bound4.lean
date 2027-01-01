import IndexTheory.Index.SpinorDiracPeetre4
import IndexTheory.Index.SpinorWeakLocalization4
import IndexTheory.Index.SpinorH1ChartDerivatives4
import IndexTheory.Index.SpinorChartCoefficientExtension4

/-! Fixed smooth zero-order bundle maps on the literal original H1 graph. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.ZeroOrderH1
open MeasureTheory Filter Set
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [MeasurableSpace E] in
/-- A fixed smooth compact matrix field has one bound for its value and a
fixed directional derivative, chosen before all input functions. -/
theorem exists_matrix_firstJet_bound (B : E → F →L[ℝ] G)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (v : E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖B x‖ ≤ K ∧ ‖fderiv ℝ B x v‖ ≤ K := by
  obtain ⟨K₀,hK₀⟩ := hBc.exists_bound_of_continuous hB.continuous
  obtain ⟨K₁,hK₁⟩ := (hBc.fderiv_apply ℝ v).exists_bound_of_continuous
    ((hB.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ⟨max (max K₀ K₁) 0,le_max_right _ _, fun x =>
    ⟨(hK₀ x).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hK₁ x).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

/-- The actual product derivative has an L2 bound. No derivative of the input
is assumed to vanish and the two lower-order terms are separately controlled. -/
theorem derivative_matrix_product_toLp_le
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B) (v : E)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x, ‖B x‖ ≤ K ∧ ‖fderiv ℝ B x v‖ ≤ K)
    {u : E → F} (hu : ContDiff ℝ ∞ u)
    (huL : MemLp u 2 μ) (hduL : MemLp (fun x => fderiv ℝ u x v) 2 μ)
    (hprod : MemLp (fun x => fderiv ℝ (fun y => B y (u y)) x v) 2 μ) :
    ‖hprod.toLp _‖ ≤ K * (‖huL.toLp u‖ + ‖hduL.toLp _‖) := by
  have hbnd (x : E) : ‖fderiv ℝ (fun y => B y (u y)) x v‖ ≤
      K * (‖u x‖ + ∑ _ : Unit, ‖fderiv ℝ u x v‖) := by
    rw [fderiv_clm_apply (hB.differentiable (by simp) x) (hu.differentiable (by simp) x)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Fintype.sum_unique]
    calc
      _ ≤ ‖B x (fderiv ℝ u x v)‖ + ‖(fderiv ℝ B x v) (u x)‖ := norm_add_le _ _
      _ ≤ K * ‖fderiv ℝ u x v‖ + K * ‖u x‖ :=
        add_le_add (((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound x).1 (norm_nonneg _)))
          (((fderiv ℝ B x v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound x).2 (norm_nonneg _)))
      _ = _ := by ring
  simpa only [Fintype.sum_unique] using
    Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum hK hprod huL
      (fun _ : Unit => hduL) hbnd

end IndexTheory.Index.ZeroOrderH1

namespace IndexTheory.Index.ZeroOrderH1
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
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
/-- A genuine smooth bundle map with actual smooth local matrix fields is
bounded on the original H1 graph. The hypotheses specify the pointwise
coordinate action and an already bounded L2 map, never an H1 estimate. -/
theorem exists_smooth_map_oldH1_bound
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hT : ∀ s, ‖T s‖ ≤ K₀ * ‖s‖)
    (B : J → EuStd → F →L[ℝ] G)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hBc : ∀ j, HasCompactSupport (B j))
    (hcoord : ∀ s j, chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s)) =
      fun y => B j y (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
      ‖smoothEmbeddingH1 I g ρ a b ha hbW (T s)‖ ≤
        K * ‖smoothEmbeddingH1 I g ρ a b ha hbV s‖ := by
  classical
  choose K hK hb using fun (j : J) (i : Option (Fin (Module.finrank ℝ E))) =>
    exists_matrix_firstJet_bound (B j) (hB j) (hBc j)
      (i.elim 0 (fun k => EuclideanSpace.single k 1))
  have hcoordbound (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
      (ji : J × Option (Fin (Module.finrank ℝ E))) :
      ‖(graphMap I g ρ a b ha hbW (T s)).snd ji‖ ≤
        (2 * K ji.1 ji.2) * ‖smoothEmbeddingH1 I g ρ a b ha hbV s‖ := by
    rcases ji with ⟨j,i⟩
    let u := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
    have hu := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s)
    have huL := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s)
    have hv := HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,none)
    cases i with
    | none =>
      have hout := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) (toSection I _ (T s))
      have hp (y : EuStd) : ‖chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s)) y‖ ≤
          K j none * (‖u y‖ + ∑ _ : Empty, ‖u y‖) := by
        rw [hcoord s j]
        simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using
          ((B j y).le_opNorm (u y)).trans
            (mul_le_mul_of_nonneg_right (hb j none y).1 (norm_nonneg _))
      have hh := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum
        (hK j none) hout huL (fun _ : Empty => huL) hp
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hh
      change ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) (T s)‖ ≤ _
      change ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) (T s)‖ ≤
        K j none * ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) s‖ at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left hv (hK j none)).trans
        (by nlinarith [mul_nonneg (hK j none) (norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hbV s))]))
    | some k =>
      let v : EuStd := EuclideanSpace.single k 1
      have hduL := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) (toSection I _ s) v
      have hout := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) (toSection I _ (T s)) v
      rw [hcoord s j] at hout
      have hh := derivative_matrix_product_toLp_le (hB j) v (hK j (some k))
        (hb j (some k)) hu huL hduL hout
      have hdeq : (fun y => fderiv ℝ (fun z => B j z (u z)) y v) =
          (fun y => fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (T s))) y v) := by
        rw [hcoord s j]
      have hnorm : ‖hout.toLp _‖ =
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) v (toSection I _ (T s))‖ := by
        simp only [derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
        rw [hdeq]
      rw [hnorm] at hh
      have hd := HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hbV s (j,some k)
      change ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) v (toSection I _ (T s))‖ ≤ _
      change ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbW j) v (toSection I _ (T s))‖ ≤
        K j (some k) * (‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) s‖ +
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hbV j) v (toSection I _ s)‖) at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (add_le_add hv hd) (hK j (some k))).trans_eq (by ring))
  refine ⟨K₀ + ∑ ji : J × Option (Fin (Module.finrank ℝ E)), 2 * K ji.1 ji.2,
    add_nonneg hK₀ (Finset.sum_nonneg fun ji _ => mul_nonneg (by norm_num) (hK _ _)),?_⟩
  intro s
  have hN : ‖s‖ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hbV s‖ := by
    have h := inclusion_norm_le I g ρ a b ha hbV (smoothEmbeddingH1 I g ρ a b ha hbV s)
    rw [inclusion_smoothEmbedding, (smoothEmbedding I _).norm_map] at h
    exact h
  have hsum : 0 ≤ ∑ ji, ‖(graphMap I g ρ a b ha hbW (T s)).snd ji‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsqsum := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (fun ji _ => norm_nonneg ((graphMap I g ρ a b ha hbW (T s)).snd ji))
  have hsq := smoothEmbeddingH1_norm_sq I g ρ a b ha hbW (T s)
  have hrough : ‖smoothEmbeddingH1 I g ρ a b ha hbW (T s)‖ ≤
      ‖T s‖ + ∑ ji, ‖(graphMap I g ρ a b ha hbW (T s)).snd ji‖ := by
    nlinarith [norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hbW (T s)),
      norm_nonneg (T s), mul_nonneg (norm_nonneg (T s)) hsum]
  exact hrough.trans ((add_le_add ((hT s).trans (mul_le_mul_of_nonneg_left hN hK₀))
    (Finset.sum_le_sum fun ji _ => hcoordbound s ji)).trans_eq
      (by rw [add_mul, Finset.sum_mul]))
omit [SecondCountableTopology F] [SecondCountableTopology G]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
/-- Extend a proved smooth H1 bound uniquely, retaining the already constructed
original L2 map under the faithful H1 inclusions. -/
theorem exists_unique_completed_map [CompleteSpace G]
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (T₂ : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
      L2Space (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (hT₂ : ∀ s, T₂ (smoothEmbedding I _ s) = smoothEmbedding I _ (T s))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s, ‖smoothEmbeddingH1 I g ρ a b ha hbW (T s)‖ ≤
      K * ‖smoothEmbeddingH1 I g ρ a b ha hbV s‖) :
    ∃! T₁ : H1 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
        H1 (F := G) (V := W) I g ρ a b ha hbW,
      (∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hbV s) =
        smoothEmbeddingH1 I g ρ a b ha hbW (T s)) ∧
      (∀ u, inclusion I g ρ a b ha hbW (T₁ u) = T₂ (inclusion I g ρ a b ha hbV u)) ∧
      ‖T₁‖ ≤ K := by
  let f := (smoothEmbeddingH1 I g ρ a b ha hbW).comp T
  let e := smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hbV
  have hdense : DenseRange e := denseRange_smoothEmbeddingH1 I g ρ a b ha hbV
  have hbnd : ∀ s, ‖f s‖ ≤ K * ‖e s‖ := hbound
  let T₁ := f.extendOfNorm e
  have hT₁ (s) : T₁ (e s) = f s := LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  refine ⟨T₁,⟨hT₁,?_,LinearMap.opNorm_extendOfNorm_le hdense hK hbnd⟩,?_⟩
  · intro u
    apply isClosed_property hdense
      (isClosed_eq ((inclusion I g ρ a b ha hbW).continuous.comp T₁.continuous)
        (T₂.continuous.comp (inclusion I g ρ a b ha hbV).continuous))
    intro s
    change inclusion I g ρ a b ha hbW (T₁ (e s)) = T₂ (inclusion I g ρ a b ha hbV (e s))
    rw [hT₁]
    change inclusion I g ρ a b ha hbW (smoothEmbeddingH1 I g ρ a b ha hbW (T s)) = _
    rw [inclusion_smoothEmbedding,inclusion_smoothEmbedding,hT₂]
  · intro Q hQ
    apply ContinuousLinearMap.ext
    intro u
    apply isClosed_property hdense (isClosed_eq Q.continuous T₁.continuous)
    intro s
    exact (hQ.1 s).trans (hT₁ s).symm

end IndexTheory.Index.ZeroOrderH1


namespace IndexTheory.Index.Spin4.ZeroOrderH1Four
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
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

/-- The literal local matrix of the genuine positive determinant variation. -/
def positiveVariationMatrix (a b : M) (y : EuStd) : positiveSpinors →L[ℝ] negativeSpinors :=
  (Complex.I / 2 : ℂ) • ∑ r : Fin 4,
    (β (chartInverse (I := I) a y)
      (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1))) •
      (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ

def negativeVariationMatrix (a b : M) (y : EuStd) : negativeSpinors →L[ℝ] positiveSpinors :=
  (Complex.I / 2 : ℂ) • ∑ r : Fin 4,
    (β (chartInverse (I := I) a y)
      (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1))) •
      (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
include hq in
set_option backward.isDefEq.respectTransparency false in
theorem contDiffOn_positiveVariationMatrix (a b : M) :
    ContDiffOn ℝ ∞ (positiveVariationMatrix (C := C) g q β a b)
      (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.const_smul
  apply ContDiffAt.sum
  intro r _
  have hc : ContDiffAt ℝ ∞ (fun z => β (chartInverse (I := I) a z)
      (((q (C.indexAt b) (chartInverse (I := I) a z)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1))) y := by
    apply contDiffAt_chartInverse_comp a b (f := fun x => β x
      (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) _ hy
    intro x hx
    exact (contMDiffAt_realOneForm_apply β
      ((hq (C.indexAt b) (EuclideanSpace.single r 1)).contMDiffAt
        ((C.isOpen_baseSet (C.indexAt b)).mem_nhds hx))).contMDiffWithinAt
  exact hc.smul contDiffAt_const

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
include hq in
set_option backward.isDefEq.respectTransparency false in
theorem contDiffOn_negativeVariationMatrix (a b : M) :
    ContDiffOn ℝ ∞ (negativeVariationMatrix (C := C) g q β a b)
      (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.const_smul
  apply ContDiffAt.sum
  intro r _
  have hc : ContDiffAt ℝ ∞ (fun z => β (chartInverse (I := I) a z)
      (((q (C.indexAt b) (chartInverse (I := I) a z)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1))) y := by
    apply contDiffAt_chartInverse_comp a b (f := fun x => β x
      (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) _ hy
    intro x hx
    exact (contMDiffAt_realOneForm_apply β
      ((hq (C.indexAt b) (EuclideanSpace.single r 1)).contMDiffAt
        ((C.isOpen_baseSet (C.indexAt b)).mem_nhds hx))).contMDiffWithinAt
  exact hc.smul contDiffAt_const

private theorem symbolPlus_sum (v : E4) (ψ : positiveSpinors) :
    (∑ j : Fin 4, v j • chiralSymbolPlus (EuclideanSpace.single j 1) ψ) =
      chiralSymbolPlus v ψ := by
  have h := congrArg (positiveSpinorEvaluation ψ) ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  simpa [positiveSpinorEvaluation, chiralSymbolPlus, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h
private theorem symbolMinus_sum (v : E4) (ψ : negativeSpinors) :
    (∑ j : Fin 4, v j • chiralSymbolMinus (EuclideanSpace.single j 1) ψ) =
      chiralSymbolMinus v ψ := by
  have h := congrArg (negativeSpinorEvaluation ψ) ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  simpa [negativeSpinorEvaluation, chiralSymbolMinus, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h

set_option backward.isDefEq.respectTransparency false in
theorem positiveVariationMatrix_chartCoordinates (a b : M) (χ : M → ℝ)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b)) (s : PositiveSmoothL2 C g) :
    chartCoordinatesLinear I a b χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
      fun y => positiveVariationMatrix (C := C) g q β a b y
        (chartCoordinatesLinear I a b χ (toSection I _ s) y) := by
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [show chartCoordinatesLinear I a b χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) y =
        pushed I a (cutoffCoordinates I b χ (toSection I _ (positiveVariationSmooth g q hm hq β s))) y from rfl,
      pushed_apply_of_mem I a _ hy]
    change _ = positiveVariationMatrix (C := C) g q β a b y (pushed I a _ y)
    rw [pushed_apply_of_mem I a _ hy]
    let x := chartInverse (I := I) a y
    by_cases hx : x ∈ tsupport χ
    · have hxb := hχb hx
      simp only [cutoffCoordinates, positiveVariationSmooth_apply,
        map_smul, positiveVariationMatrix, smul_apply, sum_apply]
      change χ x • ((Complex.I / 2 : ℂ) •
        (trivializationAt negativeSpinors C.negativeCore.Fiber b).linearMapAt ℂ x
          (bundleSymbolPlus (C := C) g q x (β x) (toSection I _ s x))) =
        χ x • ((Complex.I / 2 : ℂ) • ∑ r : Fin 4,
          (β x (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single r 1))) • chiralSymbolPlus (EuclideanSpace.single r 1)
              ((trivializationAt positiveSpinors C.positiveCore.Fiber b).linearMapAt ℂ x
                (toSection I _ s x)))
      congr 2
      rw [(trivializationAt negativeSpinors C.negativeCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hxb,
        (trivializationAt positiveSpinors C.positiveCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hxb]
      change (C.negativeCore.localTriv (C.indexAt b) ⟨x,bundleSymbolPlus (C := C) g q x (β x) (toSection I _ s x)⟩).2 = _
      rw [bundleSymbolPlus_localTriv g q hm (C.indexAt b) x hxb, ← symbolPlus_sum]
      simp_rw [metricCovectorSharp_coframe]
      rfl
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [cutoffCoordinates]
      change χ x • _ = positiveVariationMatrix (C := C) g q β a b y (χ x • _)
      simp only [hz, zero_smul, map_zero]
  · change pushed I a _ y = positiveVariationMatrix (C := C) g q β a b y (pushed I a _ y)
    rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy, map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem negativeVariationMatrix_chartCoordinates (a b : M) (χ : M → ℝ)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b)) (s : NegativeSmoothL2 C g) :
    chartCoordinatesLinear I a b χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
      fun y => negativeVariationMatrix (C := C) g q β a b y
        (chartCoordinatesLinear I a b χ (toSection I _ s) y) := by
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [show chartCoordinatesLinear I a b χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) y =
        pushed I a (cutoffCoordinates I b χ (toSection I _ (negativeVariationSmooth g q hm hq β s))) y from rfl,
      pushed_apply_of_mem I a _ hy]
    change _ = negativeVariationMatrix (C := C) g q β a b y (pushed I a _ y)
    rw [pushed_apply_of_mem I a _ hy]
    let x := chartInverse (I := I) a y
    by_cases hx : x ∈ tsupport χ
    · have hxb := hχb hx
      simp only [cutoffCoordinates, negativeVariationSmooth_apply,
        map_smul, negativeVariationMatrix, smul_apply, sum_apply]
      change χ x • ((Complex.I / 2 : ℂ) •
        (trivializationAt positiveSpinors C.positiveCore.Fiber b).linearMapAt ℂ x
          (bundleSymbolMinus (C := C) g q x (β x) (toSection I _ s x))) =
        χ x • ((Complex.I / 2 : ℂ) • ∑ r : Fin 4,
          (β x (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single r 1))) • chiralSymbolMinus (EuclideanSpace.single r 1)
              ((trivializationAt negativeSpinors C.negativeCore.Fiber b).linearMapAt ℂ x
                (toSection I _ s x)))
      congr 2
      rw [(trivializationAt positiveSpinors C.positiveCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hxb,
        (trivializationAt negativeSpinors C.negativeCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hxb]
      change (C.positiveCore.localTriv (C.indexAt b) ⟨x,bundleSymbolMinus (C := C) g q x (β x) (toSection I _ s x)⟩).2 = _
      rw [bundleSymbolMinus_localTriv g q hm (C.indexAt b) x hxb, ← symbolMinus_sum]
      simp_rw [metricCovectorSharp_coframe]
      rfl
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [cutoffCoordinates]
      change χ x • _ = negativeVariationMatrix (C := C) g q β a b y (χ x • _)
      simp only [hz, zero_smul, map_zero]
  · change pushed I a _ y = negativeVariationMatrix (C := C) g q β a b y (pushed I a _ y)
    rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy, map_zero]


omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem compact_cutoff_image (a b : M) (χ : M → ℝ)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b)) :
    IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' tsupport χ) ∧
      ((fun x => toEuclidean (extChartAt I a x)) '' tsupport χ) ⊆
        chartCoefficientDomain (C := C) a b := by
  constructor
  · simpa only [Set.image_image] using
      ((image_extChartAt_compact_subset_target_of_subset (I := I)
        (isClosed_tsupport χ).isCompact hχa).1).image toEuclidean.continuous
  · rintro y ⟨x,hx,rfl⟩
    apply (mem_chartCoefficientDomain (C := C) a b _).mpr
    have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hχa hx
    simp only [ContinuousLinearEquiv.symm_apply_apply, chartInverse, (extChartAt I a).left_inv hxs]
    exact ⟨(extChartAt I a).map_source hxs,hχb hx⟩

/-- A fixed compact extension of the actual variation matrix acts on every
cutoff coordinate exactly; the extension is selected before the section. -/
theorem exists_positiveVariation_compactMatrix (a b : M) (χ : M → ℝ)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : EuStd → positiveSpinors →L[ℝ] negativeSpinors,
      ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ ∀ s : PositiveSmoothL2 C g,
        chartCoordinatesLinear I a b χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
          fun y => B y (chartCoordinatesLinear I a b χ (toSection I _ s) y) := by
  obtain ⟨hK,hKΩ⟩ := compact_cutoff_image (C := C) a b χ hχa hχb
  let B := CoefficientExtension.compactExtension hK (isOpen_chartCoefficientDomain (C := C) a b)
    hKΩ (positiveVariationMatrix (C := C) g q β a b)
  refine ⟨B,CoefficientExtension.contDiff_compactExtension hK _ hKΩ
      (contDiffOn_positiveVariationMatrix g q hq β a b),
    CoefficientExtension.hasCompactSupport_compactExtension hK _ hKΩ _,?_⟩
  intro s
  rw [positiveVariationMatrix_chartCoordinates g q hm hq β a b χ hχb s]
  funext y
  by_cases hy : y ∈ (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ
  · dsimp only [B]
    rw [(CoefficientExtension.compactExtension_eventuallyEq hK _ hKΩ
      (positiveVariationMatrix (C := C) g q β a b)).self_of_nhdsSet hy]
  · have hu : chartCoordinatesLinear I a b χ (toSection I _ s) y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx => hy
        (pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact hχa
          (cutoffCoordinates_tsupport I b χ (toSection I _ s)) hx))
    rw [hu,map_zero,map_zero]

/-- A fixed compact extension of the actual variation matrix acts on every
cutoff coordinate exactly; the extension is selected before the section. -/
theorem exists_negativeVariation_compactMatrix (a b : M) (χ : M → ℝ)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : EuStd → negativeSpinors →L[ℝ] positiveSpinors,
      ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ ∀ s : NegativeSmoothL2 C g,
        chartCoordinatesLinear I a b χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
          fun y => B y (chartCoordinatesLinear I a b χ (toSection I _ s) y) := by
  obtain ⟨hK,hKΩ⟩ := compact_cutoff_image (C := C) a b χ hχa hχb
  let B := CoefficientExtension.compactExtension hK (isOpen_chartCoefficientDomain (C := C) a b)
    hKΩ (negativeVariationMatrix (C := C) g q β a b)
  refine ⟨B,CoefficientExtension.contDiff_compactExtension hK _ hKΩ
      (contDiffOn_negativeVariationMatrix g q hq β a b),
    CoefficientExtension.hasCompactSupport_compactExtension hK _ hKΩ _,?_⟩
  intro s
  rw [negativeVariationMatrix_chartCoordinates g q hm hq β a b χ hχb s]
  funext y
  by_cases hy : y ∈ (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ
  · dsimp only [B]
    rw [(CoefficientExtension.compactExtension_eventuallyEq hK _ hKΩ
      (negativeVariationMatrix (C := C) g q β a b)).self_of_nhdsSet hy]
  · have hu : chartCoordinatesLinear I a b χ (toSection I _ s) y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx => hy
        (pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact hχa
          (cutoffCoordinates_tsupport I b χ (toSection I _ s)) hx))
    rw [hu,map_zero,map_zero]


variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

/-- Both actual smooth determinant-variation maps are bounded in the SAME
original H1 norms, uniformly before the sections. The geometry, compact
matrix extensions and product rule produce the constants. -/
theorem exists_uniform_variationSmooth_oldH1_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)‖ ≤
          K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)‖ ≤
          K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) := by
  obtain ⟨K₀,hK₀,hp,hn⟩ := exists_uniform_variationSmooth_bound g q hm hq β
  choose Bp hBp hBpc hBpcoord using fun j =>
    exists_positiveVariation_compactMatrix g q hm hq β (a j) (b j) (ρ j) (ha j) (hb j)
  choose Bn hBn hBnc hBncoord using fun j =>
    exists_negativeVariation_compactMatrix g q hm hq β (a j) (b j) (ρ j) (ha j) (hb j)
  obtain ⟨Kp,hKp,hpb⟩ := ZeroOrderH1.exists_smooth_map_oldH1_bound I g ρ a b ha hb hb
    (positiveVariationSmooth g q hm hq β) hK₀ hp Bp hBp hBpc (fun s j => hBpcoord j s)
  obtain ⟨Kn,hKn,hnb⟩ := ZeroOrderH1.exists_smooth_map_oldH1_bound I g ρ a b ha hb hb
    (negativeVariationSmooth g q hm hq β) hK₀ hn Bn hBn hBnc (fun s j => hBncoord j s)
  exact ⟨max Kp Kn,hKp.trans (le_max_left _ _),
    fun s => (hpb s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun s => (hnb s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

/-- In particular, the literal Clifford correction of a smooth scalar cutoff
is bounded on original H1, with the same cutoff normalization as weak localization. -/
theorem exists_uniform_cutoffSymbolSmooth_oldH1_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)‖ ≤
          K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) := by
  obtain ⟨K,hK,hp,hn⟩ := exists_uniform_variationSmooth_oldH1_bound g q hm hq
    (cutoffDifferential hχ) ρ a b ha hb
  refine ⟨‖(-2 * Complex.I : ℂ)‖ * K,mul_nonneg (norm_nonneg _) hK,?_,?_⟩
  · intro s
    change ‖smoothEmbeddingH1 I g ρ a b ha hb
      ((-2 * Complex.I : ℂ) • positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤ _
    rw [map_smul,norm_smul]
    exact (mul_le_mul_of_nonneg_left (hp s) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  · intro s
    change ‖smoothEmbeddingH1 I g ρ a b ha hb
      ((-2 * Complex.I : ℂ) • negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)‖ ≤ _
    rw [map_smul,norm_smul]
    exact (mul_le_mul_of_nonneg_left (hn s) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm


open HermitianScalarMultiplier BundleDiracComposition4 WeakDirac4

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Actual scalar multiplication is bounded on the original chiral H1 spaces.
The reference Peetre theorem and the genuine cutoff commutator supply this
bound; no new H1 norm or scalar-multiplier boundedness premise is introduced. -/
theorem exists_uniform_smoothMultiplier_oldH1_bound {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)‖ ≤
          K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  obtain ⟨P,hP,hp,hn⟩ := DiracPeetre4.simultaneous_reference_smooth_Peetre g q hm hq ρ a b ha hb
  obtain ⟨M₀,hM₀⟩ := (isCompact_range hχ.continuous.abs).bddAbove
  let B := max M₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hχB : ∀ x, |χ x| ≤ B := fun x => (hM₀ (mem_range_self x)).trans (le_max_left _ _)
  obtain ⟨Kc,hKc,hcp,hcn⟩ := exists_uniform_cutoffSymbolSmooth_oldH1_bound g q hm hq ρ a b ha hb hχ
  obtain ⟨Dp,hDp,hDpbound⟩ := DiracChartEstimate4.exists_norm_positiveTestOperator_le_H1 A g q hm R ρ a b ha hb
  obtain ⟨Dn,hDn,hDnbound⟩ := DiracChartEstimate4.exists_norm_negativeTestOperator_le_H1 A g q hm R ρ a b ha hb
  let D := max Dp Dn
  have hD : 0 ≤ D := hDp.trans (le_max_left _ _)
  refine ⟨P * (B + B * D + Kc),mul_nonneg hP (add_nonneg (add_nonneg hB (mul_nonneg hB hD)) hKc),?_,?_⟩
  · intro s
    have hs := ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb s
    have hc := (ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb
      (positiveCutoffSymbolSmooth g q hm hq hχ s)).trans (hcp s)
    have hd := (hDpbound s).trans (mul_le_mul_of_nonneg_right (le_max_left Dp Dn) (norm_nonneg _))
    have hms := norm_smoothMultiplier_le I (riemannianVolumeMeasure I M g) hχ B hB hχB s
    have hmd := norm_smoothMultiplier_le I (riemannianVolumeMeasure I M g) hχ B hB hχB
      (positiveTestOperator A g q hm R s)
    have hh := hp (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)
    rw [(positiveSmoothEmbedding C g).norm_map,(negativeSmoothEmbedding C g).norm_map,
      positiveTestOperator_cutoff g q hm hq hχ A R] at hh
    have hi := norm_add_le
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveTestOperator A g q hm R s))
      (positiveCutoffSymbolSmooth g q hm hq hχ s)
    have hsum := add_le_add (hms.trans (mul_le_mul_of_nonneg_left hs hB))
      (hi.trans (add_le_add (hmd.trans (mul_le_mul_of_nonneg_left hd hB)) hc))
    exact hh.trans ((mul_le_mul_of_nonneg_left hsum hP).trans_eq (by dsimp only [D]; ring))
  · intro s
    have hs := ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb s
    have hc := (ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb
      (negativeCutoffSymbolSmooth g q hm hq hχ s)).trans (hcn s)
    have hd := (hDnbound s).trans (mul_le_mul_of_nonneg_right (le_max_right Dp Dn) (norm_nonneg _))
    have hms := norm_smoothMultiplier_le I (riemannianVolumeMeasure I M g) hχ B hB hχB s
    have hmd := norm_smoothMultiplier_le I (riemannianVolumeMeasure I M g) hχ B hB hχB
      (negativeTestOperator A g q hm R s)
    have hh := hn (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)
    rw [(negativeSmoothEmbedding C g).norm_map,(positiveSmoothEmbedding C g).norm_map,
      negativeTestOperator_cutoff g q hm hq hχ A R] at hh
    have hi := norm_add_le
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeTestOperator A g q hm R s))
      (negativeCutoffSymbolSmooth g q hm hq hχ s)
    have hsum := add_le_add (hms.trans (mul_le_mul_of_nonneg_left hs hB))
      (hi.trans (add_le_add (hmd.trans (mul_le_mul_of_nonneg_left hd hB)) hc))
    exact hh.trans ((mul_le_mul_of_nonneg_left hsum hP).trans_eq (by dsimp only [D]; ring))

set_option backward.isDefEq.respectTransparency false in
/-- Unique completed fixed smooth variation map on the SAME old H1,
with the literal original L2 commuting diagram and a uniform operator bound. -/
theorem exists_unique_positiveVariationH1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T :
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g, T (smoothEmbeddingH1 I g ρ a b ha hb s) =
        smoothEmbeddingH1 I g ρ a b ha hb (positiveVariationSmooth g q hm hq β s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (T u) =
        positiveVariationL2 g q hm hq β (inclusion I g ρ a b ha hb u)) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,hp,_⟩ := exists_uniform_variationSmooth_oldH1_bound g q hm hq β ρ a b ha hb
  exact ⟨K,hK,ZeroOrderH1.exists_unique_completed_map I g ρ a b ha hb hb
    (positiveVariationSmooth g q hm hq β) (positiveVariationL2 g q hm hq β) (positiveVariationL2_smooth g q hm hq β) hK hp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Unique completed fixed smooth variation map on the SAME old H1,
with the literal original L2 commuting diagram and a uniform operator bound. -/
theorem exists_unique_negativeVariationH1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T :
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g, T (smoothEmbeddingH1 I g ρ a b ha hb s) =
        smoothEmbeddingH1 I g ρ a b ha hb (negativeVariationSmooth g q hm hq β s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (T u) =
        negativeVariationL2 g q hm hq β (inclusion I g ρ a b ha hb u)) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,_,hp⟩ := exists_uniform_variationSmooth_oldH1_bound g q hm hq β ρ a b ha hb
  exact ⟨K,hK,ZeroOrderH1.exists_unique_completed_map I g ρ a b ha hb hb
    (negativeVariationSmooth g q hm hq β) (negativeVariationL2 g q hm hq β) (negativeVariationL2_smooth g q hm hq β) hK hp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Unique completed fixed smooth cutoffsymbol map on the SAME old H1,
with the literal original L2 commuting diagram and a uniform operator bound. -/
theorem exists_unique_positiveCutoffSymbolH1 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T :
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g, T (smoothEmbeddingH1 I g ρ a b ha hb s) =
        smoothEmbeddingH1 I g ρ a b ha hb (positiveCutoffSymbolSmooth g q hm hq hχ s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (T u) =
        positiveCutoffSymbolL2 g q hm hq hχ (inclusion I g ρ a b ha hb u)) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,hp,_⟩ := exists_uniform_cutoffSymbolSmooth_oldH1_bound g q hm hq ρ a b ha hb hχ
  exact ⟨K,hK,ZeroOrderH1.exists_unique_completed_map I g ρ a b ha hb hb
    (positiveCutoffSymbolSmooth g q hm hq hχ) (positiveCutoffSymbolL2 g q hm hq hχ) (positiveCutoffSymbolL2_smooth g q hm hq hχ) hK hp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Unique completed fixed smooth cutoffsymbol map on the SAME old H1,
with the literal original L2 commuting diagram and a uniform operator bound. -/
theorem exists_unique_negativeCutoffSymbolH1 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T :
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g, T (smoothEmbeddingH1 I g ρ a b ha hb s) =
        smoothEmbeddingH1 I g ρ a b ha hb (negativeCutoffSymbolSmooth g q hm hq hχ s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (T u) =
        negativeCutoffSymbolL2 g q hm hq hχ (inclusion I g ρ a b ha hb u)) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,_,hp⟩ := exists_uniform_cutoffSymbolSmooth_oldH1_bound g q hm hq ρ a b ha hb hχ
  exact ⟨K,hK,ZeroOrderH1.exists_unique_completed_map I g ρ a b ha hb hb
    (negativeCutoffSymbolSmooth g q hm hq hχ) (negativeCutoffSymbolL2 g q hm hq hχ) (negativeCutoffSymbolL2_smooth g q hm hq hχ) hK hp⟩

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Unique completed fixed smooth scalar map on the SAME old H1,
with the literal original L2 commuting diagram and a uniform operator bound. -/
theorem exists_unique_positiveScalarH1 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T :
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g, T (smoothEmbeddingH1 I g ρ a b ha hb s) =
        smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (T u) =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb u)) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,hp,_⟩ := exists_uniform_smoothMultiplier_oldH1_bound g q hm hq ρ a b ha hb hχ
  exact ⟨K,hK,ZeroOrderH1.exists_unique_completed_map I g ρ a b ha hb hb
    (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ) (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (multiplierL2_smooth I (riemannianVolumeMeasure I M g) hχ) hK hp⟩

include q hm hq in
set_option backward.isDefEq.respectTransparency false in
/-- Unique completed fixed smooth scalar map on the SAME old H1,
with the literal original L2 commuting diagram and a uniform operator bound. -/
theorem exists_unique_negativeScalarH1 {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T :
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g, T (smoothEmbeddingH1 I g ρ a b ha hb s) =
        smoothEmbeddingH1 I g ρ a b ha hb (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (T u) =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion I g ρ a b ha hb u)) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,_,hp⟩ := exists_uniform_smoothMultiplier_oldH1_bound g q hm hq ρ a b ha hb hχ
  exact ⟨K,hK,ZeroOrderH1.exists_unique_completed_map I g ρ a b ha hb hb
    (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ) (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (multiplierL2_smooth I (riemannianVolumeMeasure I M g) hχ) hK hp⟩

end IndexTheory.Index.Spin4.ZeroOrderH1Four
