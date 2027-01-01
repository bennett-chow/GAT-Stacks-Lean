import IndexTheory.Index.FullExteriorPhysicalUpper4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FullExteriorH1Upper4
open FullExteriorFrame4
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Manifold Spin4.WeakLocalization4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)


open CovectorFirstDerivativeFrame4 MetricCovectorFiniteFrame4 ActualCoulombFrameFormula4
  CoulombCutoffCommutator4 HermitianSectionChartL2 HermitianSectionLocalL2
open Spin4.DiracChartEstimate4
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


open MeasureTheory FullExteriorChartUpper4 CoulombCutoffSupport4
open DifferentialGeometry.Integral.Measure HermitianSectionL2
open scoped ENNReal
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g


open HermitianSectionH1 CodifferentialPairing
/-- The original physical smooth full exterior derivative as a real linear map into its actual L2 completion. -/
def fullExteriorSmoothL2 : SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g) :=
  ((smoothEmbedding I (riemannianVolumeMeasure I M g)).toLinearMap.restrictScalars ℝ).comp
    (fullExteriorLinear C g q hm hq)

/-- The actual named full exterior derivative is bounded by the literal original covector H1
graph norm. The finite defining partition and all chart constants are
constructed before the smooth coefficient; no H4 or lower estimate is used. -/
theorem exists_original_fullExterior_H1_bound {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖fullExteriorSmoothL2 C g q hm hq α‖ ≤ K₀ * ‖MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb α‖ := by
  classical
  choose B hB hbound using fun j => FullExteriorPhysicalUpper4.exists_original_cutoff_fullExterior_L2_bound C g q hm hq Q (a j) (b j) (ρ j) (ha j) (hb j)
  let N : ℝ := 1 + (Module.finrank ℝ R4 : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨∑ j, B j * N,Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) hN),?_⟩
  intro α
  let s := Q.fromRealForm α
  have hnorm : ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ =
      ‖MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb α‖ := rfl
  have hchart (j : J) :
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ R4),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) s‖ ≤
        N * ‖MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb α‖ := by
    have hv := HermitianSectionRellich.graph_coordinate_norm_le (F := C4)
      (V := Q.complexCore.Fiber) I g ρ a b ha hb s (j, none)
    have hd (k : Fin (Module.finrank ℝ R4)) :=
      HermitianSectionRellich.graph_coordinate_norm_le (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a b ha hb s (j, some k)
    calc
      _ ≤ ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ +
          ∑ _k : Fin (Module.finrank ℝ R4),
            ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ :=
        add_le_add hv (Finset.sum_le_sum (fun k _ => hd k))
      _ = _ := by
        rw [hnorm]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,N]
        ring
  have hsum : (∑ j, ρ j • α) = α := sum_partition_smul ρ α
  calc
    _ = ‖∑ j, fullExteriorSmoothL2 C g q hm hq (ρ j • α)‖ := by rw [← map_sum, hsum]
    _ ≤ ∑ j, ‖fullExteriorSmoothL2 C g q hm hq (ρ j • α)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (B j * N) * ‖MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb α‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j α).trans ((mul_le_mul_of_nonneg_left (hchart j) (hB j)).trans_eq
        (mul_assoc (B j) N _).symm)
    _ = _ := (Finset.sum_mul _ _ _).symm

end IndexTheory.Index.FullExteriorH1Upper4
#print axioms IndexTheory.Index.FullExteriorH1Upper4.exists_original_fullExterior_H1_bound
#lint- only unusedArguments simpNF synTaut
