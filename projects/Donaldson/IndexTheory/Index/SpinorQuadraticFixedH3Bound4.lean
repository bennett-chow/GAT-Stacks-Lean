import IndexTheory.Index.SpinorQuadraticSmoothSection4
import IndexTheory.Index.SpinorZeroOrderH3Bound4

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.QuadraticFixedH3Bound4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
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
  [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def smoothPolarized (s t : PositiveSmoothL2 C g) :
    SmoothL2 (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g) :=
  polarized C g q hm hq s t

omit [I.Boundaryless] in
private theorem norm_polarized_le (s : PositiveSmoothL2 C g) (A : ℝ) (hA : 0 ≤ A)
    (hs : ∀ x, ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ≤ A) (t : PositiveSmoothL2 C g) :
    ‖smoothPolarized g q hm hq s t‖ ≤ (‖polarization‖ * A) * ‖t‖ := by
  let μ := riemannianVolumeMeasure I M g
  let u := smoothPolarized g q hm hq s t
  have hu : Integrable (fun x => ‖toSection I μ u x‖ ^ 2) μ := by
    apply (integrable_inner I μ u u).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have ht : Integrable (fun x => ‖toSection I μ t x‖ ^ 2) μ := by
    apply (integrable_inner I μ t t).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hbnd (x : M) : ‖toSection I μ u x‖ ≤ (‖polarization‖ * A) * ‖toSection I μ t x‖ := by
    change ‖polarized C g q hm hq s t x‖ ≤ _
    rw [polarized_apply]
    exact (polarization_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs x) (norm_nonneg polarization)) (norm_nonneg (toSection I μ t x)))
  have hi : (∫ x, ‖toSection I μ u x‖ ^ 2 ∂μ) ≤
      ∫ x, (‖polarization‖ * A)^2 * ‖toSection I μ t x‖ ^ 2 ∂μ := by
    apply integral_mono hu (ht.const_mul _)
    intro x
    exact (pow_le_pow_left₀ (norm_nonneg _) (hbnd x) 2).trans_eq (mul_pow _ _ _)
  have htNorm := norm_smoothEmbedding_sq I μ t
  have huNorm := norm_smoothEmbedding_sq I μ u
  rw [LinearIsometry.norm_map] at htNorm huNorm
  rw [integral_const_mul, ← htNorm, ← huNorm] at hi
  apply (sq_le_sq₀ (norm_nonneg u) (mul_nonneg (mul_nonneg (norm_nonneg polarization) hA) (norm_nonneg t))).mp
  exact hi.trans_eq (mul_pow _ _ _).symm

/-- For a fixed genuine smooth spinor, actual polarization is bounded on the
original H3 in its second slot. The constant precedes the variable spinor. -/
theorem exists_fixed_smooth_H3_bound
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (s : PositiveSmoothL2 C g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : PositiveSmoothL2 C g,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb (polarized C g q hm hq s t)‖ ≤
      K * ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖ := by
  classical
  have hSupBound := (HasCompactSupport.of_compactSpace
    (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖)).exists_bound_of_continuous
    (HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous)
  let S := hSupBound.choose
  have hS := hSupBound.choose_spec
  let A : ℝ := max S 0
  have hA : 0 ≤ A := le_max_right _ _
  have hSup (x : M) : ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ≤ A :=
    (show ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ≤ S by
      simpa only [S, norm_norm] using hS x).trans (le_max_left _ _)
  have hη (j : J) := exists_nested_chart_identity C g q hm hq
    (a j) (b j) (ρ j) (ha j) (hb j)
  let η (j : J) := (hη j).choose
  let B (j : J) (y : EuStd) : positiveSpinors →L[ℝ] C6 :=
    polarization (chartCoordinatesLinear I (a j) (b j) (η j) s y)
  have hBs (j : J) : ContDiff ℝ ∞ (B j) :=
    polarization.contDiff.comp (chartCoordinates_contDiff I (a j) (b j)
      (η j).contMDiff (hη j).choose_spec.1 (hη j).choose_spec.2.1 s)
  have hBc (j : J) : HasCompactSupport (B j) :=
    (chartCoordinates_hasCompactSupport I (a j) (b j) (hη j).choose_spec.1 s).comp_left
      polarization.map_zero
  exact ZeroOrderH3.exists_smooth_map_H3_bound (F := positiveSpinors)
    (G := C6) (V := C.positiveCore.Fiber) (W := (complexCore C).Fiber)
    I g ρ a b ha hb hb (fun t => polarized C g q hm hq s t)
    (mul_nonneg (norm_nonneg polarization) hA)
    (norm_polarized_le g q hm hq s A hA hSup) B hBs hBc
    (fun t j => (hη j).choose_spec.2.2.2.2 s t)

end IndexTheory.Index.Spin4.QuadraticFixedH3Bound4
