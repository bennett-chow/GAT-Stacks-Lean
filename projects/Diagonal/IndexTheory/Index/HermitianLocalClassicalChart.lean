import IndexTheory.Index.HermitianFiniteClassicalChart
import IndexTheory.Index.HermitianSectionChartAE
import IndexTheory.Index.HermitianSectionH5
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.HermitianLocalClassicalChart
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F] [CompleteSpace F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)


omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [SecondCountableTopology F] [CompleteSpace F] in
private theorem pushed_variable_smul (c : M) (χ : M → ℝ) (f : M → F) (y : EuStd) :
    pushed I c (fun x => χ x • f x) y = pushed I c χ y • pushed I c f y := by
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · simp only [pushed_apply_of_mem I c _ hy]
  · simp only [pushed_apply_of_notMem I c _ hy, zero_smul]

omit [FiniteDimensional ℝ F] in
/-- Local unweighting is ONLY on the open nonzero-cutoff set. The original
completed L2 chart identity supplies the genuine AE local representative. -/
theorem unweight_original_chart {n : ℕ}
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (v : EuStd → F) (hv : ContDiff ℝ n v)
    (hae : v =ᵐ[volume] (chartL2 (F := F) (V := V) I g c d hχ hc hd u : EuStd → F)) :
    IsOpen {y : EuStd | pushed I c χ y ≠ 0} ∧
      ∃ w : EuStd → F,
        ContDiffOn ℝ n w {y : EuStd | pushed I c χ y ≠ 0} ∧
        (∀ᵐ y ∂(volume : Measure EuStd), pushed I c χ y ≠ 0 →
          w y = pushed I c
            (HermitianSectionLocalL2.localL2 (F := F) (V := V)
              I (riemannianVolumeMeasure I M g) d u) y) := by
  have hχs : ContDiff ℝ ∞ (pushed I c χ) :=
    contDiff_pushed I c (isClosed_tsupport χ).isCompact hc (Subset.refl _) hχ
  have hn : ContDiff ℝ n (pushed I c χ) := hχs.of_le (by simp)
  refine ⟨isOpen_ne.preimage hχs.continuous,
    (fun y => (pushed I c χ y)⁻¹ • v y),
    (hn.contDiffOn.inv (fun _ hy => hy)).smul hv.contDiffOn, ?_⟩
  filter_upwards [hae, HermitianSectionChartAE.chartL2_ae I g c d hχ hc hd u] with y hy hz
  intro hne
  rw [hy,hz,pushed_variable_smul I c χ]
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]

omit [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [Fintype J] in
/-- Every point is covered by one of the actual open nonzero defining charts.
This chooses a cutoff using the original partition, independently of u. -/
theorem defining_nonzero_cover
    (hchart : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source) (x : M) :
    ∃ j : J, ρ j x ≠ 0 ∧
      pushed I (a j) (ρ j) (toEuclidean (extChartAt I (a j) x)) ≠ 0 := by
  obtain ⟨j,hj⟩ := ρ.exists_pos_of_mem (mem_univ x)
  have hne : ρ j x ≠ 0 := ne_of_gt hj
  have hxs : x ∈ (extChartAt I (a j)).source := by
    simpa only [extChartAt_source] using hchart j (subset_closure hne)
  refine ⟨j,hne,?_⟩
  rw [pushed_apply_of_mem I (a j) (ρ j)
    (show toEuclidean (extChartAt I (a j) x) ∈ chartTargetEuclid (I := I) (a j) from
      ⟨extChartAt I (a j) x,(extChartAt I (a j)).map_source hxs,rfl⟩),
    ContinuousLinearEquiv.symm_apply_apply,(extChartAt I (a j)).left_inv hxs]
  exact hne
/-- Actual original H4 has an unweighted C1 local coordinate on each
open nonzero defining cutoff domain, AE equal to its original localL2 chart.
This is a local statement, with no intrinsic overlap gluing claim. -/
theorem exists_original_H4_local_C1
    (hdim : Module.finrank ℝ E = 4) (j : J)
    (u : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :
    IsOpen {y : EuStd | pushed I (a j) (ρ j) y ≠ 0} ∧
      ∃ w : EuStd → F,
        ContDiffOn ℝ 1 w {y : EuStd | pushed I (a j) (ρ j) y ≠ 0} ∧
        (∀ᵐ y ∂(volume : Measure EuStd), pushed I (a j) (ρ j) y ≠ 0 →
          w y = pushed I (a j)
            (HermitianSectionLocalL2.localL2 (F := F) (V := V)
              I (riemannianVolumeMeasure I M g) (b j)
              (HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hb u)) y) := by
  have h := HermitianFiniteClassicalChart.exists_actual_defining_H4_C1_chart
    (F := F) (V := V) I g ρ a b ha hb hdim j
  exact unweight_original_chart (F := F) (V := V) I g (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j)
    (HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hb u)
    (h.choose u) (h.choose_spec.2.2 u).1 (h.choose_spec.2.2 u).2

/-- Actual original H5 has an unweighted C2 local coordinate on each
open nonzero defining cutoff domain, AE equal to its original localL2 chart.
This is a local statement, with no intrinsic overlap gluing claim. -/
theorem exists_original_H5_local_C2
    (hdim : Module.finrank ℝ E = 4) (j : J)
    (u : HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb) :
    IsOpen {y : EuStd | pushed I (a j) (ρ j) y ≠ 0} ∧
      ∃ w : EuStd → F,
        ContDiffOn ℝ 2 w {y : EuStd | pushed I (a j) (ρ j) y ≠ 0} ∧
        (∀ᵐ y ∂(volume : Measure EuStd), pushed I (a j) (ρ j) y ≠ 0 →
          w y = pushed I (a j)
            (HermitianSectionLocalL2.localL2 (F := F) (V := V)
              I (riemannianVolumeMeasure I M g) (b j)
              (HermitianSectionH5.inclusion (F := F) (V := V) I g ρ a b ha hb u)) y) := by
  have h := HermitianFiniteClassicalChart.exists_actual_defining_H5_C2_chart
    (F := F) (V := V) I g ρ a b ha hb hdim j
  exact unweight_original_chart (F := F) (V := V) I g (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j)
    (HermitianSectionH5.inclusion (F := F) (V := V) I g ρ a b ha hb u)
    (h.choose u) (h.choose_spec.2.2 u).1 (h.choose_spec.2.2 u).2

end IndexTheory.Index.HermitianLocalClassicalChart
#lint- only unusedArguments simpNF synTaut
