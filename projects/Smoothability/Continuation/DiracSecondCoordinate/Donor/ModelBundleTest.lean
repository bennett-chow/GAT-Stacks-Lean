import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Selected literal chart-derivative producers; no higher Sobolev carrier assumed. -/
noncomputable section
namespace IndexTheory.Index.Spin4.WeakChartTranspose4
open Bundle Filter Set Manifold DifferentialGeometry
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

section ModelTests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual base-chart pullback, extended by zero outside its source. -/
def modelTestPullback (a : M) (ψ : E → F) (x : M) : F := by
  classical
  exact if x ∈ (extChartAt I a).source then ψ (extChartAt I a x) else 0

omit [IsManifold I ∞ M] [T2Space M] [NormedSpace ℝ F] in
theorem modelTestPullback_apply (a : M) (ψ : E → F) {x : M}
    (hx : x ∈ (extChartAt I a).source) :
    modelTestPullback (I := I) a ψ x = ψ (extChartAt I a x) := by
  unfold modelTestPullback
  exact ite_eq_left hx

omit [IsManifold I ∞ M] [T2Space M] [NormedSpace ℝ F] in
theorem isCompact_modelTest_supportImage (a : M) {ψ : E → F}
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target) :
    IsCompact ((extChartAt I a).symm '' tsupport ψ) :=
  hψc.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hψt)

omit [IsManifold I ∞ M] [NormedSpace ℝ F] in
theorem modelTestPullback_tsupport (a : M) {ψ : E → F}
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target) :
    tsupport (modelTestPullback (I := I) a ψ) ⊆ (extChartAt I a).symm '' tsupport ψ := by
  apply closure_minimal _ (isCompact_modelTest_supportImage a hψc hψt).isClosed
  intro x hx
  by_cases hs : x ∈ (extChartAt I a).source
  · refine ⟨extChartAt I a x, subset_tsupport ψ ?_, (extChartAt I a).left_inv hs⟩
    simpa only [Function.mem_support, modelTestPullback_apply a ψ hs] using hx
  · exact (hx (by unfold modelTestPullback; exact ite_eq_right hs)).elim

theorem modelTestPullback_contMDiff (a : M) {ψ : E → F}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target) :
    ContMDiff I 𝓘(ℝ, F) ∞ (modelTestPullback (I := I) a ψ) := by
  apply contMDiff_of_tsupport
  intro x hx
  obtain ⟨z,hz,rfl⟩ := modelTestPullback_tsupport a hψc hψt hx
  have hs := (extChartAt I a).map_target (hψt hz)
  have hchart := (contMDiffOn_extChartAt (I := I) (n := ∞) (x := a)).contMDiffAt
    ((chartAt H a).open_source.mem_nhds (by simpa only [extChartAt_source] using hs))
  apply (hψ.contMDiff.contMDiffAt.comp _ hchart).congr_of_eventuallyEq
  filter_upwards [(chartAt H a).open_source.mem_nhds
    (by simpa only [extChartAt_source] using hs)] with y hy
  exact modelTestPullback_apply a ψ (by simpa only [extChartAt_source] using hy)

omit [IsManifold I ∞ M] [T2Space M] [NormedSpace ℝ F] in
theorem modelTestPullback_inverseChart (a : M) {ψ : E → F} {z : E}
    (hz : z ∈ (extChartAt I a).target) :
    modelTestPullback (I := I) a ψ ((extChartAt I a).symm z) = ψ z := by
  rw [modelTestPullback_apply a ψ ((extChartAt I a).map_target hz),
    (extChartAt I a).right_inv hz]
end ModelTests

section BundleTests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

def bundleTestFunction (a b : M) (ψ : E → F) (x : M) : V x :=
  (trivializationAt F V b).symmL ℝ x (modelTestPullback (I := I) a ψ x)

omit [IsManifold I ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
theorem bundleTestFunction_tsupport (a b : M) (ψ : E → F) :
    tsupport (fun x => ‖bundleTestFunction (V := V) (I := I) a b ψ x‖) ⊆
      tsupport (modelTestPullback (I := I) a ψ) := by
  apply closure_mono
  intro x hx
  change modelTestPullback (I := I) a ψ x ≠ 0
  intro hz
  apply hx
  simp only [bundleTestFunction, hz, map_zero, norm_zero]

theorem bundleTestFunction_contMDiff (a b : M) {ψ : E → F}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x =>
      (⟨x,bundleTestFunction (V := V) (I := I) a b ψ x⟩ : TotalSpace F V)) := by
  have hu := modelTestPullback_contMDiff a hψ hψc hψt
  have hs := (modelTestPullback_tsupport a hψc hψt).trans hψb
  intro x
  by_cases hx : x ∈ tsupport (modelTestPullback (I := I) a ψ)
  · apply ((trivializationAt F V b).contMDiffAt_section_iff (hs hx)).mpr
    apply hu.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(trivializationAt F V b).open_baseSet.mem_nhds (hs hx)] with y hy
    simp only [bundleTestFunction]
    simpa only [(trivializationAt F V b).continuousLinearMapAt_apply_of_mem (R := ℝ) hy] using
      (trivializationAt F V b).continuousLinearMapAt_symmL (R := ℝ) hy
        (modelTestPullback (I := I) a ψ y)
  · apply (0 : ContMDiffSection I F ∞ V).contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    congr 1
    simp only [bundleTestFunction, hy, Pi.zero_apply, map_zero]
    rfl

/-- A genuine original smooth section constructed from a compactly supported
Euclidean test; its support hypotheses are local chart membership only. -/
def bundleTest (a b : M) (ψ : E → F) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) :
    ContMDiffSection I F ∞ V :=
  ⟨bundleTestFunction a b ψ, bundleTestFunction_contMDiff a b hψ hψc hψt hψb⟩

theorem bundleTest_tsupport (a b : M) (ψ : E → F) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) :
    tsupport (fun x => ‖bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb x‖) ⊆
      (extChartAt I a).symm '' tsupport ψ :=
  (bundleTestFunction_tsupport a b ψ).trans (modelTestPullback_tsupport a hψc hψt)

theorem bundleTest_coordinates (a b : M) (ψ : E → F) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet)
    {x : M} (hx : x ∈ (trivializationAt F V b).baseSet) :
    (trivializationAt F V b ⟨x,bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb x⟩).2 =
      modelTestPullback (I := I) a ψ x := by
  change (trivializationAt F V b ⟨x,(trivializationAt F V b).symmL ℝ x
    (modelTestPullback (I := I) a ψ x)⟩).2 = _
  simpa only [(trivializationAt F V b).continuousLinearMapAt_apply_of_mem (R := ℝ) hx] using
    (trivializationAt F V b).continuousLinearMapAt_symmL (R := ℝ) hx
      (modelTestPullback (I := I) a ψ x)

end BundleTests

end IndexTheory.Index.Spin4.WeakChartTranspose4
