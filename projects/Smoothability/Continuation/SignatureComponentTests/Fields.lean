import Continuation.SignatureComponentTests.Fiber
import Continuation.SignatureCurvaturePotential.InnerRegularity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth metric evaluation tests agreeing with actual chart components on compact patches. -/
noncomputable section
open Bundle Riemannian.Tensor Set Filter DifferentialGeometry.Tensor.Multilinear
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem smooth_inner_vectors (g : SmoothRiemannianMetric I M) (x : M)
    (V W : (y : M) → TangentSpace I y)
    (hV : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun y => TotalSpace.mk' E y (V y)) x)
    (hW : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun y => TotalSpace.mk' E y (W y)) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => g.inner y (V y) (W y)) x := by
  have hg : ContMDiffAt I (I.prod 𝓘(ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (g.inner y (V y) (W y))) x :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) g.contMDiff.contMDiffAt hV hW
  exact (contMDiffAt_totalSpace.mp hg).2

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- A smooth tensor field which observes evaluation on a tuple of smooth vector fields. -/
def metricEvaluationTestField (g : SmoothRiemannianMetric I M) {k : ℕ}
    (X : Fin k → (x : M) → TangentSpace I x)
    (hX : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (X j x))) :
    Tensor0SField ∞ k (I := I) (M := M) := by
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) k
  refine ⟨fun x => metricEvaluationTest g (fun j => X j x), ?_⟩
  let b := Module.finBasis ℝ E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ b _).mpr fun σ a => ?_
  rw [show (fun x => _) = (fun x => (metricEvaluationTest g (fun j => X j x))
    (fun j => (trivializationAt E (TangentSpace I) a).symmL ℝ x (b (σ j)))) by
      funext x
      rw [continuousMultilinearMap_basis_repr]
      rfl]
  let e := trivializationAt E (TangentSpace I) a
  have hn : e.baseSet ∈ 𝓝 a := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)
  have h (j : Fin k) : ContMDiffAt I 𝓘(ℝ) ∞
      (fun x => g.inner x (X j x) (chartLocalFrame (I := I) a (σ j) x)) a :=
    smooth_inner_vectors g a _ _ (hX j).contMDiffAt
      ((contMDiffOn_chartLocalFrame (I := I) (n := ∞) a _).contMDiffAt hn)
  have hp := contMDiffAt_finsetProd fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => h j
  apply hp.congr_of_eventuallyEq
  filter_upwards [hn] with x hx
  rw [metricEvaluationTest_apply]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  rw [chartLocalFrame_def, e.localFrame_apply_of_mem_baseSet _ hx]
  change e.symmL ℝ x (b (σ j)) = (e.linearEquivAt ℝ x hx).symm (b (σ j))
  rw [e.symmL_apply hx, e.linearEquivAt_symm_apply]

/-- A global test field reads any prescribed ordered component on the whole compact patch. -/
theorem exists_metricChartComponentTest [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    {k : ℕ} (σ : Fin k → Fin (Module.finrank ℝ E)) :
    ∃ B : Tensor0SField ∞ k (I := I) (M := M), ∀ x ∈ K, ∀ A : Tensor0SSpace k I x,
      inner0S g x k A (B x) = A (fun j => chartLocalFrame (I := I) a (σ j) x) := by
  let e := trivializationAt E (TangentSpace I) a
  obtain ⟨ρ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    (n := ⊤) e.open_baseSet.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.mpr ha)
  have hsupport : tsupport (ρ : M → ℝ) ⊆ e.baseSet := by
    intro x hx
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero.filter_mono (nhds_le_nhdsSet h))) hx
  let X := fun j (x : M) => ρ x • chartLocalFrame (I := I) a (σ j) x
  have hX (j : Fin k) : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (X j x)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hsupport
      (contMDiffOn_chartLocalFrame (I := I) (n := ∞) a (σ j))
  refine ⟨metricEvaluationTestField g X hX, fun x hx A => ?_⟩
  change inner0S g x k A (metricEvaluationTest g (fun j => X j x)) = _
  rw [inner0S_metricEvaluationTest]
  simp only [X, hone.self_of_nhdsSet x hx, one_smul]

end DifferentialGeometry.Tensor0SBundle
