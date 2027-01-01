import Continuation.DiracRadialUniqueness.ConnectionUniqueness
import Continuation.DeterminantCurvature.Chart.CovariantDerivative

/-! Uniqueness of weighted radial transport on the original smooth vector bundle. -/
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] in
private theorem contDiffAt_sectionCoordinates
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f 0) (he : f 0 ∈ e.baseSet)
    {σ : ∀ y, B y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) (f 0)) :
    ContDiffAt ℝ ∞ (fun v => e.continuousLinearMapAt ℝ (f v) (σ (f v))) 0 := by
  apply ContMDiffAt.contDiffAt
  have hc := (e.contMDiffAt_iff (IB := I) (e.mem_source.mpr he)).mp (hσ.comp 0 hf)
  apply hc.2.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with v hv
  exact e.continuousLinearMapAt_apply_of_mem ℝ hv (σ (f v))

/-- Two smooth original bundle sections satisfying the same weighted radial transport
along a smooth parametrization agree locally when their center values agree. -/
theorem eventually_eq_of_covariantDerivative_radial
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f 0) (he : f 0 ∈ e.baseSet)
    {σ τ : ∀ y, B y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) (f 0))
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) (f 0))
    (hστ : σ (f 0) = τ (f 0)) {b : V → ℝ}
    (hb : ContDiffAt ℝ 1 b 0) (hb₀ : b 0 = 0)
    (hrσ : ∀ᶠ v in 𝓝 (0 : V), cov σ (f v)
      (mfderiv 𝓘(ℝ, V) I f v
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) v).symm v)) +
          b v • σ (f v) = 0)
    (hrτ : ∀ᶠ v in 𝓝 (0 : V), cov τ (f v)
      (mfderiv 𝓘(ℝ, V) I f v
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) v).symm v)) +
          b v • τ (f v) = 0) :
    ∀ᶠ v in 𝓝 (0 : V), σ (f v) = τ (f v) := by
  let A := chartConnectionForm cov e f
  let u := fun v => e.continuousLinearMapAt ℝ (f v) (σ (f v))
  let w := fun v => e.continuousLinearMapAt ℝ (f v) (τ (f v))
  have hA : ContDiffAt ℝ 1 A 0 :=
    (contDiffAt_chartConnectionForm cov hcov e hf he).of_le (by simp)
  have hu : ContDiffAt ℝ 1 u 0 := (contDiffAt_sectionCoordinates e hf he hσ).of_le (by simp)
  have hw : ContDiffAt ℝ 1 w 0 := (contDiffAt_sectionCoordinates e hf he hτ).of_le (by simp)
  have h0 : u 0 = w 0 := congrArg (e.continuousLinearMapAt ℝ (f 0)) hστ
  have hfnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hf.of_le (by simp))
  have hσnear := hf.continuousAt.eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hσ.of_le (by simp)))
  have hτnear := hf.continuousAt.eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hτ.of_le (by simp)))
  have henear := hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  have hru : ∀ᶠ v in 𝓝 (0 : V), connectionFormCovDeriv A u v v + b v • u v = 0 := by
    filter_upwards [hrσ, hfnear, hσnear, henear] with v hv hfv hσv hev
    have h := congrArg (e.continuousLinearMapAt ℝ (f v)) hv
    rw [map_add, map_smul, map_zero,
      chartConnectionForm_covariantDerivative cov e
        (hfv.mdifferentiableAt (by simp)) (hσv.mdifferentiableAt (by simp)) hev v] at h
    exact h
  have hrw : ∀ᶠ v in 𝓝 (0 : V), connectionFormCovDeriv A w v v + b v • w v = 0 := by
    filter_upwards [hrτ, hfnear, hτnear, henear] with v hv hfv hτv hev
    have h := congrArg (e.continuousLinearMapAt ℝ (f v)) hv
    rw [map_add, map_smul, map_zero,
      chartConnectionForm_covariantDerivative cov e
        (hfv.mdifferentiableAt (by simp)) (hτv.mdifferentiableAt (by simp)) hev v] at h
    exact h
  have heq := eventually_eq_of_connectionFormCovDeriv_radial hA hb hb₀ hu hw h0 hru hrw
  filter_upwards [heq, henear] with v hv hev
  have h := congrArg (e.symmL ℝ (f v)) hv
  simpa only [u, w, e.symmL_continuousLinearMapAt hev] using h

end DifferentialGeometry.Geometry.Connection
