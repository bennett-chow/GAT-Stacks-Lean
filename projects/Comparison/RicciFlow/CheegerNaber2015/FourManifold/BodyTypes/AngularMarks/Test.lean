import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.Overlap
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! Smooth observations which recover the actual angular marking on an original neck. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    {Q : RoundSphereQuotient V 3}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transfer a fixed smooth observation on the marked model neck to the original fourfold. -/
def shellObservation (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    (v : positiveRadius × Q.Q → F) : M → F := e.target.indicator (v ∘ e.symm)

omit [NormedSpace ℝ F] in
theorem shellObservation_model (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    (v : positiveRadius × Q.Q → F) {z : positiveRadius × Q.Q} (hz : z ∈ e.source) :
    shellObservation e v (e z) = v z := by
  rw [shellObservation,indicator_of_mem (e.map_source hz),comp_apply]
  exact congrArg v (e.left_inv hz)

/-- The compactly supported model observation extends smoothly and has closed support
in the actual embedded marked band. -/
theorem shellObservation_smooth [T2Space M]
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) {v : positiveRadius × Q.Q → F}
    (hv : ContMDiff J 𝓘(ℝ, F) ∞ v) {K : Set (positiveRadius × Q.Q)} (hK : IsCompact K)
    (hs : support v ⊆ K) (hKe : K ⊆ e.source) :
    ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (shellObservation e v) ∧
      tsupport (shellObservation e v) ⊆ e '' K := by
  have hc : IsCompact (e '' K) :=
    hK.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hKe)
  have hsub : support (shellObservation e v) ⊆ e '' K := by
    intro x hx
    by_cases he : x ∈ e.target
    · have h : v (e.symm x) ≠ 0 := by
        change e.target.indicator (v ∘ e.symm) x ≠ 0 at hx
        simpa only [indicator_of_mem he,comp_apply] using hx
      exact ⟨e.symm x,hs h,e.right_inv he⟩
    · exact (hx (indicator_of_notMem he _)).elim
  have hT : tsupport (shellObservation e v) ⊆ e '' K := closure_minimal hsub hc.isClosed
  refine ⟨fun x => ?_,hT⟩
  by_cases he : x ∈ e.target
  · apply (hv.contMDiffAt.comp x
      (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds he))).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds he] with y hy using indicator_of_mem hy _
  · have hnot : x ∉ tsupport (shellObservation e v) := fun hx =>
      let ⟨z,hz,heq⟩ := hT hx
      he (heq ▸ e.map_source (hKe hz))
    exact (contMDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hnot)

/-- An actual compact spherical quotient admits finitely many smooth real-valued angle
coordinates which together separate points and tangent vectors. -/
theorem exists_angular_embedding (Q : RoundSphereQuotient V 3) :
    ∃ n : ℕ, ∃ W : Q.Q → EuclideanSpace ℝ (Fin n), ContMDiff (𝓡 3) (𝓡 n) ∞ W ∧
      _root_.Topology.IsClosedEmbedding W ∧ ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q) := by
  let := Q.proj_surjective.compactSpace Q.proj_smooth.continuous
  exact exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := Q.Q)

end DifferentialGeometry.FourManifold
