import Continuation.DeterminantCurvature.Chart.ConnectionRegularity
import Continuation.SpinCCompatibility.Donor.ConnectionForm4
import Continuation.SpinCCompatibility.Donor.PointwiseSmoothness

/-! Selected original chart-curvature slice. See the project notes and provenance.json. -/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem contMDiffAt_trivialization_symmL {n : ℕ∞ω}
    [ContMDiffVectorBundle n F V I]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (v : F) {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y : M => (⟨y, e.symmL ℝ y v⟩ : TotalSpace F V)) x := by
  rw [e.contMDiffAt_section_iff hx]
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
  exact e.continuousLinearMapAt_symmL hy v

variable [FiniteDimensional ℝ F]

section Smoothness

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [ContMDiffVectorBundle ∞ F V I]

theorem contMDiffOn_connectionForm (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] :
    ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun p : TangentBundle I M => cov.connectionForm e p.1 p.2)
      (TotalSpace.proj ⁻¹' e.baseSet) := by
  have hσ (v : F) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y : M => (⟨y, e.symmL ℝ y v⟩ : TotalSpace F V)) e.baseSet :=
    fun y hy => (contMDiffAt_trivialization_symmL (I := I) e v hy).contMDiffWithinAt
  have hD (v : F) := hcov.contMDiffOn e.open_baseSet (by simpa using hσ v)
  have hA (v : F) : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : TangentBundle I M =>
        (⟨p.1, cov (fun y => e.symmL ℝ y v) p.1 p.2⟩ : TotalSpace F V))
      (TotalSpace.proj ⁻¹' e.baseSet) := by
    have h := (hD v).comp (contMDiffOn_proj (F := E) (TangentSpace I)) (fun _ h => h)
    exact h.clm_bundle_apply contMDiffOn_id
  intro p hp
  apply contMDiffWithinAt_clm_of_pointwise
  intro v
  have h := (e.contMDiffOn.comp (hA v) (fun q hq => e.mem_source.mpr hq) p hp).snd
  apply h.congr
  · intro q hq
    rw [connectionForm_apply cov e hq]
    exact e.continuousLinearMapAt_apply_of_mem ℝ hq _
  · rw [connectionForm_apply cov e hp]
    exact e.continuousLinearMapAt_apply_of_mem ℝ hp _

end Smoothness
end CovariantDerivative
end
