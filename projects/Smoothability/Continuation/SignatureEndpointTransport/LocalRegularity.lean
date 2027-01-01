import Continuation.SignatureParallelExistence.ChartSection
import Continuation.SignatureOriginalCurvature.MetricRegularity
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

variable [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]

theorem contMDiffOn_connectionForm_of_local (cov : CovariantDerivative I F V)
    (hcov : ∀ ⦃u : Set M⦄, IsOpen u → ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] :
    ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun p : TangentBundle I M => cov.connectionForm e p.1 p.2)
      (TotalSpace.proj ⁻¹' e.baseSet) := by
  have hσ (v : F) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y : M => (⟨y, e.symmL ℝ y v⟩ : TotalSpace F V)) e.baseSet :=
    fun y hy => (contMDiffAt_trivialization_symmL (I := I) e v hy).contMDiffWithinAt
  have hD (v : F) := (hcov e.open_baseSet).contMDiff (by simpa using hσ v)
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

theorem continuousOn_connectionForm_curve_of_local
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (he : ∀ t ∈ J, γ t ∈ e.baseSet) :
    ContinuousOn (fun t => cov.connectionForm e (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1))) J := by
  have hγprod : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 1
      (fun q : ℝ × ℝ => γ q.1) (J ×ˢ univ) :=
    hγ.comp contMDiffOn_fst (fun _ hq => hq.1)
  have hvelocity := (hγprod.time_mfderivWithin (m := 0) (n := 1)
    (I := 𝓘(ℝ, ℝ)) (I' := I) (γ := fun t (_ : ℝ) => γ t) hJ (by simp)).continuousOn
  have hAprod : ContinuousOn (fun q : ℝ × ℝ => cov.connectionForm e (γ q.1)
      (mfderivWithin 𝓘(ℝ, ℝ) I γ J q.1
        ((NormedSpace.fromTangentSpace q.1).symm 1))) (J ×ˢ univ) :=
    ((cov.contMDiffOn_connectionForm_of_local hcov e).continuousOn).comp hvelocity
      (fun q hq => he q.1 hq.1)
  exact hAprod.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : ℝ))))
    (fun _ ht => ⟨ht, mem_univ 0⟩)

end Smoothness
end CovariantDerivative
end
