import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! # Smooth fiber actions on the original total space

An action smooth in an actual source-chart coordinate is smooth when its input
is an original total-space point. No linearity of the action is required.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- Smoothness in an actual source trivialization gives smoothness of a fiberwise
action on the original total space, over any set of pairs of endpoints. -/
theorem contMDiffOn_fiberwise_apply
    (e : Trivialization F
      (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → M))
    [MemTrivializationAtlas e] {N : Set (M × M)}
    (hbase : ∀ q ∈ N, q.1 ∈ e.baseSet)
    (f : ∀ q : M × M, V q.1 → V q.2)
    (hact : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q.1.2, f q.1 (e.symmL ℝ q.1.1 q.2)⟩ :
        Bundle.TotalSpace F V)) (N ×ˢ univ)) :
    ContMDiffOn ((I.prod 𝓘(ℝ, F)).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : Bundle.TotalSpace F V × M =>
        (⟨q.2, f (q.1.proj, q.2) q.1.2⟩ : Bundle.TotalSpace F V))
      {q | (q.1.proj, q.2) ∈ N} := by
  let D : Set (Bundle.TotalSpace F V × M) := {q | (q.1.proj, q.2) ∈ N}
  have hproj : ContMDiff (I.prod 𝓘(ℝ, F)) I ∞
      (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → M) :=
    contMDiff_proj V
  have hparam : ContMDiffOn ((I.prod 𝓘(ℝ, F)).prod I) (I.prod I) ∞
      (fun q : Bundle.TotalSpace F V × M => (q.1.proj, q.2)) D :=
    (hproj.comp contMDiff_fst).contMDiffOn.prodMk contMDiffOn_snd
  have he : ContMDiffOn ((I.prod 𝓘(ℝ, F)).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : Bundle.TotalSpace F V × M => e q.1) D :=
    e.contMDiffOn.comp contMDiffOn_fst
      (fun q hq => e.mem_source.mpr (hbase (q.1.proj, q.2) hq))
  have hcoord : ContMDiffOn ((I.prod 𝓘(ℝ, F)).prod I) 𝓘(ℝ, F) ∞
      (fun q : Bundle.TotalSpace F V × M => (e q.1).2) D :=
    fun q hq => (he q hq).snd
  have h := hact.comp (hparam.prodMk hcoord)
    (fun q hq => ⟨hq, mem_univ _⟩)
  apply h.congr
  intro q hq
  change (⟨q.2, f (q.1.proj, q.2) q.1.2⟩ : Bundle.TotalSpace F V) =
    ⟨q.2, f (q.1.proj, q.2) (e.symmL ℝ q.1.proj (e q.1).2)⟩
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ (hbase (q.1.proj, q.2) hq) q.1.2,
    e.symmL_continuousLinearMapAt (hbase (q.1.proj, q.2) hq)]

end Bundle.Trivialization
