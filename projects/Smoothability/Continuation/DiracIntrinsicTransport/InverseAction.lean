import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Smooth inverse actions between original finite-dimensional bundle fibers

The forward action is expressed in actual source and target charts. Its inverse
uses the existing continuous-linear-map inverse on the original fibers.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth action of invertible maps between original finite-dimensional fibers
has a smooth inverse action in the actual opposite chart coordinates. The source
base map is smooth; target-base smoothness already follows from the forward action. -/
theorem contMDiffOn_inverse_action
    (e₀ e₁ : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁]
    {U : Set P} {b₀ b₁ : P → M}
    (hb₀ : ContMDiffOn 𝓘(ℝ, P) I ∞ b₀ U)
    (he₀ : MapsTo b₀ U e₀.baseSet) (he₁ : MapsTo b₁ U e₁.baseSet)
    (T : ∀ p, V (b₀ p) →L[ℝ] V (b₁ p))
    (hT : ∀ p ∈ U, (T p).IsInvertible)
    (hact : ContMDiffOn 𝓘(ℝ, P × F) (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨b₁ q.1, T q.1 (e₀.symmL ℝ (b₀ q.1) q.2)⟩ : TotalSpace F V))
      (U ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, P × F) (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨b₀ q.1, (T q.1).inverse (e₁.symmL ℝ (b₁ q.1) q.2)⟩ :
        TotalSpace F V)) (U ×ˢ univ) := by
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  let A (p : P) : F →L[ℝ] F :=
    (e₁.continuousLinearMapAt ℝ (b₁ p)).comp ((T p).comp (e₀.symmL ℝ (b₀ p)))
  have hA : ContDiffOn ℝ ∞ A U := by
    apply contDiffOn_clm_apply.mpr
    intro v
    have hpath : ContDiff ℝ ∞ (fun p : P => (p, v)) :=
      contDiff_id.prodMk contDiff_const
    have hv := hact.comp hpath.contMDiff.contMDiffOn
      (fun p hp => ⟨hp, mem_univ v⟩)
    have hc := (e₁.contMDiffOn_iff
      (fun p hp => e₁.mem_source.mpr (he₁ hp))).mp hv
    apply hc.2.contDiffOn.congr
    intro p hp
    dsimp only [A, ContinuousLinearMap.comp_apply]
    exact e₁.continuousLinearMapAt_apply_of_mem ℝ (he₁ hp) _
  have hAi (p : P) (hp : p ∈ U) : (A p).IsInvertible := by
    have hs : (e₀.symmL ℝ (b₀ p)).IsInvertible :=
      ⟨(e₀.continuousLinearEquivAt ℝ (b₀ p) (he₀ hp)).symm,
        e₀.symm_continuousLinearEquivAt_eq' (he₀ hp)⟩
    have ht : (e₁.continuousLinearMapAt ℝ (b₁ p)).IsInvertible :=
      ⟨e₁.continuousLinearEquivAt ℝ (b₁ p) (he₁ hp),
        e₁.coe_continuousLinearEquivAt_eq' (he₁ hp)⟩
    exact ht.comp ((hT p hp).comp hs)
  have hAs : ContDiffOn ℝ ∞ (fun p => (A p).inverse) U := by
    intro p hp
    exact (hAi p hp).contDiffAt_map_inverse.comp_contDiffWithinAt p (hA p hp)
  have hcoord (p : P) (hp : p ∈ U) (v : F) :
      e₀.continuousLinearMapAt ℝ (b₀ p)
        ((T p).inverse (e₁.symmL ℝ (b₁ p) v)) = (A p).inverse v := by
    apply (hAi p hp).bijective.1
    rw [(hAi p hp).self_apply_inverse]
    dsimp only [A, ContinuousLinearMap.comp_apply]
    rw [e₀.symmL_continuousLinearMapAt (he₀ hp), (hT p hp).self_apply_inverse,
      e₁.continuousLinearMapAt_symmL (he₁ hp)]
  have hAs' : ContDiffOn ℝ ∞ (fun q : P × F => (A q.1).inverse) (U ×ˢ univ) :=
    hAs.comp contDiff_fst.contDiffOn (fun _ hq => hq.1)
  have hmodel := hAs'.clm_apply contDiff_snd.contDiffOn
  apply (e₀.contMDiffOn_iff
    (fun (q : P × F) (hq : q ∈ U ×ˢ univ) => e₀.mem_source.mpr (he₀ hq.1))).mpr
  refine ⟨hb₀.comp contDiff_fst.contMDiff.contMDiffOn (fun _ hq => hq.1), ?_⟩
  apply hmodel.contMDiffOn.congr
  intro q hq
  rw [← e₀.continuousLinearMapAt_apply_of_mem ℝ (he₀ hq.1)]
  exact hcoord q.1 hq.1 q.2

end Bundle.Trivialization
