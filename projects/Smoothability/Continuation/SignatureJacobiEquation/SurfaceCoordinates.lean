import Continuation.DeterminantCurvature.Chart.IntrinsicComparison
import Continuation.DiracAlongCurve.AlongCurve

/-! Fixed coordinates for the actual derivative of a field along a parametrized map. -/
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The fixed-coordinate formula for a section along a parametrized map includes
both the derivative of its coordinates and the pulled-back original connection form. -/
theorem derivAlongWithin_comp_coord
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {Z : ∀ x, B (f x)}
    {c : ℝ → V} {t : ℝ} (he : f (c t) ∈ e.baseSet)
    (hZ : MDifferentiableAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F))
      (fun x => (⟨f x, Z x⟩ : TotalSpace F B)) (c t))
    (hc : DifferentiableAt ℝ c t) :
    e.continuousLinearMapAt ℝ (f (c t))
        (cov.derivAlongWithin (fun s => f (c s)) (fun s => Z (c s)) univ t) =
      connectionFormCovDeriv (chartConnectionForm cov e f)
        (fun x => e.continuousLinearMapAt ℝ (f x) (Z x)) (deriv c t) (c t) := by
  have hz' := (e.mdifferentiableWithinAt_totalSpace_iff I (s := univ)
    (fun x => (⟨f x, Z x⟩ : TotalSpace F B)) (e.mem_source.mpr he)).mp
      hZ.mdifferentiableWithinAt
  have hf : MDifferentiableAt 𝓘(ℝ, V) I f (c t) :=
    mdifferentiableWithinAt_univ.mp hz'.1
  have hz : DifferentiableAt ℝ
      (fun x => e.continuousLinearMapAt ℝ (f x) (Z x)) (c t) := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    apply (mdifferentiableWithinAt_univ.mp hz'.2).congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with x hx
    exact e.continuousLinearMapAt_apply_of_mem ℝ hx (Z x)
  rw [cov.derivAlongWithin_coord e he
    (hZ.comp t hc.mdifferentiableAt).mdifferentiableWithinAt,
    derivWithin_univ, mfderivWithin_univ]
  have hd := (hz.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv
  have hm := mfderiv_comp t hf hc.mdifferentiableAt
  simp only [Function.comp_def] at hd hm
  rw [hd]
  simp only [connectionFormCovDeriv, chartConnectionForm, ContinuousLinearMap.comp_apply]
  rw [hm, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
  rfl

end CovariantDerivative
