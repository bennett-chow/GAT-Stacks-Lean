/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import DifferentialGeometry.Geometry.Connection.ConnectionForm

/-! # The connection operator obtained by using the selected atlas at each point. -/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Kahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem mdifferentiableAt_trivialization_coord
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {σ : ∀ x : M, V x} {x : M}
    (hx : x ∈ e.baseSet) (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x) :
    MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => e.continuousLinearMapAt ℝ y (σ y)) x := by
  apply ((e.mdifferentiableAt_section_iff I σ hx).mp hσ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)

private def trivializationDerivative
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [e.IsLinear ℝ] (σ : ∀ x : M, V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  (e.symmL ℝ x).comp (mvfderiv I (fun y => e.continuousLinearMapAt ℝ y (σ y)) x)

private theorem isCovariantDerivativeOn_trivializationDerivative
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] :
    IsCovariantDerivativeOn F (trivializationDerivative (I := I) e) e.baseSet where
  add {σ τ x} hσ hτ hx := by
    have hσ' := mdifferentiableAt_trivialization_coord e hx hσ
    have hτ' := mdifferentiableAt_trivialization_coord e hx hτ
    have heq : (fun y => e.continuousLinearMapAt ℝ y ((σ + τ) y)) =
        (fun y => e.continuousLinearMapAt ℝ y (σ y)) +
        (fun y => e.continuousLinearMapAt ℝ y (τ y)) := by
      funext y
      exact map_add _ _ _
    simp only [trivializationDerivative, heq, mvfderiv_add hσ' hτ',
      ContinuousLinearMap.comp_add]
  leibniz {σ g x} hσ hg hx := by
    have hσ' := mdifferentiableAt_trivialization_coord e hx hσ
    have heq : (fun y => e.continuousLinearMapAt ℝ y ((g • σ) y)) =
        g • (fun y => e.continuousLinearMapAt ℝ y (σ y)) := by
      funext y
      exact map_smul _ _ _
    simp only [trivializationDerivative, heq, mvfderiv_smul hg hσ']
    ext X
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, e.symmL_continuousLinearMapAt hx]

/-- A pointwise chosen smooth local frame defines a global connection operator.
Smoothness of the resulting operator requires additional compatibility of the choices. -/
def atlasCovariantDerivative : CovariantDerivative I F V where
  toFun σ x := trivializationDerivative (I := I) (trivializationAt F V x) σ x
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ τ x hσ hτ _
      exact (isCovariantDerivativeOn_trivializationDerivative
        (I := I) (trivializationAt F V x)).add hσ hτ
        (mem_baseSet_trivializationAt F V x)
    leibniz := by
      intro σ g x hσ hg _
      exact (isCovariantDerivativeOn_trivializationDerivative
        (I := I) (trivializationAt F V x)).leibniz hσ hg
        (mem_baseSet_trivializationAt F V x) }

end RicciFlow.Geometry.Kahler
