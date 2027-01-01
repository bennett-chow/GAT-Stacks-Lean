/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SmoothOrientedOrthonormalFrame
public import Smoothability.Topology.OrthonormalFrameChart
public import Smoothability.Topology.OrientedMetricBundleChart
public import TauCeti.Analysis.Matrix.Normed

/-! # Smooth original orthonormal frame changes

The coordinate entries are the given metric evaluated on the actual frame vectors.
Both frames take values in the original total space on their respective open domains.
-/

public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace Smoothability

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {k : ℕ∞ω} [IsContMDiffRiemannianBundle IB k F E]
  {ι : Type*} [Fintype ι]
  (U V : TopologicalSpace.Opens B)
  (b : ∀ x : U, OrthonormalBasis ι ℝ (E x.val))
  (c : ∀ x : V, OrthonormalBasis ι ℝ (E x.val))
  (hb : ∀ i, ContMDiff IB (IB.prod 𝓘(ℝ, F)) k
    (fun x : U => TotalSpace.mk' F x.val (b x i)))
  (hc : ∀ i, ContMDiff IB (IB.prod 𝓘(ℝ, F)) k
    (fun x : V => TotalSpace.mk' F x.val (c x i)))

include hb hc in
/-- Every entry of the actual change from the first orthonormal frame to the second is smooth
on the open overlap. The coordinate convention agrees with the original principal transitions. -/
theorem contMDiff_orthonormalFrame_transition_entry (i j : ι) :
    ContMDiff IB 𝓘(ℝ) k (fun x : ↥(U ⊓ V) =>
      (c ⟨x.val, x.property.2⟩).toBasis.equivFun (b ⟨x.val, x.property.1⟩ j) i) := by
  have hb' := (hb j).comp (contMDiff_inclusion (I := IB) (inf_le_left : U ⊓ V ≤ U))
  have hc' := (hc i).comp (contMDiff_inclusion (I := IB) (inf_le_right : U ⊓ V ≤ V))
  simpa only [Module.Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply] using hc'.inner_bundle hb'

include hb hc in
/-- The complete original transition matrix, including all its off-diagonal entries, is smooth. -/
theorem contMDiff_orthonormalFrame_transition_matrix :
    ContMDiff IB 𝓘(ℝ, Matrix ι ι ℝ) k (fun x : ↥(U ⊓ V) =>
      (Matrix.of fun i j => (c ⟨x.val, x.property.2⟩).toBasis.equivFun
        (b ⟨x.val, x.property.1⟩ j) i)) := by
  let L : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    (LinearMap.id : (ι → ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap
  have h : ContMDiff IB 𝓘(ℝ, ι → ι → ℝ) k (fun x : ↥(U ⊓ V) =>
      (fun i j => (c ⟨x.val, x.property.2⟩).toBasis.equivFun
        (b ⟨x.val, x.property.1⟩ j) i)) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    apply contMDiff_pi_module_iff.mpr
    intro j
    exact contMDiff_orthonormalFrame_transition_entry U V b c hb hc i j
  exact L.contMDiff.comp h

end Smoothability
