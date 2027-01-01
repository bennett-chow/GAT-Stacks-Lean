/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.GramSchmidtBundle
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Smoothness of the original bundle Gram--Schmidt operators

These results use Mathlib's existing Gram--Schmidt vectors in each original fibre. Smooth
coefficients follow from the given smooth inner product; finite sums use the existing smooth
section API. Nonvanishing is used only where division or normalization requires it.
-/

public section
noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff

namespace Smoothability

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E] {U : Set B}

/-- Squared norms of original smooth sections are smooth, including at their zeroes. -/
theorem contMDiffOn_norm_sq_bundle {v : ∀ x, E x}
    (hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (v x)) U) :
    ContMDiffOn IB 𝓘(ℝ) n (fun x => ‖v x‖ ^ 2) U := by
  simpa only [real_inner_self_eq_norm_sq] using hv.inner_bundle hv

/-- Norms of nonvanishing smooth sections are smooth in the original metric. -/
theorem contMDiffOn_norm_bundle {v : ∀ x, E x}
    (hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (v x)) U)
    (hv0 : ∀ x ∈ U, v x ≠ 0) :
    ContMDiffOn IB 𝓘(ℝ) n (fun x => ‖v x‖) U := by
  have hi := hv.inner_bundle hv
  intro x hx
  have hp : 0 < inner ℝ (v x) (v x) := real_inner_self_pos.mpr (hv0 x hx)
  have hs := (Real.contDiffAt_sqrt (ne_of_gt hp)).contMDiffAt.comp_contMDiffWithinAt
    x (hi x hx)
  simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using hs

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The canonical Gram--Schmidt vectors of pointwise independent smooth sections are smooth
as maps into the original bundle total space. Only finite predecessor sets are required. -/
theorem contMDiffOn_gramSchmidt_bundle {v : ι → ∀ x, E x}
    (hv : ∀ i, ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (v i x)) U)
    (hli : ∀ x ∈ U, LinearIndependent ℝ (fun i => v i x)) (i : ι) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x
        (InnerProductSpace.gramSchmidt ℝ (fun j => v j x) i)) U := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hsum : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
        (fun x => TotalSpace.mk' F x
          (∑ j ∈ Finset.Iio i,
            (inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun k => v k x) j) (v i x) /
              ‖InnerProductSpace.gramSchmidt ℝ (fun k => v k x) j‖ ^ 2) •
                InnerProductSpace.gramSchmidt ℝ (fun k => v k x) j)) U := by
      apply ContMDiffOn.sum_section
      intro j hj
      have hgj := ih j (Finset.mem_Iio.mp hj)
      have hnum := hgj.inner_bundle (hv i)
      have hden := contMDiffOn_norm_sq_bundle hgj
      have hcoeff := hnum.div₀ hden (fun x hx =>
        pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (InnerProductSpace.gramSchmidt_ne_zero j (hli x hx))))
      exact hcoeff.smul_section hgj
    apply ((hv i).sub_section hsum).congr
    intro x _
    apply congrArg (TotalSpace.mk' F x)
    simpa only [Pi.sub_apply, RCLike.ofReal_real_eq_id, id_eq] using
      (eq_sub_iff_add_eq.mpr (InnerProductSpace.gramSchmidt_def'' ℝ (fun j => v j x) i).symm)

/-- The existing normalized Gram--Schmidt vectors are smooth on the independence locus. -/
theorem contMDiffOn_gramSchmidtNormed_bundle {v : ι → ∀ x, E x}
    (hv : ∀ i, ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (v i x)) U)
    (hli : ∀ x ∈ U, LinearIndependent ℝ (fun i => v i x)) (i : ι) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x
        (InnerProductSpace.gramSchmidtNormed ℝ (fun j => v j x) i)) U := by
  have hgs := contMDiffOn_gramSchmidt_bundle hv hli i
  have hnorm := contMDiffOn_norm_bundle hgs
    (fun x hx => InnerProductSpace.gramSchmidt_ne_zero i (hli x hx))
  exact (hnorm.inv₀ (fun x hx => norm_ne_zero_iff.mpr
    (InnerProductSpace.gramSchmidt_ne_zero i (hli x hx)))).smul_section hgs

end Smoothability
