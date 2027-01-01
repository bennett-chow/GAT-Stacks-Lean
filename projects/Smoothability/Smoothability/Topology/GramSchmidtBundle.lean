/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.VectorBundleFiniteSum
public import TauCeti.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # Gram–Schmidt continuity in the original Riemannian bundle topology -/

public section

open Bundle

namespace Smoothability

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
  {X : Type*} [TopologicalSpace X] {b : X → B} {s : Set X}

/-- Norms of continuous bundle-valued maps are continuous on their original domain. -/
theorem continuousOn_norm_bundle {v : ∀ x, E (b x)}
    (hv : ContinuousOn (fun x => TotalSpace.mk' F (b x) (v x)) s) :
    ContinuousOn (fun x => ‖v x‖) s :=
  (TauCeti.continuous_norm_bundle F E).comp_continuousOn hv

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The actual Gram–Schmidt vectors of a continuous, pointwise independent family
vary continuously in the original bundle topology. -/
theorem continuousOn_gramSchmidt_bundle {v : ι → ∀ x, E (b x)}
    (hv : ∀ i, ContinuousOn (fun x => TotalSpace.mk' F (b x) (v i x)) s)
    (hli : ∀ x ∈ s, LinearIndependent ℝ (fun i => v i x)) (i : ι) :
    ContinuousOn (fun x => TotalSpace.mk' F (b x)
      (InnerProductSpace.gramSchmidt ℝ (fun j => v j x) i)) s := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hb : ContinuousOn b s :=
      (FiberBundle.continuous_proj F E).comp_continuousOn (hv i)
    have hsum := continuousOn_finset_sum_bundle (𝕜 := ℝ) (F := F) (Finset.Iio i) hb
      (v := fun j x =>
        (inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun k => v k x) j) (v i x) /
          ‖InnerProductSpace.gramSchmidt ℝ (fun k => v k x) j‖ ^ 2) •
            InnerProductSpace.gramSchmidt ℝ (fun k => v k x) j)
      (fun j hj => continuousOn_smul_bundle
        (((ih j (Finset.mem_Iio.mp hj)).inner_bundle (hv i)).div
          ((continuousOn_norm_bundle (ih j (Finset.mem_Iio.mp hj))).pow 2)
          (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr
            (InnerProductSpace.gramSchmidt_ne_zero j (hli x hx)))))
        (ih j (Finset.mem_Iio.mp hj)))
    have hsub := continuousOn_add_bundle (𝕜 := ℝ) (hv i)
      (continuousOn_smul_bundle (f := fun _ => (-1 : ℝ)) continuousOn_const hsum)
    apply hsub.congr
    intro x hx
    apply congrArg (TotalSpace.mk' F (b x))
    simpa only [neg_one_smul, ← sub_eq_add_neg, RCLike.ofReal_real_eq_id, id_eq] using
      (eq_sub_iff_add_eq.mpr (InnerProductSpace.gramSchmidt_def'' ℝ (fun j => v j x) i).symm)

/-- Normalized Gram–Schmidt vectors retain continuity on the pointwise independence locus. -/
theorem continuousOn_gramSchmidtNormed_bundle {v : ι → ∀ x, E (b x)}
    (hv : ∀ i, ContinuousOn (fun x => TotalSpace.mk' F (b x) (v i x)) s)
    (hli : ∀ x ∈ s, LinearIndependent ℝ (fun i => v i x)) (i : ι) :
    ContinuousOn (fun x => TotalSpace.mk' F (b x)
      (InnerProductSpace.gramSchmidtNormed ℝ (fun j => v j x) i)) s := by
  exact continuousOn_smul_bundle
    ((continuousOn_norm_bundle (continuousOn_gramSchmidt_bundle hv hli i)).inv₀
      (fun x hx => norm_ne_zero_iff.mpr
        (InnerProductSpace.gramSchmidt_ne_zero i (hli x hx))))
    (continuousOn_gramSchmidt_bundle hv hli i)

end Smoothability
