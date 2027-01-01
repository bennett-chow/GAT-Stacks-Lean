/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SupportedRadialIsotopy

/-! # Joint continuity of the original supported isotopy with varying radii

All four radii may vary continuously over an arbitrary parameter space.
The maps are the existing radial isotopy and its actual inverse, evaluated
on the original normed space. There is no global bound on the outer radius,
no positive lower bound on the inner radius, and no finite-dimensionality
or nontriviality hypothesis on the normed space.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), p.191, the jointly parametrized supported radial
maps preceding the useful lemma. This is only their radial continuity leaf.
-/

public section
noncomputable section

open scoped unitInterval

namespace Smoothability.SupportedRadial

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward evaluation of the existing isotopy is continuous jointly in
the radius parameter, the original time, and the original vector. -/
theorem continuous_isotopy_of_parameters {a b c d : P → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (ha0 : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p) (hbd : ∀ p, b p < d p)
    (hac : ∀ p, a p < c p) (hcd : ∀ p, c p < d p) :
    Continuous fun z : (P × I) × E =>
      isotopy (a z.1.1) (b z.1.1) (c z.1.1) (d z.1.1)
        (ha0 z.1.1) (hab z.1.1) (hbd z.1.1) (hac z.1.1) (hcd z.1.1) z.1.2 z.2 := by
  have hp : Continuous fun z : (P × I) × E => z.1.1 :=
    continuous_fst.comp continuous_fst
  have ht : Continuous fun z : (P × I) × E => (z.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  change Continuous fun z : (P × I) × E =>
    map (a z.1.1) (b z.1.1)
      ((1 - (z.1.2 : ℝ)) * b z.1.1 + (z.1.2 : ℝ) * c z.1.1) (d z.1.1) z.2
  exact continuous_map_of_parameters (ha.comp hp) (hb.comp hp)
    (((continuous_const.sub ht).mul (hb.comp hp)).add (ht.mul (hc.comp hp)))
    (hd.comp hp) continuous_snd (fun z => ha0 z.1.1)
    (fun z => hab z.1.1) (fun z => hbd z.1.1)

/-- Inverse evaluation has the same joint continuity. The source interior
radius is now the interpolated radius, whose strict inequalities follow
from `interpolated_mem`; no inverse-continuity premise is added. -/
theorem continuous_isotopy_symm_of_parameters {a b c d : P → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (ha0 : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p) (hbd : ∀ p, b p < d p)
    (hac : ∀ p, a p < c p) (hcd : ∀ p, c p < d p) :
    Continuous fun z : (P × I) × E =>
      (isotopy (a z.1.1) (b z.1.1) (c z.1.1) (d z.1.1)
        (ha0 z.1.1) (hab z.1.1) (hbd z.1.1) (hac z.1.1) (hcd z.1.1) z.1.2).symm z.2 := by
  have hp : Continuous fun z : (P × I) × E => z.1.1 :=
    continuous_fst.comp continuous_fst
  have ht : Continuous fun z : (P × I) × E => (z.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  change Continuous fun z : (P × I) × E =>
    map (a z.1.1) ((1 - (z.1.2 : ℝ)) * b z.1.1 + (z.1.2 : ℝ) * c z.1.1)
      (b z.1.1) (d z.1.1) z.2
  exact continuous_map_of_parameters (ha.comp hp)
    (((continuous_const.sub ht).mul (hb.comp hp)).add (ht.mul (hc.comp hp)))
    (hb.comp hp) (hd.comp hp) continuous_snd (fun z => ha0 z.1.1)
    (fun z => (interpolated_mem (a z.1.1) (b z.1.1) (c z.1.1) (d z.1.1)
      (hab z.1.1) (hbd z.1.1) (hac z.1.1) (hcd z.1.1) z.1.2).1)
    (fun z => (interpolated_mem (a z.1.1) (b z.1.1) (c z.1.1) (d z.1.1)
      (hab z.1.1) (hbd z.1.1) (hac z.1.1) (hcd z.1.1) z.1.2).2)

/-- The actual total homeomorphism preserves both the parameter and time.
Its inverse uses the original radial inverse at precisely the same radii
and time, even when the outer support radii are globally unbounded. -/
@[expose] def isotopyTotalHomeomorphOfParameters {a b c d : P → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (ha0 : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p) (hbd : ∀ p, b p < d p)
    (hac : ∀ p, a p < c p) (hcd : ∀ p, c p < d p) :
    ((P × I) × E) ≃ₜ ((P × I) × E) where
  toFun z := (z.1, isotopy (a z.1.1) (b z.1.1) (c z.1.1) (d z.1.1)
    (ha0 z.1.1) (hab z.1.1) (hbd z.1.1) (hac z.1.1) (hcd z.1.1) z.1.2 z.2)
  invFun z := (z.1, (isotopy (a z.1.1) (b z.1.1) (c z.1.1) (d z.1.1)
    (ha0 z.1.1) (hab z.1.1) (hbd z.1.1) (hac z.1.1) (hcd z.1.1) z.1.2).symm z.2)
  left_inv z := Prod.ext rfl
    ((isotopy (a z.1.1) (b z.1.1) (c z.1.1) (d z.1.1)
      (ha0 z.1.1) (hab z.1.1) (hbd z.1.1) (hac z.1.1) (hcd z.1.1) z.1.2).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl
    ((isotopy (a z.1.1) (b z.1.1) (c z.1.1) (d z.1.1)
      (ha0 z.1.1) (hab z.1.1) (hbd z.1.1) (hac z.1.1) (hcd z.1.1) z.1.2).apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk
    (continuous_isotopy_of_parameters ha hb hc hd ha0 hab hbd hac hcd)
  continuous_invFun := continuous_fst.prodMk
    (continuous_isotopy_symm_of_parameters ha hb hc hd ha0 hab hbd hac hcd)

end Smoothability.SupportedRadial
