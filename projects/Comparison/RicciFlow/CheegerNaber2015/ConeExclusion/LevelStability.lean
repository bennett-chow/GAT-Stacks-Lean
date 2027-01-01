/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Stability of the link of a compact product cylinder under transverse C¹ perturbations.
The radial and horizontal coordinates in Cheeger–Naber Theorem 5.12 are the transverse
variables. Only the perturbation in these variables needs a derivative estimate. -/

noncomputable section

open Set Metric Function
open scoped NNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

/-- The fiber of a perturbed projection, restricted to a closed transverse ball. -/
def cylinderLevel (F : E × Z → E) (c : E) (r : ℝ) (t : E) : Set (E × Z) :=
  (closedBall c r ×ˢ univ) ∩ F ⁻¹' {t}

omit [NormedSpace ℝ E] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] in
private theorem existsUnique_transverse_solution {F : E × Z → E} {c t : E} {r η : ℝ}
    {K : ℝ≥0} (hr : 0 ≤ r) (hroom : dist t c + η ≤ r) (hK : K < 1) (z : Z)
    (hsmall : ∀ x ∈ closedBall c r, ‖F (x, z) - x‖ ≤ η)
    (hLip : LipschitzOnWith K (fun x => F (x, z) - x) (closedBall c r)) :
    ∃! x : closedBall c r, F (x.val, z) = t := by
  let B := closedBall c r
  let : Nonempty B := ⟨⟨c, mem_closedBall_self hr⟩⟩
  let f : B → B := fun x => ⟨t - (F (x.val, z) - x.val), by
    apply (dist_triangle _ t c).trans
    rw [dist_eq_norm]
    have h := hsmall x.val x.property
    rw [sub_sub_cancel_left, norm_neg]
    linarith⟩
  have hf : ContractingWith K f := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (t - (F (x.val, z) - x.val)) (t - (F (y.val, z) - y.val)) ≤ _
    rw [dist_sub_left]
    exact hLip.dist_le_mul x.val x.property y.val y.property
  have hfix (x : B) : IsFixedPt f x ↔ F (x.val, z) = t := by
    change f x = x ↔ _
    rw [Subtype.ext_iff]
    change t - (F (x.val, z) - x.val) = x.val ↔ _
    rw [sub_eq_iff_eq_add]
    constructor
    · intro h
      calc
        F (x.val, z) = x.val + (F (x.val, z) - x.val) := by abel
        _ = t := h.symm
    · intro h
      rw [h]
      abel
  exact ⟨hf.fixedPoint f, (hfix _).mp hf.fixedPoint_isFixedPt,
    fun x hx => hf.fixedPoint_unique ((hfix _).mpr hx)⟩

/-- A sufficiently small perturbation of the projection has exactly one transverse solution
over each link point. The full level is homeomorphic to the compact link. -/
def cylinderLevelHomeomorphOfLipschitz {F : E × Z → E} {c t : E} {r η : ℝ} {K : ℝ≥0}
    (hr : 0 ≤ r) (hroom : dist t c + η ≤ r) (hK : K < 1)
    (hF : ContinuousOn F (closedBall c r ×ˢ univ))
    (hsmall : ∀ z x, x ∈ closedBall c r → ‖F (x, z) - x‖ ≤ η)
    (hLip : ∀ z, LipschitzOnWith K (fun x => F (x, z) - x) (closedBall c r)) :
    cylinderLevel F c r t ≃ₜ Z := by
  let D : Set (E × Z) := closedBall c r ×ˢ univ
  have hD : IsCompact D := (isCompact_closedBall c r).prod isCompact_univ
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hc : IsClosed ((fun x : D => F x.val) ⁻¹' {t}) :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hF)
  have hC : IsCompact (cylinderLevel F c r t) := by
    have hi := hc.isCompact.image continuous_subtype_val
    change IsCompact (Subtype.val '' ((Subtype.val : D → E × Z) ⁻¹' (F ⁻¹' {t}))) at hi
    rw [Subtype.image_preimage_coe] at hi
    exact hi
  letI : CompactSpace (cylinderLevel F c r t) := isCompact_iff_compactSpace.mp hC
  let f : cylinderLevel F c r t → Z := fun x => x.val.2
  have hh := fun z => existsUnique_transverse_solution hr hroom hK z (hsmall z) (hLip z)
  have hi : Injective f := by
    rintro ⟨⟨v, z⟩, hv⟩ ⟨⟨w, z'⟩, hw⟩ he
    change z = z' at he
    subst z'
    have hh' := (hh z).unique (y₁ := (⟨v, hv.1.1⟩ : closedBall c r))
      (y₂ := (⟨w, hw.1.1⟩ : closedBall c r)) hv.2 hw.2
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hh') rfl)
  have hs : Surjective f := by
    intro z
    obtain ⟨x, hx, _⟩ := hh z
    exact ⟨⟨(x.val, z), ⟨x.property, mem_univ _⟩, hx⟩, rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)
    (continuous_snd.comp continuous_subtype_val)

/-- A C¹ bound strictly less than one on the transverse derivative defect ensures
topological stability of every interior target with the stated margin. -/
def cylinderLevelHomeomorphOfFDeriv {F : E × Z → E} {c t : E} {r η : ℝ} {K : ℝ≥0}
    (hr : 0 ≤ r) (hroom : dist t c + η ≤ r) (hK : K < 1)
    (hF : ContinuousOn F (closedBall c r ×ˢ univ))
    (hsmall : ∀ z x, x ∈ closedBall c r → ‖F (x, z) - x‖ ≤ η)
    (hd : ∀ z x, x ∈ closedBall c r → DifferentiableAt ℝ (fun a => F (a, z)) x)
    (hder : ∀ z x, x ∈ closedBall c r →
      ‖fderiv ℝ (fun a => F (a, z)) x - ContinuousLinearMap.id ℝ E‖₊ ≤ K) :
    cylinderLevel F c r t ≃ₜ Z := by
  apply cylinderLevelHomeomorphOfLipschitz hr hroom hK hF hsmall
  intro z
  apply (convex_closedBall c r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · exact fun x hx => (hd z x hx).sub differentiableAt_id
  · intro x hx
    have h := ((hd z x hx).hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv
    change ‖fderiv ℝ ((fun a => F (a, z)) - id) x‖₊ ≤ K
    rw [h]
    exact hder z x hx

end DifferentialGeometry
