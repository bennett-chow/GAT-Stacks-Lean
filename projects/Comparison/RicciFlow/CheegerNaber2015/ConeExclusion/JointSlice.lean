/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.FiberTangent
import RicciFlow.CheegerNaber2015.ConeExclusion.RegularSublevel

/-! Realization of the three-dimensional filling from a joint level in Theorem 5.12. -/

noncomputable section

open Set Bundle Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

open Topology.Manifold Topology.Morse

variable {E F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Given a regular value of the first map, surjectivity at the joint level and compactness
of the cut-off fiber, the original joint level cannot be the real projective plane. -/
theorem not_homeomorphic_projectivePlane_of_compact_joint_sublevel
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 3)
    (f : M → F) (y : F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hreg : ∀ x, f x = y → Function.Surjective (mfderiv I 𝓘(ℝ, F) f x))
    (b : M → ℝ) (a : ℝ) (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (hjoint : ∀ x, f x = y → b x = a → Function.Surjective
      ((mfderiv I 𝓘(ℝ, F) f x).prod (mfderiv I 𝓘(ℝ) b x)))
    (hcpt : IsCompact {x : M | f x = y ∧ b x ≤ a}) :
    ¬ Nonempty ({x : M // f x = y ∧ b x = a} ≃ₜ
      Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) := by
  let X := {x : M // f x = y}
  have hsub (x : M) (hx : f x = y) :
      _root_.Manifold.IsSubmersionAtOfComplement (MorseModel 3) I 𝓘(ℝ, F) ∞ f x := by
    have h := isSubmersionAtOfComplement_of_surjective_mfderiv f hf x (hreg x hx)
    exact h.trans_F (ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel, hdim]))
  let := submersionFiberChartedSpace f y hsub
  let := submersionFiberIsManifold f y hsub
  let h := fun t : X => b t.val
  have hh : ContMDiff 𝓘(ℝ, MorseModel 3) 𝓘(ℝ) ∞ h :=
    hb.comp (contMDiff_submersionFiberInclusion f y hsub)
  have hreg' (x : X) (hx : h x = a) : mfderiv 𝓘(ℝ, MorseModel 3) 𝓘(ℝ) h x ≠ 0 :=
    mfderiv_height_on_submersionFiber_ne_zero f y hf hsub hreg b hb x
      (hjoint x.val x.property hx)
  have hcpt' : IsCompact {t : X | h t ≤ a} := by
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' {t : X | h t ≤ a} = {x : M | f x = y ∧ b x ≤ a} := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.property, ht⟩
      · rintro ⟨hfy, hba⟩
        exact ⟨⟨x, hfy⟩, hba, rfl⟩
    rwa [he]
  let e : {t : X // h t = a} ≃ₜ {x : M // f x = y ∧ b x = a} :=
    { toFun := fun t => ⟨t.val.val, t.val.property, t.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  rintro ⟨he⟩
  exact not_homeomorphic_projectivePlane_of_compact_regular_sublevel h a hh hreg' hcpt' ⟨e.trans he⟩

end DifferentialGeometry
