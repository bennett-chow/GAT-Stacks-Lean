import IndexTheory.Index.StabilizedKernelOrientationCancellation
import Mathlib.Tactic.Linter

/-! Naturality of stabilizer-first orientation cancellation. The augmented
orientation and the commuting square are the inputs. Preservation of the
cancelled orientation is the conclusion, not an additional premise. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.KernelCancellationNaturality

open DifferentialGeometry.Topology.Manifold

variable {W K K' S S' : Type*}
  [AddCommGroup W] [Module ℝ W]
  [AddCommGroup K] [Module ℝ K] [AddCommGroup K'] [Module ℝ K']
  [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  {ιW ιK ιS : Type*}

theorem splitFrame_naturality
    (bW : Module.Basis ιW ℝ W) (bK : Module.Basis ιK ℝ K)
    (σ : ιW ⊕ ιK ≃ ιS)
    (L : (W × K) ≃ₗ[ℝ] S) (L' : (W × K') ≃ₗ[ℝ] S')
    (gK : K ≃ₗ[ℝ] K') (gS : S ≃ₗ[ℝ] S')
    (h : ((LinearEquiv.refl ℝ W).prodCongr gK).trans L' = L.trans gS) :
    splitFrameBasis bW (bK.map gK) σ L' = (splitFrameBasis bW bK σ L).map gS := by
  apply Module.Basis.eq_of_apply_eq
  intro i
  obtain ⟨j, rfl⟩ := σ.surjective i
  cases j with
  | inl j =>
    have he := LinearEquiv.congr_fun h (bW j, 0)
    simpa only [splitFrameBasis_apply_inl, Module.Basis.map_apply,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, map_zero] using he
  | inr j =>
    have he := LinearEquiv.congr_fun h (0, bK j)
    simpa only [splitFrameBasis_apply_inr, Module.Basis.map_apply,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply] using he

variable [Fintype ιK] [DecidableEq ιK] [Fintype ιS] [DecidableEq ιS]

theorem inducedOrientation_naturality
    (bW : Module.Basis ιW ℝ W) (bK : Module.Basis ιK ℝ K)
    (bK' : Module.Basis ιK ℝ K') (σ : ιW ⊕ ιK ≃ ιS)
    (L : (W × K) ≃ₗ[ℝ] S) (L' : (W × K') ≃ₗ[ℝ] S')
    (gK : K ≃ₗ[ℝ] K') (gS : S ≃ₗ[ℝ] S')
    (h : ((LinearEquiv.refl ℝ W).prodCongr gK).trans L' = L.trans gS)
    (o : Orientation ℝ S ιS) (o' : Orientation ℝ S' ιS)
    (ho : Orientation.map ιS gS o = o') :
    Orientation.map ιK gK (splitInducedOrientation bW bK σ L o) =
      splitInducedOrientation bW bK' σ L' o' := by
  classical
  rw [splitInducedOrientation_basis_independent bW bK' (bK.map gK) σ L' o',
    splitInducedOrientation, splitInducedOrientation,
    splitFrame_naturality bW bK σ L L' gK gS h,
    Module.Basis.orientation_map, Module.Basis.orientation_map, ← ho]
  have he := (Orientation.map ιS gS).injective.eq_iff
    (a := (splitFrameBasis bW bK σ L).orientation) (b := o)
  by_cases hc : (splitFrameBasis bW bK σ L).orientation = o
  · rw [ite_eq_left hc, ite_eq_left (he.mpr hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun hh => hc (he.mp hh)), Orientation.map_neg]

end IndexTheory.Index.KernelCancellationNaturality

#lint- only unusedArguments simpNF checkType synTaut
