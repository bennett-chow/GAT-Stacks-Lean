import IndexTheory.Index.UpstreamSplitInducedOrientation
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linter

/-! Adding a vertical component to complementary vectors does not change
the induced orientation. The proof constructs the full shear isotopy. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.SplitOrientationShear

open DifferentialGeometry.Topology.Manifold

variable {W K S : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

def shear (C : K →L[ℝ] W) : (W × K) ≃L[ℝ] (W × K) :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearMap.fst ℝ W K) + C.comp (ContinuousLinearMap.snd ℝ W K)).prod
      (ContinuousLinearMap.snd ℝ W K))
    (((ContinuousLinearMap.fst ℝ W K) - C.comp (ContinuousLinearMap.snd ℝ W K)).prod
      (ContinuousLinearMap.snd ℝ W K))
    (fun v => Prod.ext (add_sub_cancel_right v.1 (C v.2)) rfl)
    (fun v => Prod.ext (sub_add_cancel v.1 (C v.2)) rfl)

theorem shear_apply (C : K →L[ℝ] W) (v : W × K) :
    shear C v = (v.1 + C v.2, v.2) := rfl

theorem shear_zero : shear (0 : K →L[ℝ] W) = ContinuousLinearEquiv.refl ℝ (W × K) := by
  apply ContinuousLinearEquiv.ext
  funext v
  change (v.1 + 0, v.2) = v
  exact Prod.ext (add_zero v.1) rfl

theorem orientation_shear
    {ιW ιK ιS : Type*} [Fintype ιW]
    [Fintype ιK] [DecidableEq ιK] [Fintype ιS] [DecidableEq ιS]
    (bW : Module.Basis ιW ℝ W) (bK : Module.Basis ιK ℝ K)
    (σ : ιW ⊕ ιK ≃ ιS) (L : (W × K) ≃L[ℝ] S)
    (C : K →L[ℝ] W) (o : Orientation ℝ S ιS) :
    splitInducedOrientation bW bK σ ((shear C).trans L).toLinearEquiv o =
      splitInducedOrientation bW bK σ L.toLinearEquiv o := by
  let : FiniteDimensional ℝ W := bW.finiteDimensional_of_finite
  let : FiniteDimensional ℝ K := bK.finiteDimensional_of_finite
  let H : ℝ → (W × K) ≃L[ℝ] S := fun t => (shear (t • C)).trans L
  have hH : Continuous (fun t => (H t : (W × K) →L[ℝ] S)) := by
    apply continuous_clm_apply.mpr
    intro v
    change Continuous (fun t : ℝ => L (v.1 + t • C v.2, v.2))
    fun_prop
  have h : IsLocallyConstant (fun t => splitInducedOrientation bW bK σ (H t).toLinearEquiv o) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    exact splitInducedOrientation_eventually_eq bW bK σ H t hH.continuousAt o
  have hz : (shear (0 : K →L[ℝ] W)).trans L = L := by
    apply ContinuousLinearEquiv.ext
    funext v
    change L (v.1 + 0, v.2) = L v
    rw [add_zero]
  simpa only [H, one_smul, zero_smul, hz] using h.apply_eq_of_preconnectedSpace 1 0

end IndexTheory.Index.SplitOrientationShear

#lint- only unusedArguments simpNF checkType synTaut
