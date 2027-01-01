import IndexTheory.Index.OrbitPhaseOrientation
import IndexTheory.Index.GivenKernelOrientationCoordinates
import Mathlib.Tactic.Linter

/-! Extend an actual continuous phase-kernel frame by the original orbit
tangent, and compute the exact induced orientation in that frame. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ContinuousOrbitPhaseFrame
open Module
open DifferentialGeometry.Topology.Manifold

variable {X E F V S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  (A : X → E →L[ℝ] F) (L : X → E →L[ℝ] ℝ) (w : X → E)
  (hw : ∀ x, A x (w x) = 0) (hL : ∀ x, L x (w x) ≠ 0)
  (k : ∀ x, V ≃L[ℝ] ((A x).prod (L x)).ker) (c : S ≃L[ℝ] ℝ × V)

/-- The first coordinate multiplies the original orbit vector itself. -/
def equationFrame (x : X) : S ≃L[ℝ] (A x).ker :=
  (c.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (k x))).trans
    (OrbitDirectionKernelSplit.split (A x) (L x) (w x) (hw x) (hL x))

theorem equationFrame_apply (x : X) (v : S) :
    (equationFrame A L w hw hL k c x v).val =
      (c v).1 • w x + (k x (c v).2 : E) := rfl

theorem continuous_equationFrame [TopologicalSpace X] [FiniteDimensional ℝ S]
    (hwt : Continuous w)
    (hk : Continuous (fun x =>
      ((A x).prod (L x)).ker.subtypeL.comp (k x).toContinuousLinearMap)) :
    Continuous (fun x => (A x).ker.subtypeL.comp
      (equationFrame A L w hw hL k c x).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun x => (c v).1 • w x + (k x (c v).2 : E))
  exact (continuous_const.smul hwt).add (hk.clm_apply continuous_const)

theorem split_commutes (x : X) :
    ((LinearEquiv.refl ℝ ℝ).prodCongr (k x).toLinearEquiv).trans
        (OrbitDirectionKernelSplit.split (A x) (L x) (w x) (hw x) (hL x)).toLinearEquiv =
      c.symm.toLinearEquiv.trans (equationFrame A L w hw hL k c x).toLinearEquiv := by
  apply LinearEquiv.ext
  intro v
  change OrbitDirectionKernelSplit.split (A x) (L x) (w x) (hw x) (hL x)
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (k x)) v) =
    OrbitDirectionKernelSplit.split (A x) (L x) (w x) (hw x) (hL x)
      (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (k x)) (c (c.symm v)))
  rw [c.apply_symm_apply]

theorem orientation_coordinates {ιK ιS : Type*}
    [Fintype ιK] [DecidableEq ιK] [Fintype ιS] [DecidableEq ιS]
    (bV : Basis ιK ℝ V) (bK : ∀ x, Basis ιK ℝ ((A x).prod (L x)).ker)
    (σ : Fin 1 ⊕ ιK ≃ ιS) (x : X) (o : Orientation ℝ (A x).ker ιS) :
    OrbitPhaseOrientation.orientation (A x) (L x) (w x) (hw x) (hL x) (bK x) σ o =
      Orientation.map ιK (k x).toLinearEquiv
        (splitInducedOrientation (Basis.singleton (Fin 1) ℝ) bV σ c.symm.toLinearEquiv
          (Orientation.map ιS (equationFrame A L w hw hL k c x).symm.toLinearEquiv o)) := by
  symm
  apply KernelCancellationNaturality.inducedOrientation_naturality
    (Basis.singleton (Fin 1) ℝ) bV (bK x) σ c.symm.toLinearEquiv
    (OrbitDirectionKernelSplit.split (A x) (L x) (w x) (hw x) (hL x)).toLinearEquiv
    (k x).toLinearEquiv (equationFrame A L w hw hL k c x).toLinearEquiv
    (split_commutes A L w hw hL k c x)
  change ((Orientation.map ιS (equationFrame A L w hw hL k c x).symm.toLinearEquiv).trans
    (Orientation.map ιS (equationFrame A L w hw hL k c x).toLinearEquiv)) o = o
  rw [StableOrientationChoice.orientation_map_trans]
  have hid : (equationFrame A L w hw hL k c x).symm.toLinearEquiv.trans
      (equationFrame A L w hw hL k c x).toLinearEquiv = LinearEquiv.refl ℝ _ := by
    apply LinearEquiv.ext
    intro v
    exact (equationFrame A L w hw hL k c x).apply_symm_apply v
  rw [hid, Orientation.map_refl]
  rfl

end IndexTheory.Index.ContinuousOrbitPhaseFrame
#lint- only unusedArguments simpNF checkType synTaut
