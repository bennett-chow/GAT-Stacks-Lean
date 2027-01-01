import IndexTheory.Index.KernelCancellationNaturality
import IndexTheory.Index.RegularFredholmKernelOrientation
import IndexTheory.Index.GivenKernelOrientationCoordinates
import Mathlib.Tactic.Linter

/-! The stabilizer-first split of actual regular kernels varies continuously
in the original ambient space. It computes the same orientation as the
Fredholm construction, with no choice of right inverse left in the answer. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ContinuousKernelCancellationFrame
open Module
open DifferentialGeometry.Topology.Manifold
open StabilizedKernelOrientationCancellation

variable {X E F W V S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  (A : X → E →L[ℝ] F) (J : X → W →L[ℝ] F)
  (R : X → F →L[ℝ] E) (hR : ∀ x, (A x).comp (R x) = ContinuousLinearMap.id ℝ F)
  (k : ∀ x, V ≃L[ℝ] (A x).ker) (c : S ≃L[ℝ] W × V)

/-- Actual augmented frame, with the stabilizer placed before the original
kernel. The fixed model identification `c` carries no orientation premise. -/
def augmentedFrame (x : X) : S ≃L[ℝ] ((A x).coprod (J x)).ker :=
  (c.trans ((ContinuousLinearEquiv.refl ℝ W).prodCongr (k x))).trans
    (split (A x) (R x) (hR x) (J x))

theorem augmentedFrame_apply (x : X) (v : S) :
    (augmentedFrame A J R hR k c x v).val =
      ((k x (c v).2 : E) - R x (J x (c v).1), (c v).1) := rfl

theorem continuous_augmentedFrame [TopologicalSpace X] [FiniteDimensional ℝ S]
    (hJ : Continuous J) (hRt : Continuous R)
    (hk : Continuous (fun x => (A x).ker.subtypeL.comp (k x).toContinuousLinearMap)) :
    Continuous (fun x => ((A x).coprod (J x)).ker.subtypeL.comp
      (augmentedFrame A J R hR k c x).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun x => ((k x (c v).2 : E) - R x (J x (c v).1), (c v).1))
  exact ((hk.clm_apply continuous_const).sub
    (hRt.clm_apply (hJ.clm_apply continuous_const))).prodMk continuous_const

theorem split_commutes (x : X) :
    ((LinearEquiv.refl ℝ W).prodCongr (k x).toLinearEquiv).trans
        (split (A x) (R x) (hR x) (J x)).toLinearEquiv =
      c.symm.toLinearEquiv.trans (augmentedFrame A J R hR k c x).toLinearEquiv := by
  apply LinearEquiv.ext
  intro v
  change split (A x) (R x) (hR x) (J x)
    (((ContinuousLinearEquiv.refl ℝ W).prodCongr (k x)) v) =
    split (A x) (R x) (hR x) (J x)
      (((ContinuousLinearEquiv.refl ℝ W).prodCongr (k x)) (c (c.symm v)))
  rw [c.apply_symm_apply]

variable {ιW ιK ιS : Type*}
  [Fintype ιK] [DecidableEq ιK] [Fintype ιS] [DecidableEq ιS]
  (bW : Basis ιW ℝ W) (bV : Basis ιK ℝ V)
  (bK : ∀ x, Basis ιK ℝ (A x).ker) (σ : ιW ⊕ ιK ≃ ιS)

/-- Exact coordinate formula for cancellation, using the actual augmented
frame rather than an abstract orientation package. -/
theorem orientation_coordinates (x : X)
    (o : Orientation ℝ ((A x).coprod (J x)).ker ιS) :
    orientation (A x) (R x) (hR x) (J x) bW (bK x) σ o =
      Orientation.map ιK (k x).toLinearEquiv
        (splitInducedOrientation bW bV σ c.symm.toLinearEquiv
          (Orientation.map ιS (augmentedFrame A J R hR k c x).symm.toLinearEquiv o)) := by
  symm
  apply KernelCancellationNaturality.inducedOrientation_naturality
    bW bV (bK x) σ c.symm.toLinearEquiv
    (split (A x) (R x) (hR x) (J x)).toLinearEquiv
    (k x).toLinearEquiv (augmentedFrame A J R hR k c x).toLinearEquiv
    (split_commutes A J R hR k c x)
  change ((Orientation.map ιS (augmentedFrame A J R hR k c x).symm.toLinearEquiv).trans
    (Orientation.map ιS (augmentedFrame A J R hR k c x).toLinearEquiv)) o = o
  rw [StableOrientationChoice.orientation_map_trans]
  have hid : (augmentedFrame A J R hR k c x).symm.toLinearEquiv.trans
      (augmentedFrame A J R hR k c x).toLinearEquiv = LinearEquiv.refl ℝ _ := by
    apply LinearEquiv.ext
    intro v
    exact (augmentedFrame A J R hR k c x).apply_symm_apply v
  rw [hid, Orientation.map_refl]
  rfl

/-- The same local coordinate formula computes the globally defined
Fredholm cancellation, although its internal right inverse need not vary
continuously. -/
theorem regular_orientation_coordinates [Fintype ιW]
    (hA : ∀ x, (A x).IsFredholm) (hreg : ∀ x, Function.Surjective (A x)) (x : X)
    (o : Orientation ℝ ((A x).coprod (J x)).ker ιS) :
    RegularFredholmKernelOrientation.cancelledOrientation
      (A x) (hA x) (hreg x) (J x) bW (bK x) σ o =
      Orientation.map ιK (k x).toLinearEquiv
        (splitInducedOrientation bW bV σ c.symm.toLinearEquiv
          (Orientation.map ιS (augmentedFrame A J R hR k c x).symm.toLinearEquiv o)) := by
  rw [RegularFredholmKernelOrientation.cancelledOrientation_eq
    (A x) (hA x) (hreg x) (J x) bW (bK x) σ (R x) (hR x)]
  exact orientation_coordinates A J R hR k c bW bV bK σ x o

end IndexTheory.Index.ContinuousKernelCancellationFrame
#lint- only unusedArguments simpNF checkType synTaut
