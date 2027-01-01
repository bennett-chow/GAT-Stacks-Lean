/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime

/-! # Time derivative of a mixed gradient pairing under a metric variation

If `∂_t g = -2 Q` at a point and the differentials of `u, v` vary with derivatives
`d u̇, d v̇`, then
`∂_t g(∇u, ∇v) = 2 Q(∇u, ∇v) + g(∇u̇, ∇v) + g(∇u, ∇v̇)`.
This is the bilinear form of DifferentialGeometry's `normGradSq_time`.
-/
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Time derivative of the gradient pairing** at a fixed point, for a metric variation
`∂_t g = -2 Q`. -/
theorem gradientPairing_time {x : M} {t : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (u v : Real → M → Real) (ut vt : M → Real)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hdu : ∀ X : TangentSpace I x,
      HasDerivAt (fun r : Real => mvfderiv (I := I) (u r) x X) (mvfderiv (I := I) ut x X) t)
    (hdv : ∀ X : TangentSpace I x,
      HasDerivAt (fun r : Real => mvfderiv (I := I) (v r) x X) (mvfderiv (I := I) vt x X) t) :
    HasDerivAt
      (fun r : Real =>
        (g r).inner x (gradientFun (I := I) (g r) (u r) x) (gradientFun (I := I) (g r) (v r) x))
      (2 * Q (fun a : Fin 2 =>
          if a = 0 then gradientFun (I := I) (g t) (u t) x
          else gradientFun (I := I) (g t) (v t) x) +
        (g t).inner x (gradientFun (I := I) (g t) ut x) (gradientFun (I := I) (g t) (v t) x) +
        (g t).inner x (gradientFun (I := I) (g t) (u t) x)
          (gradientFun (I := I) (g t) vt x)) t := by
  let A : Real → Tensor0SSpace 1 I x := fun r => differential1FormFun (I := I) (u r) x
  let B : Real → Tensor0SSpace 1 I x := fun r => differential1FormFun (I := I) (v r) x
  let Adot : Tensor0SSpace 1 I x := differential1FormFun (I := I) ut x
  let Bdot : Tensor0SSpace 1 I x := differential1FormFun (I := I) vt x
  have hone (w : Fin 1 → TangentSpace I x) : w = fun _ : Fin 1 => w 0 := by
    funext i
    exact congrArg w (Subsingleton.elim i 0)
  have hA (w : Fin 1 → TangentSpace I x) :
      HasDerivAt (fun r : Real => A r w) (Adot w) t := by
    rw [hone w]
    simpa only [A, Adot, differential1FormFun_apply_eq_mvfderiv] using hdu (w 0)
  have hB (w : Fin 1 → TangentSpace I x) :
      HasDerivAt (fun r : Real => B r w) (Bdot w) t := by
    rw [hone w]
    simpa only [B, Bdot, differential1FormFun_apply_eq_mvfderiv] using hdv (w 0)
  have hbase := hasDerivAt_inner0S_of_metric_variation_in_basis (I := I) g Q A B Adot Bdot
    (Module.finBasis Real (TangentSpace I x)) hg hA hB
  rw [metricVariationContract_one] at hbase
  have hsharp (m : SmoothRiemannianMetric I M) (w : M → Real) :
      cotangentSharp (I := I) m x (differential1FormFun (I := I) w x) =
        gradientFun (I := I) m w x := by
    apply tangentFlatLinear_injective (I := I) m x
    ext X
    change m.inner x
        (cotangentSharp (I := I) m x (differential1FormFun (I := I) w x)) X =
      m.inner x (gradientFun (I := I) m w x) X
    rw [cotangentSharp_inner, cotangentToDual_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun (I := I) m w x X
  have hpair (m : SmoothRiemannianMetric I M) (w z : M → Real) :
      inner0S (I := I) m x 1 (differential1FormFun (I := I) w x)
          (differential1FormFun (I := I) z x) =
        m.inner x (gradientFun (I := I) m w x) (gradientFun (I := I) m z x) := by
    rw [inner0S_one_eq_cotangent, cotangentInner_eq_sharp, hsharp m w, hsharp m z]
  dsimp only [A, B, Adot, Bdot] at hbase
  rw [hsharp (g t) (u t), hsharp (g t) (v t), hpair, hpair] at hbase
  exact hbase.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => (hpair (g r) (u r) (v r)).symm)

end DifferentialGeometry.Geometry.Operator
