import Continuation.SignatureTensorMetrics.CotangentMetric
import Continuation.SignatureOriginalCurvature.CurvatureSlots

/-! Original inverse-metric cotangent expansion and mixed curvature contraction. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {x : M}

theorem oneForm_eq_sum_inv_flat
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    β =
      ∑ p : Idx,
        (∑ q : Idx, gInv p q * β (fun _ : Fin 1 => basis q)) •
          dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) (basis p)) := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  ext V
  have hsharp := cotangentSharp_eq_sum_inv (I := I) g x basis gInv hinv β
  have hpair :
      cotangentToDual (I := I) β V =
        g.inner x
          (∑ p : Idx,
            (∑ q : Idx, gInv p q * cotangentToDual (I := I) β (basis q)) •
              basis p) V := by
    calc
      cotangentToDual (I := I) β V =
          g.inner x (cotangentSharp (I := I) g x β) V := by
            rw [cotangentSharp_inner]
      _ =
          g.inner x
            (∑ p : Idx,
              (∑ q : Idx, gInv p q * cotangentToDual (I := I) β (basis q)) •
                basis p) V := by
            rw [hsharp]
  simpa [tangentFlatLinear_apply, cotangentToDual_apply, map_sum, Finset.sum_mul,
    smul_eq_mul] using hpair

theorem rm13_oneForm_apply_eq_sum_inv_flat
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y Z : TangentSpace I x) :
    Rm13 β (vec3 X Y Z) =
      ∑ p : Idx,
        (∑ q : Idx, gInv p q * β (fun _ : Fin 1 => basis q)) *
          Rm13
            (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) (basis p)))
            (vec3 X Y Z) := by
  have hβ := oneForm_eq_sum_inv_flat (I := I) g basis gInv hinv β
  calc
    Rm13 β (vec3 X Y Z)
        =
      Rm13
        (∑ p : Idx,
          (∑ q : Idx, gInv p q * β (fun _ : Fin 1 => basis q)) •
            dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) (basis p)))
        (vec3 X Y Z) :=
          congrArg (fun γ => Rm13 γ (vec3 X Y Z)) hβ
    _ =
      ∑ p : Idx,
        (∑ q : Idx, gInv p q * β (fun _ : Fin 1 => basis q)) *
          Rm13
            (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) (basis p)))
            (vec3 X Y Z) := by
          rw [_root_.map_sum Rm13]
          rw [_root_.sum_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_smul]
          rfl

end DifferentialGeometry.Geometry.Curvature
