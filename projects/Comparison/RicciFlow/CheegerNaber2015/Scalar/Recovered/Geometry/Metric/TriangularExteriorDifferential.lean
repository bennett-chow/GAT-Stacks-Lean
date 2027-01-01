/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.InnerProductSpace.ExteriorMatrixRows
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExterior

/-! Positive triangular transformations of actual original differential prefixes. -/
noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Bundle Manifold Finset Matrix
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual differential prefix of a positively triangularly transformed
coordinate map scales by the corresponding diagonal product in the original
Riemannian cotangent metric. The original coordinates need only be
differentiable at the point; the original prefix may vanish. -/
theorem norm_exterior_mfderiv_positive_lowerTriangular_prefix
    (g : SmoothRiemannianMetric I M) {l m : ℕ}
    (A : Matrix (Fin (l + m)) (Fin (l + m)) ℝ)
    (hA : A.IsLowerTriangular) (hpos : ∀ i, 0 < A i i)
    (u : Fin (l + m) → M → ℝ) (x : M)
    (hu : ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ l (show Fin l → TangentSpace I x →L[ℝ] ℝ from
      fun i => mfderiv I 𝓘(ℝ, ℝ) (fun y => ∑ a, A (Fin.castAdd m i) a * u a y) x)‖ =
      (∏ i : Fin l, A (Fin.castAdd m i) (Fin.castAdd m i)) *
        ‖exteriorPower.ιMulti ℝ l (show Fin l → TangentSpace I x →L[ℝ] ℝ from
          fun i => mfderiv I 𝓘(ℝ, ℝ) (u (Fin.castAdd m i)) x)‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  have hrow (i : Fin (l + m)) :
      mfderiv I 𝓘(ℝ, ℝ) (fun y => ∑ a, A i a * u a y) x =
        ∑ a, A i a • mfderiv I 𝓘(ℝ, ℝ) (u a) x := by
    have hfun : (fun y => ∑ a, A i a * u a y) = ∑ a, A i a • u a := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact (HasMFDerivAt.sum (t := Finset.univ)
      (fun a _ => (hu a).hasMFDerivAt.const_smul (A i a))).mfderiv
  have hnorm := exteriorPower.norm_ιMulti_positive_lowerTriangular_prefix
    (E := TangentSpace I x →L[ℝ] ℝ) (l := l) (m := m)
    A hA hpos (fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)
  dsimp only
  calc
    _ = ‖exteriorPower.ιMulti ℝ l (show Fin l → TangentSpace I x →L[ℝ] ℝ from
        fun i => ∑ a, A (Fin.castAdd m i) a • mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖ :=
      congrArg (fun v : Fin l → TangentSpace I x →L[ℝ] ℝ => ‖exteriorPower.ιMulti ℝ l v‖)
        (funext fun i => hrow (Fin.castAdd m i))
    _ = _ := by simpa only using! hnorm.2

end DifferentialGeometry
