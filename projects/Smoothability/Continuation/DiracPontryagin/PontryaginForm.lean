import Continuation.DiracPontryagin.LeviCivitaCurvature
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases

/-! Selected original Pontryagin form, with unchanged curvature and normalization.
Source: IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252,
Geometry/PontryaginForm4.lean; Euclidean4 from Geometry/EulerDensity4.lean.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

abbrev Euclidean4 := EuclideanSpace ℝ (Fin 4)

namespace IndexTheory

private theorem continuous_multilinear_of_finiteDimensional
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    (f : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) : Continuous f := by
  let b := Module.finBasis ℝ E
  have hf : ⇑f = fun v => ∑ r : Fin 4 → Fin (Module.finrank ℝ E),
      (∏ i, b.coord (r i) (v i)) * f (fun i => b (r i)) := by
    funext v
    have hv : v = fun i => ∑ j, b.coord j (v i) • b j := by
      funext i
      simp only [Module.Basis.coord_apply]
      exact (b.sum_repr (v i)).symm
    conv_lhs => rw [hv]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hf]
  refine continuous_finsetSum _ fun r _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ => ?_
  exact (b.coord (r i)).continuous_of_finiteDimensional.comp (continuous_apply i)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The four-linear map `v ↦ tr(R(v₀,v₁) ∘ R(v₂,v₃))` of the Levi-Civita curvature. -/
private def pontryaginTraceMultilinear (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (x : M) : MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace 𝓘(ℝ, Euclidean4) x) ℝ where
  toFun v := LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
    ((riemannOp (LeviCivita g) x (v 0) (v 1)).toLinearMap.comp
      (riemannOp (LeviCivita g) x (v 2) (v 3)).toLinearMap)
  map_update_add' v i a b := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp [LinearMap.add_comp, LinearMap.comp_add]
  map_update_smul' v i r a := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp [LinearMap.smul_comp, LinearMap.comp_smul]

private def pontryaginTraceMap (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace 𝓘(ℝ, Euclidean4) x) ℝ where
  toMultilinearMap := pontryaginTraceMultilinear g x
  cont := by
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      inferInstanceAs (FiniteDimensional ℝ Euclidean4)
    exact continuous_multilinear_of_finiteDimensional _

/-- The Chern–Weil first Pontryagin form `-(1/(8π²)) tr(Ω ∧ Ω)` at `x`, with
`(α ∧ β)(v₀,…,v₃) = (1/(2!2!)) Σ_σ sgn σ α(v_σ0,v_σ1) β(v_σ2,v_σ3)` and `Ω` the
actual curvature of the Levi-Civita connection on the tangent bundle. -/
def pontryaginFormAt (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ :=
  (-(1 / (8 * Real.pi ^ 2)) * (1 / 4)) •
    ContinuousMultilinearMap.alternatization (pontryaginTraceMap g x)

/-- The permutation-sum formula for the Pontryagin form. -/
theorem pontryaginFormAt_apply (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (v : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    pontryaginFormAt g x v = -(1 / (8 * Real.pi ^ 2)) * (1 / 4) *
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
          ((riemannOp (LeviCivita g) x (v (σ 0)) (v (σ 1))).toLinearMap.comp
            (riemannOp (LeviCivita g) x (v (σ 2)) (v (σ 3))).toLinearMap) := by
  rw [pontryaginFormAt, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl


end IndexTheory
