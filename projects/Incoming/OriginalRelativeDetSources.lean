/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeDet
import OriginalFormLineBoundSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Inverse comparison on the same original forms -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

/-- The full real exponent is sufficient. The determinant ratio
is exactly the square of the physical form volume ratio. -/
def nativeInverseBoundContract : Prop :=
  ∀ (Ω θ : DifferentialForm II M 2) (y : M) (a : ℝ), IsReal11 Ω → IsReal11 θ →
    PosAt Ω y → PosAt θ y → 1 ≤ a →
    (∀ v : TangentSpace II y, θ y ![v, JJ y v] ≤ a * Ω y ![v, JJ y v]) →
    ∀ v : TangentSpace II y, Ω y ![v, JJ y v] ≤
      (a ^ Module.finrank ℝ E * (volumeRatio Ω θ y) ^ 2) * θ y ![v, JJ y v]

private theorem twisted_gram_nonneg (η : DifferentialForm II M 2) (y : M)
    (h : (twistedGram η y).PosSemidef) : SemiposAt η y := by
  intro v
  let b := Module.finBasis ℝ E
  let w := b.equivFun (v : E)
  have hw : b.equivFun.symm w = (v : E) := b.equivFun.symm_apply_apply _
  have hh := h.dotProduct_mulVec_nonneg w
  rw [star_trivial, twistedGram_eq_gram] at hh
  have hl := dotProduct_gram_mulVec (V := E) b (η y) (JJ y) w
  rw [hw] at hl
  rw [hl] at hh
  exact hh

/-- Apply the real estimate to aΩ and θ at the given point, then
drop the scale from the left since a ≥ 1. -/
theorem native_inverse_bound : nativeInverseBoundContract (E := E) (M := M) := by
  intro Ω θ y a ho ht hop htp ha h v
  have hb := twistedGram_posDef ht htp
  have hg := twistedGram_posDef ho hop
  have hs : SemiposAt (a • Ω - θ) y := by
    intro w
    rw [form_sub_apply, form_smul_apply]
    exact sub_nonneg.mpr (h w)
  have hd := twistedGram_posSemidef (isReal11_sub (isReal11_smul a ho) ht) hs
  rw [twistedGram_sub, twistedGram_smul] at hd
  have he := native_relative_det _ _ _ hb hd
  let D := a ^ Module.finrank ℝ E * (volumeRatio Ω θ y) ^ 2
  have hD : (a • twistedGram Ω y).det / (twistedGram θ y).det = D := by
    unfold D volumeRatio
    rw [Matrix.det_smul, Fintype.card_fin,
      Real.sq_sqrt (div_nonneg hg.det_pos.le hb.det_pos.le), mul_div_assoc]
  rw [hD] at he
  have hu : SemiposAt (D • θ - a • Ω) y := by
    apply twisted_gram_nonneg
    rw [twistedGram_sub, twistedGram_smul, twistedGram_smul]
    exact he
  have hi := hu v
  rw [form_sub_apply, form_smul_apply, form_smul_apply] at hi
  have hv : 0 ≤ Ω y ![v, JJ y v] := by
    by_cases hv : v = 0
    · rw [hv]
      exact le_of_eq ((Ω y).map_coord_zero 0 rfl).symm
    exact (hop v hv).le
  exact (le_mul_of_one_le_left hv ha).trans (sub_nonneg.mp hi)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_inverse_bound))

end DifferentialGeometry.PDE.RicciFlow
end
