/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import QuadraticTrace

/-! # Signed curvature error in the actual smoothing metric -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent

/-- Both signs of the curvature term are controlled by the same
nonnegative error, with no dimension-dependent loss. -/
theorem signed_loss {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric I G)
    (H : Form E G 2) (R : ι → Form E G 2) (a : ι → ℝ) (z : ι → G → ℝ) :
    SignedLoss g H R a z := by
  intro hp hz bound
  let L (i : ι) (x : G) :=
    raisedEndomorphism g (R i) x + (2 * z i x) • raisedEndomorphism g H x
  have value (i : ι) (x : G) (v : TangentSpace I x) :
      g.inner x (L i x v) v =
      R i x ![v, canonicalRealTangentJ x v] +
        2 * z i x * H x ![v, canonicalRealTangentJ x v] := by
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, inner_raisedEndomorphism]
  have eq (i : ι) (x : G) : LinearMap.trace ℝ _ (L i x) =
      realTrace g (R i) x + 2 * z i x * realTrace g H x := by
    simp only [L, map_add, map_smul, smul_eq_mul, realTrace]
  have ab (i : ι) (x : G) (v : TangentSpace I x) :
      |R i x ![v, canonicalRealTangentJ x v]| ≤ g.inner x (L i x v) v := by
    rw [value]
    exact abs_le.mpr ⟨by linarith [bound i x v],
      by linarith [mul_nonneg (hz i x) (hp x v)]⟩
  have tr (i : ι) (x : G) := quadratic_trace g x (L i x)
    (fun v => (abs_nonneg _).trans (ab i x v))
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply Finset.sum_nonneg
    intro i _
    rw [← eq]
    exact mul_nonneg (abs_nonneg _) (tr i x).1
  · intro x v
    unfold smoothingLoss
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc, ← eq]
    exact mul_le_mul_of_nonneg_left ((ab i x v).trans ((tr i x).2 v)) (abs_nonneg _)
  · intro hr hh
    have int (i : ι) : Integrable (fun x =>
        |a i| * (realTrace g (R i) x + 2 * z i x * realTrace g H x)) (vol g) := by
      simp only [mul_assoc]
      exact ((hr i).add ((hh i).const_mul 2)).const_mul _
    refine ⟨integrable_finsetSum _ (fun i _ => int i), ?_⟩
    unfold smoothingLoss
    rw [integral_finsetSum _ (fun i _ => int i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc]
    rw [integral_const_mul, integral_add (hr i) ((hh i).const_mul 2), integral_const_mul]

end MMPCheck.Projective
end
