/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import DominatedUpperInputs

/-! # Bound the full quadratic form by the physical density and a lower form -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open Matrix DifferentialGeometry.Integral.Measure

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [ConnectedSpace G] in
/-- Apply the relative determinant theorem in one arbitrary real basis.
Both Gram determinants use this basis, so its Jacobian cancels. -/
theorem density_ceiling (h g : SmoothRiemannianMetric II G) : DensityCeiling h g := by
  intro x c hc lo v
  let n := Module.finrank ℝ E
  let b : Module.Basis (Fin n) ℝ (TangentSpace II x) := Module.finBasis ℝ _
  let H := MixedTrace.metricGram h x b
  let A := MixedTrace.metricGram g x b
  have hp : H.PosDef := MixedTrace.metricGram_posDef h x b
  have gp : A.PosDef := MixedTrace.metricGram_posDef g x b
  have eval (k : SmoothRiemannianMetric II G) (a : Fin n → ℝ) :
      a ⬝ᵥ (MixedTrace.metricGram k x b *ᵥ a) =
        k.inner x (b.equivFun.symm a) (b.equivFun.symm a) := by
    let B : LinearMap.BilinForm ℝ (TangentSpace II x) := (k.inner x).toLinearMap₁₂
    have hB : MixedTrace.metricGram k x b = B.toMatrix b := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    rw [hB, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    rfl
  have cp : (c • H).PosDef := hp.smul hc
  have diff : (A - c • H).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (gp.isHermitian.sub cp.isHermitian) ?_
    intro a
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    unfold A H
    rw [eval, eval]
    exact lo _
  have bound := (native_relative_det n A (c • H) cp diff).dotProduct_mulVec_nonneg (b.equivFun v)
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg, det_smul, Fintype.card_fin] at bound
  have eq : riemannianVolumeDensity h g x ^ 2 = A.det / H.det := by
    rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g x b]
    exact Real.sq_sqrt (div_nonneg gp.det_pos.le hp.det_pos.le)
  rw [eq]
  have he (k : SmoothRiemannianMetric II G) :
      b.equivFun v ⬝ᵥ (MixedTrace.metricGram k x b *ᵥ b.equivFun v) = k.inner x v v := by
    rw [eval, b.equivFun.symm_apply_apply]
  rw [← he h, ← he g]
  have er : A.det / H.det / c ^ Module.finrank ℝ E = A.det / (c ^ n * H.det) := by
    unfold n
    ring
  rw [er, mul_assoc]
  exact bound

end MMPCheck.Projective
end
