/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AmbientCeilingInputs

/-! # A volume ceiling from the real quadratic inequality -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

open ComplexManifold.PotentialCurrent DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

open Matrix
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- Only an upper bound on the metric is needed. Both Gram matrices are
taken in the same real basis of the same tangent space. -/
theorem quadratic_volume {G : Type} [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold IC ∞ G] [T2Space G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (h g : SmoothRiemannianMetric II G) (c : ℝ) (hc : 0 < c)
    (lo : ∀ x v, g.inner x v v ≤ c * h.inner x v v) :
    riemannianVolumeMeasure II G g ≤ ENNReal.ofReal (Real.sqrt (c ^ Module.finrank ℝ E)) •
      riemannianVolumeMeasure II G h := by
  rw [riemannianVolumeMeasure_eq_withDensity h g, ← withDensity_const]
  apply withDensity_mono
  refine Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_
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
  have diff : (c • H - A).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (cp.isHermitian.sub gp.isHermitian) ?_
    intro a
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    unfold A H
    rw [eval, eval]
    exact lo x _
  have bound := real_det_le_det gp diff
  rw [det_smul, Fintype.card_fin] at bound
  rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g x b]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ hp.det_pos).mpr bound)

end MMPCheck.Projective
end
