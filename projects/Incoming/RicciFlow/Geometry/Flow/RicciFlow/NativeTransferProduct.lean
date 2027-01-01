/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSpatialCutoff

/-! # Integrating the product of the two spatial factors -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the three scaled actions directly. No separate unscaled bound
is required for the logarithmic gradient or either truncation gradient. -/
def nativeTransferProductContract : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω), IsProbabilityMeasure ν →
    ∀ (q N K : ℝ) (C L A B : Ω → ℝ), 0 < q →
      Integrable C ν → Integrable L ν → Integrable A ν → Integrable B ν →
      (∀ x, 0 ≤ C x) → (∀ x, 0 ≤ L x) → (∀ x, 0 ≤ A x) → (∀ x, 0 ≤ B x) →
      q * (∫ x, L x ∂ν) ≤ N → q * (∫ x, A x ∂ν) ≤ 4 * N →
      q * (∫ x, B x ∂ν) ≤ (2 * K) ^ 2 * (4 * N) →
      let e := fun x => Real.sqrt (C x)
      let F := fun x => Real.sqrt (1 + e x ^ 2 + q * L x + q * A x + q * B x)
      let c := ∫ x, C x ∂ν
      Integrable e ν ∧ Integrable (fun x => e x * F x) ν ∧
        (∫ x, e x ∂ν) ≤ (∫ x, e x * F x ∂ν) ∧
        (∫ x, e x * F x ∂ν) ≤ Real.sqrt (c * (1 + c + 5 * N + (2 * K) ^ 2 * (4 * N)))

open DifferentialGeometry.Analysis
open private integral_pairing_bound from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

private lemma root_product {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (a b : Ω → ℝ) (ha : Integrable a ν) (hb : Integrable b ν)
    (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, 1 ≤ b x) :
    let u := fun x => Real.sqrt (a x)
    let v := fun x => Real.sqrt (b x)
    Integrable u ν ∧ Integrable (fun x => u x * v x) ν ∧
      (∫ x, u x ∂ν) ≤ (∫ x, u x * v x ∂ν) ∧
      (∫ x, u x * v x ∂ν) ^ 2 ≤ (∫ x, a x ∂ν) * (∫ x, b x ∂ν) := by
  intro u v
  have hu (x) : u x ^ 2 = a x := Real.sq_sqrt (h0 x)
  have hv (x) : v x ^ 2 = b x := Real.sq_sqrt (zero_le_one.trans (h1 x))
  have hle (x) : u x ≤ u x * v x := by
    apply le_mul_of_one_le_right (Real.sqrt_nonneg _)
    exact Real.one_le_sqrt.mpr (h1 x)
  have hi : Integrable (fun x => u x * v x) ν := by
    refine (ha.add hb).mono' (ha.aemeasurable.sqrt.mul hb.aemeasurable.sqrt).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), Pi.add_apply]
    nlinarith only [hu x, hv x, sq_nonneg (u x - v x), sq_nonneg (u x), sq_nonneg (v x)]
  have hj : Integrable u ν := by
    refine hi.mono' ha.aemeasurable.sqrt.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hle x
  refine ⟨hj, hi, integral_mono hj hi hle, integral_pairing_bound _ _ _ ha hb hi ?_⟩
  intro r x
  rw [← hu x, ← hv x]
  nlinarith only [sq_nonneg (r * u x + v x)]

/-- The quantitative bound depends only on the three integrated costs
and the small integral at the base row. -/
theorem native_transfer_product : nativeTransferProductContract := by
  intro Ω _ ν hν q N K C L A B hq hc hl ha hb hc' hl' ha' hb' hL hA hB e F c
  let D := fun x => 1 + C x + q * L x + q * A x + q * B x
  have hi : Integrable (fun x => 1 + C x) ν := (integrable_const _).add hc
  have hj : Integrable (fun x => 1 + C x + q * L x) ν := hi.add (hl.const_mul q)
  have hk : Integrable (fun x => 1 + C x + q * L x + q * A x) ν := hj.add (ha.const_mul q)
  have hd : Integrable D ν := hk.add (hb.const_mul q)
  have hp (x) : 1 ≤ D x := by
    unfold D
    linarith only [hc' x, mul_nonneg hq.le (hl' x), mul_nonneg hq.le (ha' x),
      mul_nonneg hq.le (hb' x)]
  have hD : (∫ x, D x ∂ν) ≤ 1 + c + 5 * N + (2 * K) ^ 2 * (4 * N) := by
    unfold D c
    rw [integral_add hk (hb.const_mul _), integral_add hj (ha.const_mul _),
      integral_add hi (hl.const_mul _), integral_add (integrable_const _) hc,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    linarith only [hL, hA, hB]
  have hh : F = fun x => Real.sqrt (D x) := by
    funext x
    unfold F e D
    rw [Real.sq_sqrt (hc' x)]
  rw [hh]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := root_product C D hc hd hc' hp
  exact ⟨h₁, h₂, h₃, (le_abs_self _).trans (Real.abs_le_sqrt
    (h₄.trans (mul_le_mul_of_nonneg_left hD (integral_nonneg hc'))))⟩

end DifferentialGeometry.PDE.RicciFlow
end
