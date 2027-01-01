/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup
import RicciFlow.Geometry.Curvature.SectionalPinching

/-! # Hamilton's pinching inequality in scalar-power form -/

set_option autoImplicit false

open Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- The ratio estimate, written as a pointwise bound on the squared norm of
trace-free Ricci throughout the smooth solution's actual time interval. -/
theorem exists_traceFreeRicciNormSq_le_scalar_rpow
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle (1 : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    {omega : ℝ} (homega : 0 < omega) (hM : isClosedThreeManifold (I := I) (M := M))
    (g₀ : SmoothRiemannianMetric I M) (hpos : positiveRicciMetric g₀)
    (P : HamiltonFiniteTimeFlow g₀)
    (hD : P.D = RealTimeInterval.closedOpen 0 omega homega) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ t ∈ P.D.carrier, ∀ x : M,
      traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x ≤
        C * (P.S.scalar t x) ^ (2 - δ) := by
  obtain ⟨δ, C, hδ, hδ₁, hC, hratio⟩ :=
    hamilton_pinching_implies_pinch_estimate homega hM g₀ hpos P hD
  refine ⟨δ, C, hδ, hδ₁, hC, ?_⟩
  intro t ht x
  have hR := hamilton_scalar_positive homega hM g₀ hpos P hD t ht x
  have h := (div_le_iff₀ (sq_pos_of_pos hR)).mp (hratio t ht x)
  change _ ≤ (C * P.S.scalar t x ^ (-δ)) * P.S.scalar t x ^ 2 at h
  rw [mul_assoc, ← Real.rpow_two (P.S.scalar t x), ← Real.rpow_add hR] at h
  rw [show (2 : ℝ) - δ = -δ + 2 by ring]
  exact h

/-- On every rescaled record slice, the same bound controls every point and
every orthonormal three-frame, including frames which vary with the record. -/
theorem exists_uniform_record_sectional_error
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle (1 : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    {omega : ℝ} (homega : 0 < omega) (hM : isClosedThreeManifold (I := I) (M := M))
    (g₀ : SmoothRiemannianMetric I M) (hpos : positiveRicciMetric g₀)
    (P : HamiltonFiniteTimeFlow g₀)
    (hD : P.D = RealTimeInterval.closedOpen 0 omega homega)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ (i : ℕ) (x : M),
      let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
      ∀ (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)), OrthonormalBasisAt g x b →
        |DifferentialGeometry.Geometry.Riemannian.sectionalCurvature g x (b 0) (b 1) -
          metricScalarAt g x / 6| ≤ Real.sqrt (C * hamiltonBlowupScale P Q i ^ (-δ)) := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨δ, C, hδ, hδ₁, hC, hbound⟩ :=
    hamilton_rescaled_tracefree_ricci_norm_sq_at_zero_bound P Q hsel
      (hamilton_scalar_positive homega hM g₀ hpos P hD)
      (hamilton_pinching_implies_pinch_estimate homega hM g₀ hpos P hD)
  refine ⟨δ, C, hδ, hδ₁, hC, ?_⟩
  intro i x
  dsimp only
  intro b hb
  let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
  apply (DimensionThree.abs_sectionalCurvature_sub_sixth_scalar_le g x b hb).trans
  apply Real.sqrt_le_sqrt
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := hM.2.2.2
  rw [DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three g x hdim]
  exact hbound i x

/-- At late records, every plane on the entire rescaled slice satisfies the
prescribed absolute error. The threshold is independent of the point and frame. -/
theorem eventually_record_sectional_error_lt
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle (1 : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    {omega : ℝ} (homega : 0 < omega) (hM : isClosedThreeManifold (I := I) (M := M))
    (g₀ : SmoothRiemannianMetric I M) (hpos : positiveRicciMetric g₀)
    (P : HamiltonFiniteTimeFlow g₀) (hD : P.D = RealTimeInterval.closedOpen 0 omega homega)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in Filter.atTop, ∀ (x : M),
      let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
      ∀ (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)), OrthonormalBasisAt g x b →
        |DifferentialGeometry.Geometry.Riemannian.sectionalCurvature g x (b 0) (b 1) -
          metricScalarAt g x / 6| < η := by
  obtain ⟨δ, C, hδ, _, _, hbound⟩ :=
    exists_uniform_record_sectional_error homega hM g₀ hpos P hD Q hsel
  have hpow : Tendsto (fun i => hamiltonBlowupScale P Q i ^ (-δ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδ).comp (hamilton_blowup_scale_tendsto_at_top homega P hD Q hsel)
  have hlim : Filter.Tendsto (fun i => C * hamiltonBlowupScale P Q i ^ (-δ))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  have hsqrt : Filter.Tendsto (fun i => Real.sqrt (C * hamiltonBlowupScale P Q i ^ (-δ)))
      Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hlim.sqrt
  filter_upwards [hsqrt.eventually_lt_const hη] with i hi
  exact fun x b hb => (hbound i x b hb).trans_lt hi

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
