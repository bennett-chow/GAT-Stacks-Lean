/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import RicciFlow.Geometry.Curvature.SharpPinchingReaction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Estimate.Pinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.RicciPinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarMinimum
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.AffineBarrier
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm

/-! # The sharp quartic exponent along a closed three-dimensional Ricci flow

The tensor maximum principle preserves the initial Ricci cone. Its sharp
quartic inequality then makes the weighted trace-free Ricci norm a scalar
subsolution. Both maximum principles are applied to the given smooth flow.
-/

set_option autoImplicit false

open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.SharpPinchingReaction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}

/-- Evaluate the sharp quartic inequality on the Ricci tensor of the actual metric. -/
theorem sharp_reaction_nonneg_at {t ε δ : ℝ} {x : M}
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hR : 0 < S.scalar t x) (hε : 0 < ε) (hδ : δ ≤ reactionExponent ε)
    (hcone : TwoTensorNonnegativeAt
      (pinchTensor S.base.metric (twoTensorSecToFamily S.ricci) S.scalar ε t) x) :
    0 ≤ cubicQ S.scalar (ricciNorm S) (ricciCube S) t x -
      δ * ricciNorm S t x * traceFreeRicciNormSq S.scalar (ricciNorm S) t x := by
  classical
  obtain ⟨b, a, c, d, hb, hac, hcd, hdiag⟩ := ricciEigen3_ordered (S.base.metric t)
    (S.ricciAt t x) hdim (ricci_is_symmetric S t x)
  have hscalar : S.scalar t x = ricciEigenScalar3 a c d := by
    apply scalar_eq_diag _ hdiag
    simpa [SolutionOn.scalar_eq_metricTrace] using
      scalarTrace_delta (S.base.metric t) (S.ricciAt t x) hb
  have hric : TwoTensorNonnegativeAt (twoTensorSecToFamily S.ricci t) x := by
    intro v
    have h := hcone v
    change 0 ≤ twoTensorSecToFamily S.ricci t x v v - ε * S.scalar t x *
      (S.base.metric t).inner x v v at h
    exact (mul_nonneg (mul_nonneg hε.le hR.le) (metric_inner_self_nonneg _ _ _)).trans
      (sub_nonneg.mp h)
  have hc := pinchEigen3Unordered_of_pinchTensor_nonneg S hb ⟨hscalar, hdiag.2⟩ hric hcone hε.le
  have hp : PinchEigen3 a c d ε :=
    ⟨hac, hcd, hc.nonneg1, hc.nonneg2, hc.nonneg3, hε.le, hc.lower3⟩
  have hq := sharp_quartic_bound hp hε (hscalar ▸ hR)
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδ (ricciEigenNormSq3_nonneg a c d))
    (tracefreeRicciEigenNormSq3_nonneg a c d)
  have hnorm : ricciNorm S t x = ricciEigenNormSq3 a c d := by
    have hinner := ricciNorm_inner (S.base.metric t) (S.ricciAt t x) b
      (orthonormal_invBasis3 (S.base.metric t) b hb)
    exact hinner.symm.trans (ricciNormAt_diag hdiag)
  have hcube : ricciCube S t x = ricciEigenTraceCube3 a c d :=
    ricciCubeInv_diag (S.base.metric t) hb hdiag
  change 0 ≤ cubicQAt (S.scalar t x) (ricciNorm S t x) (ricciCube S t x) -
    δ * ricciNorm S t x * traceFreeRicciNormSqAt (S.scalar t x) (ricciNorm S t x)
  rw [hscalar, hnorm, hcube, cubicQ_eigen, trace_free_ricci_norm_sq_eigenvalues]
  exact sub_nonneg.mpr (hd.trans hq)
-- End of sharp_reaction_nonneg_at


private theorem continuousOn_sqRicci (hS : IsSolutionOn S) :
    ContinuousOn (fun p : ℝ × M => ricciNorm S p.1 p.2) (D.carrier ×ˢ (univ : Set M)) := by
  have hc := continuous_normSq0S_family S.base.metric (fun t x => S.ricci t x)
    hS.smoothMetric.metricTensor_cont hS.ricciCont
  rw [continuousOn_iff_continuous_domRestrict]
  have hm : Continuous (fun p : D.carrier ×ˢ (univ : Set M) =>
      ((⟨p.1.1, p.2.1⟩ : D.carrier), p.1.2)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact (hc.comp hm).congr fun _ => rfl

private theorem positive_scalar_on_domain [I.Boundaryless] [CompactSpace M]
    (hS : IsSolutionOn S) {omega : ℝ} (homega : 0 < omega)
    (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hinit : ∀ x : M, 0 < S.scalar 0 x) (t : ℝ) (ht : t ∈ D.carrier) (x : M) :
    0 < S.scalar t x := by
  subst D
  obtain ⟨y, hy⟩ := exists_scalar_le_at_earlier_time_of_compact S hS ht.1
    (fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩) (fun _ h => ⟨h.1, h.2.trans ht.2⟩) x
  exact (hinit y).trans_le hy

variable [CompleteSpace E] [I.Boundaryless] [CompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]


private theorem sharp_subsolution (hS : IsSmoothSolutionOn S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    {T ε δ t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) (htreg : t ∈ D.regular)
    (hslab : Icc 0 T ⊆ D.carrier)
    (hpos : ∀ (τ : D.RegularTime) x, 0 < S.scalar τ x)
    (hε : 0 < ε) (hε3 : ε < 1/3) (hδ0 : 0 < δ) (hδ : δ ≤ reactionExponent ε)
    (x : M) (hcone : TwoTensorNonnegativeAt
      (pinchTensor S.base.metric (twoTensorSecToFamily S.ricci) S.scalar ε t) x) :
    parabolicOperatorWithDrift (flowG S) T (pinchDriftVector (flowG S) S.scalar δ)
      (pinchQuotient S δ) t x ≤ 0 := by
  let τ : D.RegularTime := ⟨t, htreg⟩
  have hR := hpos τ x
  have hs := pinch_evolution_rhs_le_drift (flowG S) S.scalar (ricciNorm S)
    (scalarGradientNormSq S) (ricciGradientCouplingNormSq S)
    (cubicQ S.scalar (ricciNorm S) (ricciCube S)) δ t x hR hδ0
    (hδ.trans_lt (reactionExponent_mem_Ioo hε hε3).2)
    (ricci_gradient_coupling_norm_sq_nonneg S t x) (scalar_gradient_norm_sq_nonneg S t x)
    (trace_free_ricci_norm_sq_nonneg S (fun _ y => hdim y) t x)
    (sharp_reaction_nonneg_at (hdim x) hR hε hδ hcone)
  have hd := ((pinch_quotient_evolution_of_solution (epsilon := δ) S hS.isSolution
    (fun _ y => hdim y) hpos τ x).mono hslab).derivWithin ((uniqueDiffOn_Icc hT) t ht)
  unfold parabolicOperatorWithDrift heatOperatorWithDrift driftTerm pinchQuotient
  rw [hd, ← pinchDriftTerm_eq_inner_drift]
  change _ + _ - (quotLap (flowG S) _ _ _ _ t x + _) ≤ 0
  linarith only [hs]

variable [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]

/-- On the actual compact flow the initial weighted pinching constant is preserved for every
specified exponent up to the sharp quartic threshold, including the threshold itself. -/
theorem weighted_quotient_le_initial (hS : IsSmoothSolutionOn S)
    {omega ε δ C : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hε : 0 < ε) (hε3 : ε < 1/3) (hδ0 : 0 < δ) (hδ : δ ≤ reactionExponent ε)
    (hscalar : ∀ x : M, 0 < S.scalar 0 x)
    (hcone : ∀ (x : M) (v : TangentSpace I x), ε * S.scalar 0 x *
      (S.base.metric 0).inner x v v ≤ ricciTensor (S.base.metric 0) x v v)
    (hC : ∀ x : M, pinchQuotient S δ 0 x ≤ C) :
    ∀ t ∈ D.carrier, ∀ x : M, pinchQuotient S δ t x ≤ C := by
  subst D
  have hpos := positive_scalar_on_domain hS.isSolution homega rfl hscalar
  intro T hT x
  have hslab : Icc 0 T ⊆ Ico 0 omega := fun _ h => ⟨h.1, h.2.trans_lt hT.2⟩
  have hreg : Ioc 0 T ⊆ Ioo 0 omega := fun _ h => ⟨h.1, h.2.trans_lt hT.2⟩
  have hposReg (τ : (RealTimeInterval.closedOpen 0 omega homega).RegularTime) (y : M) :
      0 < S.scalar τ y := hpos τ ⟨τ.2.1.le, τ.2.2⟩ y
  have hpres := pinch_solution_closed hS hT.1 hε3 hdim hslab hreg (by
    intro y v
    apply sub_nonneg.mpr
    exact (hcone y v).trans_eq (metricRicciAt_apply_eq_ricciTensor (S.base.metric 0) y v v).symm)
  have hbound := scalar_subsolution_affine_bound (flowG S) T (pinchDriftVector (flowG S) S.scalar δ)
    (pinchQuotient S δ) C 0 (by
      simpa only [zero_mul, add_zero] using pinchQuotient_slab_continuous_of_ricciNorm S hS
        (epsilon := δ) (C := C) homega rfl hT.2 hpos ((continuousOn_sqRicci hS.isSolution).mono
        (Set.prod_mono hslab Set.Subset.rfl)))
    (fun t ht hp y => ((pinch_quotient_evolution_of_solution (epsilon := δ) S hS.isSolution
      (fun _ z => hdim z) hposReg ⟨t, hreg ⟨hp, ht.2⟩⟩ y).mono hslab).differentiableWithinAt)
    (fun t ht hp => pinchQuotient_space_pos S hS δ hposReg ⟨t, hreg ⟨hp, ht.2⟩⟩)
    (fun t ht hp => pinchQuotient_grad_pos S hS δ hposReg ⟨t, hreg ⟨hp, ht.2⟩⟩)
    hC (fun t ht hp y => sharp_subsolution hS hdim (hp.trans_le ht.2) ht (hreg ⟨hp, ht.2⟩)
      hslab hposReg hε hε3 hδ0 hδ y (hpres t ht y))
  simpa only [zero_mul, add_zero] using hbound T ⟨hT.1, le_rfl⟩ x
-- End of weighted_quotient_le_initial

/-- The squared trace-free Ricci norm obeys the scalar-power estimate throughout the flow,
with the prescribed sharp quartic exponent and a single constant coming from the initial metric. -/
theorem exists_tracefree_bound_at_sharp_exponent (hS : IsSmoothSolutionOn S)
    {omega ε : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hε : 0 < ε) (hε3 : ε < 1/3) (hscalar : ∀ x : M, 0 < S.scalar 0 x)
    (hcone : ∀ (x : M) (v : TangentSpace I x), ε * S.scalar 0 x *
      (S.base.metric 0).inner x v v ≤ ricciTensor (S.base.metric 0) x v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ D.carrier, ∀ x : M,
      traceFreeRicciNormSq S.scalar (ricciNorm S) t x ≤
        C * (S.scalar t x) ^ (2 - reactionExponent ε) := by
  have hz : (0 : ℝ) ∈ D.carrier := by rw [hD]; exact ⟨le_rfl, homega⟩
  obtain ⟨C, hC, hinit⟩ := pinchQuotient_initial_bound S hS (reactionExponent ε) hz hscalar
  have hquot := weighted_quotient_le_initial hS homega hD hdim hε hε3
    (reactionExponent_mem_Ioo hε hε3).1 le_rfl hscalar hcone hinit
  refine ⟨C, hC, ?_⟩
  intro t ht x
  have hR := positive_scalar_on_domain hS.isSolution homega hD hscalar t ht x
  have h := hquot t ht x
  unfold pinchQuotient quotField at h
  rw [Real.rpow_one, Real.rpow_neg hR.le, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).mp h
-- End of exists_tracefree_bound_at_sharp_exponent

end RicciFlow.SharpPinchingReaction
