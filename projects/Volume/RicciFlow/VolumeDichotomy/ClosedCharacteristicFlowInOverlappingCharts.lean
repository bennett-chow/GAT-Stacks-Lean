/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPhysicalClock

/-! # Agreement of maximal physical flows in a chart, jointly for nearby initial points -/
noncomputable section
open Function Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]

/-- If a chart carries one regular velocity to another throughout its open domain,
the two actual maximal flows agree on one open space-time neighborhood of each
initial point. The time interval works simultaneously for the neighboring initial
points, as needed to compare spatial derivatives of the endpoint maps. -/
theorem maximal_characteristic_flow_agrees_in_chart_near_pole
    (Z : (p : M) → TangentSpace I p) (Y : (p : N) → TangentSpace J p)
    (sZ : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (sY : ContMDiff J J.tangent 1 (fun p => (⟨p, Y p⟩ : TangentBundle J N)))
    (e : M → N) (W : Opens M) (se : ContMDiffOn I J 1 e W)
    (matchField : ∀ y ∈ W, mfderiv I J e y (Z y) = Y (e y)) (p : W) :
    ∃ (U : Opens M) (a b : ℝ), p.val ∈ U ∧ (0 : ℝ) ∈ Ioo a b ∧
      ∀ x ∈ U, ∀ t ∈ Ioo a b,
        t ∈ maximalIntegralCurveInterval Z x ∧ maximalIntegralCurve Z x t ∈ W ∧
        t ∈ maximalIntegralCurveInterval Y (e x) ∧
        maximalIntegralCurve Y (e x) t = e (maximalIntegralCurve Z x t) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have one := sZ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  let flow (q : M × ℝ) := maximalIntegralCurve Z q.1 q.2
  let S := TauCeti.maximalIntegralCurveFlowDomain Z
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain one
  have zero : (p.val,0) ∈ S := zero_mem_maximalIntegralCurveInterval (one p.val)
  have joint := TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) sZ
  have lands : flow (p.val,0) ∈ W := by simpa only [flow,maximalIntegralCurve_zero zero] using p.2
  have near : S ∩ flow ⁻¹' (W : Set M) ∈ 𝓝 (p.val,0) := inter_mem (op.mem_nhds zero)
    ((joint.continuousOn.continuousAt (op.mem_nhds zero)) (W.isOpen.mem_nhds lands))
  obtain ⟨U,hu,T,ht,box⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨a,b,h0,band⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  refine ⟨⟨interior U,isOpen_interior⟩,a,b,mem_interior_iff_mem_nhds.mpr hu,h0,?_⟩
  intro x hx
  have stay (q : ℝ) (hq : q ∈ Ioo a b) :=
    box (show (x,q) ∈ U ×ˢ T from ⟨interior_subset hx,band hq⟩)
  let γ := maximalIntegralCurve Z x
  have start : (e ∘ γ) 0 = e x := congrArg e (maximalIntegralCurve_zero (stay 0 h0).1)
  have solve : IsMIntegralCurveOn (e ∘ γ) Y (Ioo a b) := by
    intro q hq
    have atTime := stay q hq
    have path := (isMIntegralCurveOn_maximalIntegralCurve one q atTime.1).hasMFDerivAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds atTime.1)
    have chart := (se.contMDiffAt (W.isOpen.mem_nhds atTime.2)).mdifferentiableAt one_ne_zero
    apply ((chart.hasMFDerivAt.comp q path).congr_mfderiv ?_).hasMFDerivWithinAt
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv I J e (γ q) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q v) • Z (γ q)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v) • Y (e (γ q))
    rw [map_smul,matchField _ atTime.2]
  intro q hq
  exact ⟨(stay q hq).1,(stay q hq).2,solve.subset_maximalIntegralCurveInterval h0 start hq,
    solve.eqOn_maximalIntegralCurve sY h0 start hq⟩

end RicciFlow.VolumeDichotomy
