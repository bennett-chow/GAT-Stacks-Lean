/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FrozenChartSeminorm
import RicciFlow.Geometry.Manifold.AnalyticOpenTargetDistance

/-!
# Near-one analytic detours in the original manifold chart

Metric smoothness produces the neighborhood and the frozen real seminorm.
The actual inverse chart derivative is the native tangent trivialization.
Applying the open-target theorem retains the original restricted metric.
-/

open Set Manifold Filter Bundle
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- Near-one analytic detours for the actual inverse chart and actual open target,
with the frozen seminorm and comparison neighborhood derived from the original metric. -/
theorem exists_analytic_chart_openTarget_bound
    {ι E F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M) :
    ∃ p : Seminorm ℝ E, Continuous p ∧
      (∀ v : E, p v = Real.sqrt (g.inner c
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ c v)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ c v))) ∧
      ∀ K : ℝ, 1 < K → ∃ W : TopologicalSpace.Opens M,
        c ∈ W ∧ (W : Set M) ⊆ (chartAt E c).source ∧
        ∀ (U : Set E), IsOpen U → Convex ℝ U →
          U ⊆ (extChartAt 𝓘(ℝ, E) c).target →
          MapsTo (extChartAt 𝓘(ℝ, E) c).symm U W →
          ∀ (f : ι → E → F), (∀ i, AnalyticOnNhd ℂ (f i) U) →
          ∀ (O : TopologicalSpace.Opens M) [T2Space O]
            (hmap : MapsTo (extChartAt 𝓘(ℝ, E) c).symm
              (U \ {w | ∀ i, f i w = 0}) O)
            (a b : E) (ha : a ∈ U \ {w | ∀ i, f i w = 0})
            (hb : b ∈ U \ {w | ∀ i, f i w = 0}),
            riemannianEDistOf (g.restrictOpen O)
              ⟨(extChartAt 𝓘(ℝ, E) c).symm a, hmap ha⟩
              ⟨(extChartAt 𝓘(ℝ, E) c).symm b, hmap hb⟩ ≤
              ENNReal.ofReal K * ENNReal.ofReal (p (b - a)) := by
  obtain ⟨p, hp, hform, hnear⟩ := exists_continuous_frozenChartSeminorm g c
  refine ⟨p, hp, hform, fun K hK ↦ ?_⟩
  obtain ⟨W, hW, hWo, hcW⟩ := mem_nhds_iff.mp (hnear K hK)
  refine ⟨⟨W, hWo⟩, hcW, fun y hy ↦ (hW hy).1, ?_⟩
  intro U hU hconv htarget hUW f hf O instO hmap a b ha hb
  let φ := (extChartAt 𝓘(ℝ, E) c).symm
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) c
  have hK0 : 0 ≤ K := (zero_lt_one.trans hK).le
  let q : Seminorm ℝ E := p.comp (K • (LinearMap.id : E →ₗ[ℝ] E))
  have hq (v : E) : q v = K * p v := by
    simp only [q, Seminorm.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul_eq_mul, Real.norm_of_nonneg hK0]
  have hqc : Continuous q := hp.comp (continuous_const.smul continuous_id)
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ U :=
    (contMDiffOn_extChartAt_symm c).mono htarget
  have hd (z : E) (hz : z ∈ U) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z = e.symmL ℝ (φ z) := by
    have hsource : φ z ∈ (chartAt E c).source := (hW (hUW hz)).1
    have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hsource
    rw [(extChartAt 𝓘(ℝ, E) c).right_inv (htarget hz)] at h
    simpa only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using h.symm
  have hmetric (z : E) (hz : z ∈ U \ {w | ∀ i, f i w = 0}) (v : E) :
      Real.sqrt (g.inner (φ z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z v)) ≤ q v := by
    rw [hd z hz.1, hq]
    exact (hW (hUW hz.1)).2.1 v
  have h := riemannianEDistOf_openTarget_le_seminorm_analytic hU hconv f hf O g q hqc φ
    hφ hmap hmetric ha hb
  rw [hq, ENNReal.ofReal_mul hK0] at h
  exact h

end DifferentialGeometry
