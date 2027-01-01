/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.EMetricSpace.DensePathGluing
import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
import DifferentialGeometry.Geometry.Metric.Completeness

/-!
# Global restricted Riemannian distance from dense local bounds

Use the original metric and its native open restriction. Ambient C1 paths
are subdivided through the dense subset by the general gluing theorem;
the native path-length infimum gives the global bound.
-/

open Set Filter Manifold Bundle
open scoped Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A uniform local bound on a dense open subset controls its actual restricted
intrinsic distance globally, with the same multiplicative constant. -/
theorem riemannianEDistOf_restrictOpen_le_of_dense_local_bound
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M] (g : SmoothRiemannianMetric I M)
    (O : TopologicalSpace.Opens M) [T2Space O]
    (hdense : Dense (O : Set M)) (L : ℝ≥0) (hL : 0 < L)
    (hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ a b : O, (a : M) ∈ U → (b : M) ∈ U →
        riemannianEDistOf (g.restrictOpen O) a b ≤
          (L : ℝ≥0∞) * riemannianEDistOf g (a : M) (b : M))
    (a b : O) :
    riemannianEDistOf (g.restrictOpen O) a b ≤
      (L : ℝ≥0∞) * riemannianEDistOf g (a : M) (b : M) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  let : RiemannianBundle (TangentSpace I : O → Type _) := ⟨(g.restrictOpen O).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : O → Type _) :=
    ⟨(g.restrictOpen O).inner, (g.restrictOpen O).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : PseudoEMetricSpace O := .ofRiemannianMetric I O
  by_cases htop : riemannianEDistOf g (a : M) (b : M) = ⊤
  · simp [htop, ENNReal.coe_ne_zero.mpr (ne_of_gt hL)]
  have hpath (γ : ℝ → M) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
      (ha : γ 0 = a) (hb : γ 1 = b) :
      riemannianEDistOf (g.restrictOpen O) a b ≤ (L : ℝ≥0∞) * pathELength I γ 0 1 := by
    have hcont : Continuous (fun t : unitInterval ↦ γ t) :=
      hγ.continuousOn.domRestrict
    have hglue := EMetric.edist_le_mul_eVariationOn_of_dense_local_bound
      (Y := O) hdense (fun z ↦ z) L hL hlocal hcont a b ha hb
    have hvar : eVariationOn (fun t : unitInterval ↦ γ t) univ ≤
        Geometry.riemannianCurveVariation g γ 0 1 :=
      eVariationOn.comp_le_of_monotoneOn γ (fun t : unitInterval ↦ (t : ℝ))
        (fun _ _ _ _ h ↦ h) (fun t _ ↦ t.property)
    exact hglue.trans (mul_le_mul_right
      (hvar.trans (Geometry.riemannianCurveVariation_le_pathELength g hγ)) _)
  have heps (ε : ℝ) (hε : 0 < ε) :
      riemannianEDistOf (g.restrictOpen O) a b ≤ (L : ℝ≥0∞) *
        (riemannianEDistOf g (a : M) (b : M) + ENNReal.ofReal ε) := by
    have hr : riemannianEDist I (a : M) (b : M) <
        riemannianEDistOf g (a : M) (b : M) + ENNReal.ofReal ε :=
      ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
    exact (hpath γ hγ hγ0 hγ1).trans (mul_le_mul_right hlen.le _)
  have hlim : Tendsto (fun ε : ℝ ↦ (L : ℝ≥0∞) *
      (riemannianEDistOf g (a : M) (b : M) + ENNReal.ofReal ε)) (𝓝[>] 0)
      (𝓝 ((L : ℝ≥0∞) * riemannianEDistOf g (a : M) (b : M))) := by
    have hc : Continuous (fun ε : ℝ ↦ (L : ℝ≥0∞) *
        (riemannianEDistOf g (a : M) (b : M) + ENNReal.ofReal ε)) :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_const.add ENNReal.continuous_ofReal)
    simpa only [ENNReal.ofReal_zero, add_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall heps)

end DifferentialGeometry
