/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BoundedCurvatureSurvival
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedPathContinuation

/-! # Cauchy transport of surviving paths under a bounded chart curvature assumption -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology NNReal
universe u
namespace BryantBlueprint
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hI : V.times.OrdConnected) (hN : V.times.Nontrivial)
    (hc : ∀ φ ψ : V.flow.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
local notation "𝒮" => V.flow.regularPartSpacetime hI hN hc

/-- The estimate is global on each surviving segment, including long paths
that cross many different flow boxes. -/
theorem dist_regularMove_on_path_of_curvature (hdom : Iio (0 : ℝ) ⊆ V.times) {t : ℝ} (r : V.times)
    {n : ℕ} (α : ℝ → SliceManifold V.flow t n) (hα : Continuous α) (ht : t < 0)
    (hr : (r : ℝ) < 0) {C : ℝ}
    (hRm : ∀ φ : V.flow.RegularChart, ∀ s ∈ uIcc t (r : ℝ), s ∈ interior φ.times →
      ∀ y, curvDerivNorm 0 (φ.metric s) y ≤ C) {K : ℝ≥0}
    (hK : LipschitzWith K (fun v => SliceManifold.toSlice (hdom ht) (α v)))
    {a b : ℝ} (hab : a ≤ b)
    (hsurv : ∀ v ∈ Icc a b, (r : ℝ) ∈ (𝒮).survivalTimes (α v : V.flow.regularPart)) :
    dist (regularMove hI hN hc (α a) r (hsurv a (left_mem_Icc.mpr hab)))
      (regularMove hI hN hc (α b) r (hsurv b (right_mem_Icc.mpr hab))) ≤
        (curvatureMoveFactor n C t r * (K : ℝ)) * (b-a) := by
  classical
  let f := fun v => if h : v ∈ Icc a b then regularMove hI hN hc (α v) r (hsurv v h)
    else Classical.choice (V.nonempty_slice r)
  have H := dist_le_of_local_interval_bound (L := curvatureMoveFactor n C t r * (K : ℝ)) hab f
  have H' : dist (f a) (f b) ≤ _ := H (by
    intro u hu
    obtain ⟨N, hN₀, hn, hd⟩ := exists_curvature_survival_distortion_nhds hI hN hc hdom
      r (α u) ht hr hRm (hsurv u hu)
    refine ⟨α ⁻¹' N, nhdsWithin_le_nhds (hα.continuousAt.preimage_mem_nhds hN₀), ?_⟩
    intro x hx y hy
    have hs := hd (α x) hx.1 (α y) hy.1
    have hb := mul_le_mul_of_nonneg_left (hK.dist_le_mul x y)
      (curvatureMoveFactor_nonneg n C t r)
    simpa only [f, dite_eq_left hx.2, dite_eq_left hy.2, Real.dist_eq, mul_assoc] using hs.trans hb)
  simpa only [f, dite_eq_left (left_mem_Icc.mpr hab), dite_eq_left (right_mem_Icc.mpr hab)]
    using H'

/-- A sequence approaching the first unsolved path parameter from below has
Cauchy endpoints at every individually surviving physical time. -/
theorem cauchy_regularMove_on_prefix_of_curvature (hdom : Iio (0 : ℝ) ⊆ V.times)
    {t : ℝ} (r : V.times)
    {n : ℕ} (α : ℝ → SliceManifold V.flow t n) (hα : Continuous α) (ht : t < 0)
    (hr : (r : ℝ) < 0) {C : ℝ}
    (hRm : ∀ φ : V.flow.RegularChart, ∀ s ∈ uIcc t (r : ℝ), s ∈ interior φ.times →
      ∀ y, curvDerivNorm 0 (φ.metric s) y ≤ C) {K : ℝ≥0}
    (hK : LipschitzWith K (fun v => SliceManifold.toSlice (hdom ht) (α v)))
    {a b : ℝ} (hsurv : ∀ v ∈ Ico a b, (r : ℝ) ∈ (𝒮).survivalTimes (α v : V.flow.regularPart))
    (u : ℕ → ℝ) (hm : Monotone u) (hu : ∀ i, u i ∈ Ico a b) (hlim : Tendsto u atTop (𝓝 b)) :
    CauchySeq (fun i => regularMove hI hN hc (α (u i)) r (hsurv _ (hu i))) := by
  let M := curvatureMoveFactor n C t r * (K : ℝ)
  apply cauchySeq_of_le_tendsto_0' (fun i => M * (b - u i))
  · intro i j hij
    have hsub : Icc (u i) (u j) ⊆ Ico a b :=
      fun v hv => ⟨(hu i).1.trans hv.1, hv.2.trans_lt (hu j).2⟩
    have h := dist_regularMove_on_path_of_curvature hI hN hc hdom r α hα ht hr hRm hK (hm hij)
      (fun v hv => hsurv v (hsub hv))
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hu j).2.le _)
      (mul_nonneg (curvatureMoveFactor_nonneg n C t r) K.coe_nonneg))
  · simpa only [sub_self, mul_zero] using (tendsto_const_nhds (x := M)).mul
      ((tendsto_const_nhds (x := b)).sub hlim)

end BryantBlueprint
