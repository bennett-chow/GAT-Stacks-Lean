/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.AnalyticChartMetricBound

/-!
# Local comparison of the actual analytic-complement distance

Shrink an actual analytic chart presentation to a convex ball compatible
with both original metric comparisons. The chart center may be deleted.
The conclusion compares the original restricted and ambient intrinsic metrics.
-/

open Set Manifold Bundle Filter Metric
open scoped ContDiff Topology ENNReal

namespace DifferentialGeometry

set_option backward.isDefEq.respectTransparency false in
/-- A local analytic presentation gives a near-one comparison of the actual restricted
and ambient intrinsic metrics, with the compatible convex subchart constructed in proof. -/
theorem exists_open_restrictOpen_analytic_distance_comparison
    {ι E F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RegularSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    (O : TopologicalSpace.Opens M) [T2Space O]
    {U : Set E} (hU : IsOpen U) (hc : extChartAt 𝓘(ℝ, E) c c ∈ U)
    (hUtarget : U ⊆ (extChartAt 𝓘(ℝ, E) c).target)
    (f : ι → E → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hO : ∀ z ∈ U, (extChartAt 𝓘(ℝ, E) c).symm z ∈ O ↔ ∃ i, f i z ≠ 0)
    {K : ℝ} (hK : 1 < K) :
    ∃ V : TopologicalSpace.Opens M, c ∈ V ∧
      ∀ a b : O, (a : M) ∈ V → (b : M) ∈ V →
        riemannianEDistOf (g.restrictOpen O) a b ≤
          ENNReal.ofReal (K * K) * riemannianEDistOf g (a : M) (b : M) := by
  obtain ⟨p, _, hform, hnear⟩ := exists_analytic_chart_openTarget_bound (ι := ι) (F := F) g c
  obtain ⟨W, hcW, _, hW⟩ := hnear K hK
  obtain ⟨V₀, hcV₀, _, hV₀⟩ := Geometry.Metric.exists_open_riemannianEDistOf_comparison g c hK
  let φ := extChartAt 𝓘(ℝ, E) c
  have hpre : φ.symm ⁻¹' ((W : Set M) ∩ V₀) ∈ 𝓝 (φ c) := by
    apply (continuousAt_extChartAt_symm c).preimage_mem_nhds
    simpa only [φ, (extChartAt 𝓘(ℝ, E) c).left_inv (mem_extChartAt_source c)] using
      (W.isOpen.inter V₀.isOpen).mem_nhds ⟨hcW, hcV₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hc) hpre)
  have hballU : ball (φ c) r ⊆ U := fun z hz ↦ (hball hz).1
  have hballW : MapsTo φ.symm (ball (φ c) r) W := fun z hz ↦ (hball hz).2.1
  have hcoords : φ ⁻¹' ball (φ c) r ∈ 𝓝 c :=
    (continuousAt_extChartAt c).preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨V, hV, hVo, hcV⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hcoords ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) c).mem_nhds
      (mem_extChartAt_source c)))
  refine ⟨⟨V, hVo⟩, hcV, fun a b ha hb ↦ ?_⟩
  have haB : φ a ∈ ball (φ c) r := (hV ha).1
  have hbB : φ b ∈ ball (φ c) r := (hV hb).1
  have haS : (a : M) ∈ φ.source := (hV ha).2
  have hbS : (b : M) ∈ φ.source := (hV hb).2
  have hmap : MapsTo φ.symm (ball (φ c) r \ {w | ∀ i, f i w = 0}) O := by
    intro z hz
    exact (hO z (hballU hz.1)).mpr (not_forall.mp hz.2)
  have hza : φ a ∈ ball (φ c) r \ {w | ∀ i, f i w = 0} := by
    refine ⟨haB, not_forall.mpr ((hO (φ a) (hballU haB)).mp ?_)⟩
    change φ.symm (φ a) ∈ O
    rw [φ.left_inv haS]
    exact a.property
  have hzb : φ b ∈ ball (φ c) r \ {w | ∀ i, f i w = 0} := by
    refine ⟨hbB, not_forall.mpr ((hO (φ b) (hballU hbB)).mp ?_)⟩
    change φ.symm (φ b) ∈ O
    rw [φ.left_inv hbS]
    exact b.property
  have hlocal := hW (ball (φ c) r) isOpen_ball (convex_ball _ _)
    (hballU.trans hUtarget) hballW f (fun i ↦ (hf i).mono hballU) O hmap
    (φ a) (φ b) hza hzb
  have haV₀ : (a : M) ∈ V₀ := by
    change (a : M) ∈ (V₀ : Set M)
    have h := (hball haB).2.2
    rwa [φ.left_inv haS] at h
  have hbV₀ : (b : M) ∈ V₀ := by
    change (b : M) ∈ (V₀ : Set M)
    have h := (hball hbB).2.2
    rwa [φ.left_inv hbS] at h
  have hfrozen : ENNReal.ofReal (p (φ b - φ a)) ≤
      ENNReal.ofReal K * riemannianEDistOf g (a : M) (b : M) := by
    rw [hform]
    exact (hV₀ a haV₀ b hbV₀).1
  have hea : (⟨φ.symm (φ a), hmap hza⟩ : O) = a := Subtype.ext (φ.left_inv haS)
  have heb : (⟨φ.symm (φ b), hmap hzb⟩ : O) = b := Subtype.ext (φ.left_inv hbS)
  change riemannianEDistOf (g.restrictOpen O) ⟨φ.symm (φ a), hmap hza⟩
    ⟨φ.symm (φ b), hmap hzb⟩ ≤ _ at hlocal
  rw [hea, heb] at hlocal
  calc
    riemannianEDistOf (g.restrictOpen O) a b ≤
        ENNReal.ofReal K * ENNReal.ofReal (p (φ b - φ a)) := hlocal
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal K * riemannianEDistOf g (a : M) (b : M)) := by
      gcongr
    _ = ENNReal.ofReal (K * K) * riemannianEDistOf g (a : M) (b : M) := by
      rw [ENNReal.ofReal_mul (zero_lt_one.trans hK).le, mul_assoc]

end DifferentialGeometry
