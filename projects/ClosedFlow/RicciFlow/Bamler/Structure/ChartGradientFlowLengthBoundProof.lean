/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartGradientFlowUniformChildrenProof
import DifferentialGeometry.Geometry.Metric.CurveSpeed

/-! # The length-bound child `CurveEDistLeSpeedStatement` of (FL-b3)

Generic Riemannian fact for `riemannianSpeedConfinement_of_lengthBound`
(`ChartGradientFlowUniformChildrenProof.lean`); no Bamler data enters.

* `contMDiffOn_one_of_hasMFDerivAt_of_continuousOn_velocity` (A1): a curve that is differentiable
  at every point of `s` with velocity `X u (γ u)` continuous in the tangent bundle on `s` is `C¹`
  on `s`. In the chart at `γ x`, the coordinate derivative at `y` is the trivialization at `γ x`
  of the velocity `⟨γ y, X y (γ y)⟩`, which is continuous on the chart domain.
* `curveEDistLeSpeed` (A) proves `CurveEDistLeSpeedStatement` from (A1) and the foundation's
  `riemannianEDistOf_le_of_curve_speed_bound`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **(A1) `C¹` upgrade** (generic). A curve `γ` with `HasMFDerivAt` at every point of `s`,
velocity `X u (γ u)`, and with `u ↦ ⟨γ u, X u (γ u)⟩` continuous on `s` in the tangent bundle, is
`C¹` on `s`. -/
theorem contMDiffOn_one_of_hasMFDerivAt_of_continuousOn_velocity {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) (γ : ℝ → M) (s : Set ℝ)
    (hc : ContinuousOn (fun u => (⟨γ u, X u (γ u)⟩ : TangentBundle (𝓡 d) M)) s)
    (hd : ∀ u ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 1 γ s := by
  intro x hx
  have hγc : ContinuousOn γ s :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d))).comp_continuousOn
      hc
  have hxsrc : γ x ∈ (chartAt (EuclideanSpace ℝ (Fin d)) (γ x)).source := mem_chart_source _ _
  rw [contMDiffWithinAt_iff_target_of_mem_source hxsrc]
  refine ⟨hγc x hx, ?_⟩
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  set c := γ x with hcdef
  set U : Set ℝ := s ∩ γ ⁻¹' (chartAt (EuclideanSpace ℝ (Fin d)) c).source with hU
  have hxU : x ∈ U := ⟨hx, hxsrc⟩
  have hU_nhds : U ∈ 𝓝[insert x s] x := by
    rw [insert_eq_of_mem hx]
    exact inter_mem self_mem_nhdsWithin
      (hγc x hx ((chartAt (EuclideanSpace ℝ (Fin d)) c).open_source.mem_nhds hxsrc))
  set T : ℝ → EuclideanSpace ℝ (Fin d) := fun y =>
    (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) : M → Type _) c
      ⟨γ y, X y (γ y)⟩).2 with hT
  have hTc : ContinuousOn T U := by
    have he := (trivializationAt (EuclideanSpace ℝ (Fin d))
      (TangentSpace (𝓡 d) : M → Type _) c).continuousOn
    refine continuous_snd.comp_continuousOn (he.comp (hc.mono inter_subset_left) ?_)
    intro y hy
    rw [Trivialization.mem_source]
    exact hy.2
  have hder : ∀ y ∈ U, HasFDerivWithinAt (extChartAt (𝓡 d) c ∘ γ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (T y)) U y := by
    intro y hy
    have h1 := (hasMFDerivAt_extChartAt (I := 𝓡 d) hy.2).comp y (hd y hy.1)
    have h2 := hasMFDerivAt_iff_hasFDerivAt.1 h1
    refine (h2.congr_fderiv ?_).hasFDerivWithinAt
    ext
    rw [mfderiv_chartAt_eq_tangentCoordChange hy.2]
    change tangentCoordChange (𝓡 d) (γ y) c (γ y) ((1 : ℝ) • X y (γ y)) = (1 : ℝ) • T y
    rw [one_smul, one_smul]
    rfl
  have hf'c : ContinuousOn (fun y => (1 : ℝ →L[ℝ] ℝ).smulRight (T y)) U :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin d))) 1).continuous.comp_continuousOn
      hTc
  have key : ContDiffWithinAt ℝ ((0 : WithTop ℕ∞) + 1) (extChartAt (𝓡 d) c ∘ γ) s x :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)).2
      ⟨U, hU_nhds, by simp, fun y => (1 : ℝ →L[ℝ] ℝ).smulRight (T y), hder,
        contDiffOn_zero.2 hf'c x hxU⟩
  simpa using key

/-- **(A) length bound for a curve with continuous velocity** (generic): proof of
`CurveEDistLeSpeedStatement` from (A1) and `riemannianEDistOf_le_of_curve_speed_bound`. -/
theorem curveEDistLeSpeed : CurveEDistLeSpeedStatement.{u} := by
  intro d M _ _ _ h X γ a b W hab hW hc hd hspeed
  have hγ := contMDiffOn_one_of_hasMFDerivAt_of_continuousOn_velocity X γ (Icc a b) hc hd
  have hB := DifferentialGeometry.Geometry.riemannianEDistOf_le_of_curve_speed_bound h hab hγ
    (C := W) (fun t ht => by
      rw [(hd t (Ioo_subset_Icc_self ht)).mfderiv]
      change Real.sqrt (h.inner (γ t) ((1 : ℝ) • X t (γ t)) ((1 : ℝ) • X t (γ t))) ≤ W
      rw [one_smul]
      exact (Real.sqrt_le_sqrt (hspeed t ht)).trans_eq (Real.sqrt_sq hW))
  rwa [← ENNReal.ofReal_mul hW] at hB

/-- **Child (B1) of (FL-b1): neighbourhood-uniform local existence** (generic time-dependent ODE
on a manifold). If `(s, x) ↦ X s x` is `C¹` near every point of `(a, b) × M`, then every
`(e₀, x₀) ∈ (a, b) × M` has a neighbourhood `N` in `ℝ × M` and `r > 0` such that each `(e, x) ∈ N`
has an integral curve `W` of `X` with `W e = x` on `(e - r, e + r)`.

*Why true.* In the chart at `x₀` the coordinate field `F(s, y)` (the tangent-bundle
trivialization at `x₀` of `X s ((chartAt x₀).symm y)`) is `C¹` near `(e₀, φ x₀)`, hence bounded by
`L₀` and `L`-Lipschitz in `y` on `[e₀ - 2r₀, e₀ + 2r₀] × B̄(φ x₀, 2ρ)` inside the chart target.
Mathlib's `IsPicardLindelof` (pinned ODE API, initial data in `B̄(φ x₀, ρ)`, existence time
`r ≤ ρ / L₀`) gives coordinate solutions on `(e - r, e + r)` for every `(e, φ x)` with
`|e - e₀| < r₀`, `φ x ∈ B(φ x₀, ρ)`; they stay in the chart target, and `(chartAt x₀).symm`
carries them to integral curves (`HasMFDerivAt` by the chain rule and
`mfderiv_chartAt_eq_tangentCoordChange`). Estimated 100–130 lines; split as (B1a) Euclidean
time-dependent Picard–Lindelöf with uniform time near `(e₀, y₀)` + (B1b) chart transfer. -/
def TimeDepLocalFlowNhdsStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) (a b : ℝ),
    (∀ s ∈ Ioo a b, ∀ x : M, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 1
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle (𝓡 d) M)) (s, x)) →
    ∀ e₀ ∈ Ioo a b, ∀ x₀ : M, ∃ N ∈ 𝓝 (e₀, x₀), ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ N, ∃ W : ℝ → M, W z.1 = z.2 ∧
        ∀ t ∈ Ioo (z.1 - r) (z.1 + r), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) W t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t)))

/-- **(FL-b1) over (B1)**: a finite subcover of the compact `[a', b'] × K` by the neighbourhoods
of (B1); the existence time is the least of the finitely many radii. -/
theorem timeDepUniformLocalFlow_of_nhds (hN : TimeDepLocalFlowNhdsStatement.{u}) :
    TimeDepUniformLocalFlowStatement.{u} := by
  intro d M _ _ _ _ X a b hX a' b' ha' hb' K hK
  have hloc := hN d M X a b hX
  have hCc : IsCompact (Icc a' b' ×ˢ K) := isCompact_Icc.prod hK
  have hpt : ∀ z ∈ Icc a' b' ×ˢ K, ∃ N ∈ 𝓝 z, ∃ r : ℝ, 0 < r ∧
      ∀ w ∈ N, ∃ W : ℝ → M, W w.1 = w.2 ∧
        ∀ t ∈ Ioo (w.1 - r) (w.1 + r), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) W t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t))) := by
    rintro ⟨e, x⟩ hz
    exact hloc e ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ x
  choose! N hNn r hr hW using hpt
  obtain ⟨t, htC, hcover⟩ := hCc.elim_nhds_subcover N hNn
  by_cases ht : t.Nonempty
  · refine ⟨t.inf' ht r, (Finset.lt_inf'_iff ht).2 (fun z hz => hr z (htC z hz)), ?_⟩
    intro e he x hx
    have hmem := hcover (show (e, x) ∈ Icc a' b' ×ˢ K from ⟨he, hx⟩)
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨z, hz, hzN⟩ := hmem
    obtain ⟨W, hW0, hWd⟩ := hW z (htC z hz) (e, x) hzN
    have hle : t.inf' ht r ≤ r z := Finset.inf'_le r hz
    exact ⟨W, hW0, fun s hs => hWd s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · refine ⟨1, one_pos, ?_⟩
    intro e he x hx
    have hmem := hcover (show (e, x) ∈ Icc a' b' ×ˢ K from ⟨he, hx⟩)
    rw [Finset.not_nonempty_iff_eq_empty.1 ht] at hmem
    simp at hmem

/-- **(FL-b) over (B1) alone**: (FL-b1) reduces to (B1); the length-bound child is discharged. -/
theorem chartGradientFlowUniform_of_localFlowNhds (hN : TimeDepLocalFlowNhdsStatement.{u}) :
    ChartGradientFlowUniformStatement.{u} :=
  chartGradientFlowUniform_of_localFlow_lengthBound (timeDepUniformLocalFlow_of_nhds hN)
    curveEDistLeSpeed

/-- **(FL-b) over (FL-b1) alone**: the length-bound child is discharged. -/
theorem chartGradientFlowUniform_of_localFlow (h1 : TimeDepUniformLocalFlowStatement.{u}) :
    ChartGradientFlowUniformStatement.{u} :=
  chartGradientFlowUniform_of_localFlow_lengthBound h1 curveEDistLeSpeed

end RicciFlow.Bamler.Structure
