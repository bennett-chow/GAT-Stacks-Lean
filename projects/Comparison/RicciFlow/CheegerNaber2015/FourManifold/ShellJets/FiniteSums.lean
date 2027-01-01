/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.SupportedTest

/-! Stability of comparison through second derivatives under finite sums and linear maps. -/
noncomputable section
open Set Metric Manifold Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
variable {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {C : RegularChartFamily J N M g}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => Coordinates n

theorem RegularChartFamily.source_comp_contDiffAt (C : RegularChartFamily J N M g)
    {i : ℕ} {f : M i → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ f)
    (j : J) {x : E} (hx : x ∈ ball 0 (C.middle j)) : ContDiffAt ℝ ∞ (f ∘ C.chart j i) x :=
  contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp x
    ((C.harmonic j i).chart.smooth.contMDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)) hx))))

theorem RegularChartFamily.model_comp_contDiffAt (C : RegularChartFamily J N M g)
    {F : N → V} (hF : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ F) (j : J) {x : E}
    (hx : x ∈ ball 0 (C.middle j)) : ContDiffAt ℝ ∞ (F ∘ C.model j) x :=
  contMDiffAt_iff_contDiffAt.mp (hF.contMDiffAt.comp x ((C.smooth j).contMDiffAt
    ((C.model j).open_source.mem_nhds (C.source_eq j ▸ ball_subset_ball (C.middle_lt j).le hx))))

private theorem hessian_sum_at {T : Type*} (t : Finset T) {u : T → E → V} {x : E}
    (hu : ∀ j, ContDiffAt ℝ ∞ (u j) x) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ j ∈ t, u j y)) x = ∑ j ∈ t, fderiv ℝ (fderiv ℝ (u j)) x := by
  have hnear (j : T) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u j) y :=
    ((hu j).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp) |>.eventually (by simp)).mono
      fun _ h => h.differentiableAt one_ne_zero
  have he : fderiv ℝ (fun y => ∑ j ∈ t, u j y) =ᶠ[𝓝 x] fun y => ∑ j ∈ t, fderiv ℝ (u j) y :=
    (eventually_all_finset t).mpr (fun j _ => hnear j) |>.mono
      fun _ h => fderiv_fun_sum h
  rw [he.fderiv_eq,fderiv_fun_sum (u := t) (fun j _ =>
    ((hu j).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)]

theorem RegularChartFamily.HasSecondComparisonJets.finset_sum {T : Type*} (t : Finset T)
    {f : T → ∀ i, M i → V} {F : T → N → V} (h : ∀ j, C.HasSecondComparisonJets (f j) (F j))
    (hF : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (F j)) :
    C.HasSecondComparisonJets (fun i x => ∑ j ∈ t, f j i x) (fun x => ∑ j ∈ t, F j x) := by
  refine ⟨HasComparisonJets.finset_sum t (fun j => (h j).toHasComparisonJets) hF,
    fun k K hK hs => ?_⟩
  have hh := tendstoUniformlyOn_finset_sum t (fun j _ => (h j).second k K hK hs)
  exact (hh.congr (.of_forall fun i _ hx =>
    (hessian_sum_at t (fun j => C.source_comp_contDiffAt ((h j).smooth i) k (hs hx))).symm)
    ).congr_right (fun _ hx => (hessian_sum_at t (fun j =>
      C.model_comp_contDiffAt (hF j) k (hs hx))).symm)

private theorem hessian_clm_at (A : V →L[ℝ] W) {u : E → V} {x : E} (hu : ContDiffAt ℝ ∞ u x) :
    let P := (ContinuousLinearMap.compL ℝ E V W) A
    fderiv ℝ (fderiv ℝ (A ∘ u)) x = P.comp (fderiv ℝ (fderiv ℝ u) x) := by
  intro P
  have he : fderiv ℝ (A ∘ u) =ᶠ[𝓝 x] P ∘ fderiv ℝ u := by
    filter_upwards [(hu.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with y hy
    exact (A.hasFDerivAt.comp y (hy.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [he.fderiv_eq]
  exact (P.hasFDerivAt.comp x
    ((hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).fderiv

theorem RegularChartFamily.HasSecondComparisonJets.clm {f : ∀ i, M i → V} {F : N → V}
    (h : C.HasSecondComparisonJets f F) (hF : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ F) (A : V →L[ℝ] W) :
    C.HasSecondComparisonJets (fun i => A ∘ f i) (A ∘ F) := by
  refine ⟨h.toHasComparisonJets.clm hF A,fun j K hK hs => ?_⟩
  let P := (ContinuousLinearMap.compL ℝ E V W) A
  let Q := (ContinuousLinearMap.compL ℝ E _ _) P
  have hh := Q.uniformContinuous.comp_tendstoUniformlyOn (h.second j K hK hs)
  exact (hh.congr (.of_forall fun i _ hx =>
    (hessian_clm_at A (C.source_comp_contDiffAt (h.smooth i) j (hs hx))).symm)).congr_right
      (fun _ hx => (hessian_clm_at A (C.model_comp_contDiffAt hF j (hs hx))).symm)

end DifferentialGeometry.HarmonicRadius
