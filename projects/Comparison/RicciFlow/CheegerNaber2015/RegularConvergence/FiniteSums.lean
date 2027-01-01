/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.SingleTest

/-! Stability of comparison jets under finite sums and fixed linear maps. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
variable {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {C : RegularChartFamily J N M g}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => Coordinates n

theorem RegularChartFamily.source_comp_differentiableAt (C : RegularChartFamily J N M g)
    {i : ℕ} {f : M i → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ f)
    (k : J) {x : E} (hx : x ∈ ball 0 (C.middle k)) : DifferentiableAt ℝ (f ∘ C.chart k i) x := by
  have hmem := ball_subset_ball ((C.middle_lt k).le.trans (C.outer_le k)) hx
  exact (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp x
    ((C.harmonic k i).chart.smooth.contMDiffAt (isOpen_ball.mem_nhds hmem)))).differentiableAt
    (by simp)

theorem RegularChartFamily.model_comp_differentiableAt (C : RegularChartFamily J N M g)
    {F : N → V} (hF : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ F)
    (k : J) {x : E} (hx : x ∈ ball 0 (C.middle k)) : DifferentiableAt ℝ (F ∘ C.model k) x := by
  have hmem := ball_subset_ball (C.middle_lt k).le hx
  exact (contMDiffAt_iff_contDiffAt.mp (hF.contMDiffAt.comp x ((C.smooth k).contMDiffAt
    ((C.model k).open_source.mem_nhds (C.source_eq k ▸ hmem))))).differentiableAt (by simp)

omit [NormedSpace ℝ V] in
theorem tendstoUniformlyOn_finset_sum {ι X : Type*} (t : Finset ι) {S : Set X}
    {f : ι → ℕ → X → V} {F : ι → X → V} (h : ∀ j ∈ t, TendstoUniformlyOn (f j) (F j) atTop S) :
    TendstoUniformlyOn (fun i x => ∑ j ∈ t, f j i x) (fun x => ∑ j ∈ t, F j x) atTop S := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (tendsto_const_nhds (f := (atTop : Filter ℕ))
      (x := (0 : V))).tendstoUniformlyOn_const S
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem RegularChartFamily.HasComparisonJets.finset_sum {ι : Type*} (t : Finset ι)
    {f : ι → ∀ i, M i → V} {F : ι → N → V} (h : ∀ j, C.HasComparisonJets (f j) (F j))
    (hF : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (F j)) :
    C.HasComparisonJets (fun i x => ∑ j ∈ t, f j i x) (fun x => ∑ j ∈ t, F j x) := by
  refine ⟨fun i => ContMDiff.sum (fun j _ => (h j).smooth i), fun k =>
    tendstoUniformlyOn_finset_sum t (fun j _ => (h j).values k), fun k L hL hLk => ?_⟩
  have hh := tendstoUniformlyOn_finset_sum t (fun j _ => (h j).first k L hL hLk)
  apply (hh.congr (Eventually.of_forall fun i z hz => ?_)).congr_right (fun z hz => ?_)
  · exact (fderiv_fun_sum (u := t) (fun j _ =>
      C.source_comp_differentiableAt ((h j).smooth i) k (hLk hz))).symm
  · exact (fderiv_fun_sum (u := t) (fun j _ =>
      C.model_comp_differentiableAt (hF j) k (hLk hz))).symm

theorem RegularChartFamily.HasComparisonJets.clm {f : ∀ i, M i → V} {F : N → V}
    (h : C.HasComparisonJets f F) (hF : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ F) (A : V →L[ℝ] W) :
    C.HasComparisonJets (fun i => A ∘ f i) (A ∘ F) := by
  refine ⟨fun i => A.contMDiff.comp (h.smooth i), fun k =>
    A.uniformContinuous.comp_tendstoUniformlyOn (h.values k), fun k L hL hLk => ?_⟩
  let P := (ContinuousLinearMap.compL ℝ E V W) A
  have hh := P.uniformContinuous.comp_tendstoUniformlyOn (h.first k L hL hLk)
  apply (hh.congr (Eventually.of_forall fun i z hz => ?_)).congr_right (fun z hz => ?_)
  · exact (A.hasFDerivAt.comp z
      (C.source_comp_differentiableAt (h.smooth i) k (hLk hz)).hasFDerivAt).fderiv.symm
  · exact (A.hasFDerivAt.comp z
      (C.model_comp_differentiableAt hF k (hLk hz)).hasFDerivAt).fderiv.symm

end DifferentialGeometry.HarmonicRadius
