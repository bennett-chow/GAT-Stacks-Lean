/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.CompactCriteria
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Local composition of uniform first-jet convergence on compact parameter sets. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology ContDiff
namespace Metric
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

theorem eventually_mapsTo_of_uniform_compact {K : Set X} (hK : IsCompact K)
    {f : ℕ → X → Y} {F : X → Y} (hf : TendstoUniformlyOn f F atTop K) (hc : ContinuousOn F K)
    {W : Set Y} (hW : IsOpen W) (hF : MapsTo F K W) : ∀ᶠ i in atTop, MapsTo (f i) K W := by
  apply eventually_forall_of_compact_moving hK
  intro σ hσ z hz x hx ht
  exact (tendsto_uniform_moving hf hc hσ.tendsto_atTop hz hx ht).eventually (hW.mem_nhds (hF hx))

theorem uniform_comp_on_compact {K : Set X} (hK : IsCompact K) {f : ℕ → X → Y} {F : X → Y}
    (hf : TendstoUniformlyOn f F atTop K) (hc : ContinuousOn F K)
    {W : Set Y} (hW : IsOpen W) (hF : MapsTo F K W) {A : Y → Z} (hA : ContinuousOn A W) :
    TendstoUniformlyOn (fun i => A ∘ f i) (A ∘ F) atTop K := by
  apply tendstoUniformlyOn_of_compact_moving hK (hA.comp hc hF)
  intro σ hσ z hz x hx ht
  exact (hA.continuousAt (hW.mem_nhds (hF hx))).tendsto.comp
    (tendsto_uniform_moving hf hc hσ.tendsto_atTop hz hx ht)

end Metric
namespace DifferentialGeometry.HarmonicRadius
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem uniform_fderiv_comp_on_compact {K : Set E} (hK : IsCompact K)
    {f : ℕ → E → V} {F : E → V} (hf : TendstoUniformlyOn f F atTop K)
    (hD : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ F) atTop K)
    (hs : ∀ i x, x ∈ K → DifferentiableAt ℝ (f i) x)
    (hF : ∀ x ∈ K, ContDiffAt ℝ ∞ F x) {S : Set V} (hS : IsOpen S)
    (hFS : MapsTo F K S) {A : V → W} (hA : ContDiffOn ℝ ∞ A S) :
    TendstoUniformlyOn (fun i => fderiv ℝ (A ∘ f i)) (fderiv ℝ (A ∘ F)) atTop K := by
  have hlim x (hx : x ∈ K) := (hA.contDiffAt (hS.mem_nhds (hFS hx))).comp x (hF x hx)
  apply Metric.tendstoUniformlyOn_of_compact_moving hK (fun x hx =>
    ((hlim x hx).fderiv_right (m := 1) (by simp)).continuousAt.continuousWithinAt)
  intro σ hσ z hz x hx ht
  have hval := Metric.tendsto_uniform_moving hf
    (fun p hp => (hF p hp).continuousAt.continuousWithinAt)
    hσ.tendsto_atTop hz hx ht
  have hjet := Metric.tendsto_uniform_moving hD (fun p hp =>
    ((hF p hp).fderiv_right (m := 1) (by simp)).continuousAt.continuousWithinAt)
    hσ.tendsto_atTop hz hx ht
  have hAs := hA.contDiffAt (hS.mem_nhds (hFS hx))
  have houter := (hAs.fderiv_right (m := 1) (by simp)).continuousAt.tendsto.comp hval
  rw [fderiv_comp x (hAs.differentiableAt (by simp)) ((hF x hx).differentiableAt (by simp))]
  apply (((ContinuousLinearMap.compL ℝ E V W).continuous₂.tendsto _).comp
    (houter.prodMk_nhds hjet)).congr'
  filter_upwards [hval.eventually (hS.mem_nhds (hFS hx))] with i hi
  exact (fderiv_comp _ ((hA.contDiffAt (hS.mem_nhds hi)).differentiableAt (by simp))
    (hs (σ i) (z i) (hz i))).symm

end DifferentialGeometry.HarmonicRadius
