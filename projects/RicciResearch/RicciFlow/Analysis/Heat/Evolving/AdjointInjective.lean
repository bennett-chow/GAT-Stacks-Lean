/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelAdjointTerminalData
import RicciFlow.Analysis.Parabolic.BackwardUniqueness
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# Injectivity of the actual adjoint heat evolution

Reverse time on the given slab and apply scalar backward uniqueness. The
metric collar controls coefficients only; the solution is never extended.
-/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Continuous terminal data with zero adjoint evolution at an earlier time
vanish identically. All evolutions use the original kernel and volume. -/
theorem IsEvolvingHeatKernel.adjointEvolution_eq_zero_imp
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ)
    (hzero : ∀ y, adjointEvolution g K T φ s y = 0) : ∀ y, φ y = 0 := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  have hab : a < b := has.trans_lt (hsT.trans_le hTb)
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  have hcollar : Icc a b ⊆ Ioo (a - ε) (b + ε) := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hD : AdjointTerminalDataLaw G K a b :=
    (hK.adjointTerminalDataLaw hg).congr_metric_kernel he (fun _ _ => rfl)
  obtain ⟨hc, hs, hd, _, _⟩ := hD T ⟨has.trans_lt hsT, hTb⟩ φ hφ
  let A := adjointEvolution G K T φ
  let u : ℝ → M → ℝ := fun r y => A (-r) y
  let V : ℝ → M → ℝ := fun r y => (1/2 : ℝ) * traceTimeDerivMetric I G (-r) y
  let D := RealTimeInterval.openInterval (-(b + ε)) (-(a - ε)) (-s)
    ⟨by linarith, by linarith⟩
  have hGR := contMDiffOn_reverse_metric G hG
  have hflip : Neg.neg ⁻¹' Ioo (a - ε) (b + ε) = Ioo (-(b + ε)) (-(a - ε)) := by
    ext r
    change (a - ε < -r ∧ -r < b + ε) ↔ (-(b + ε) < r ∧ r < -(a - ε))
    constructor <;> intro hr <;> constructor <;> linarith [hr.1, hr.2]
  rw [hflip] at hGR
  have hmetric : MetricFamilySmoothOn D (fun r => G (-r)) :=
    metricFamilySmoothOn_of_contMDiffOn D _ hGR
  have hreg : Icc (-T) (-s) ⊆ D.regular := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (-p.1, p.2)) := contMDiff_fst.neg.prodMk contMDiff_snd
  have huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc (-T) (-s) ×ˢ univ) :=
    hc.comp hmap.continuous.continuousOn (fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioo (-T) (-s) ×ˢ univ) :=
    hs.comp hmap.contMDiffOn (fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
  have hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo (-(b + ε)) (-(a - ε)) ×ˢ univ) := by
    simpa only [V, neg_neg, hflip] using
      (contMDiffOn_reverse_adjoint_potential (g a) G isOpen_Ioo hG).neg
  have hrange : Icc (-T) (-s) ⊆ Ioo (-(b + ε)) (-(a - ε)) := hreg
  have hVc : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc (-T) (-s) ×ˢ univ) :=
    hV.continuousOn.mono (prod_mono hrange Subset.rfl)
  have hVs (r : ℝ) (hr : r ∈ Ioo (-T) (-s)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (V r) := by
    have hp : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (r, y)) :=
      contMDiff_const.prodMk contMDiff_id
    change ContMDiff I 𝓘(ℝ, ℝ) ∞
      ((fun p : ℝ × M => V p.1 p.2) ∘ (fun y : M => (r, y)))
    apply ContMDiffOn.comp_contMDiff hV hp
    intro y
    exact ⟨hrange (Ioo_subset_Icc_self hr), mem_univ y⟩
  have hpde (r : ℝ) (hr : r ∈ Ioo (-T) (-s)) (y : M) :
      HasDerivAt (fun q => u q y)
        (laplacian (LeviCivita (G (-r))) (G (-r)) (u r) y + V r y * u r y) r := by
    have ht : -r ∈ Ioo a T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h := ((hd (-r) ⟨ht.1.le, ht.2⟩ y).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).comp r (hasDerivAt_neg r)
    rw [volumeRateWithin_eq_half_trace_of_smooth_collar G isOpen_Ioo hG hab hcollar
      ⟨ht.1.le, ht.2.le.trans hTb⟩ y] at h
    convert h using 1 <;> dsimp only [u, A, V, sliceLaplacian, Function.comp_def]
    ring
  have hz : ∀ y, u (-s) y = 0 := by
    intro y
    dsimp only [u]
    rw [neg_neg]
    exact (adjointEvolution_congr_metric_kernel he (fun _ _ => rfl)
      ⟨has.trans hsT.le, hTb⟩ ⟨has, hsT.le⟩ φ y).trans (hzero y)
  have hu0 := heat_potential_eq_zero_of_terminal_zero_on_regular_slab hmetric
    (neg_lt_neg hsT) hreg huc hu hVc hVs hpde hz
  intro y
  simpa [u, A, adjointEvolution] using
    hu0 (-T) ⟨le_rfl, neg_le_neg hsT.le⟩ y

end RicciFlow.Analysis.Heat.Evolving
