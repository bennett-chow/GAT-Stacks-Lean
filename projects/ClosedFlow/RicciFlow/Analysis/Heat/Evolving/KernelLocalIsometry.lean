/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Actual kernel probabilities under timewise local isometries

Pullback preserves the classical heat-solution class for spatially smooth
solutions; the supplied kernels provide that smoothness at positive time.
Uniqueness for the supplied compact kernels then gives equality of continuous
initial-data evolutions and pushforward of their actual conjugate probabilities.
No covering-kernel formula or entropy equality is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [BoundarylessManifold I N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private theorem laplacian_comp_local_isometry
    (g : SmoothRiemannianMetric I M) (gLift : SmoothRiemannianMetric I N)
    {π : N → M} (hπ : ContMDiff I I ∞ π)
    (hlocal : IsLocalDiffeomorphOn I I ∞ π univ)
    (hinner : ∀ y, ∀ v w : TangentSpace I y,
      gLift.inner y v w = g.inner (π y) (mfderiv I I π y v) (mfderiv I I π y w))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : N) :
    laplacian (LeviCivita gLift) gLift (f ∘ π) x =
      laplacian (LeviCivita g) g f (π x) := by
  obtain ⟨Φ, hxΦ, hEq⟩ := hlocal ⟨x, mem_univ x⟩
  have hnear : π =ᶠ[𝓝 x] Φ :=
    eventually_of_mem (Φ.open_source.mem_nhds hxΦ) fun y hy => hEq hy
  have hinnerΦ : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      gLift.inner y v w = g.inner (Φ y) (mfderiv I I Φ y v) (mfderiv I I Φ y w) := by
    filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
    have hynear : π =ᶠ[𝓝 y] Φ :=
      eventually_of_mem (Φ.open_source.mem_nhds hy) fun z hz => hEq hz
    intro v w
    have hd (v : TangentSpace I y) :
        (mfderiv I I π y v : E) = mfderiv I I (Φ : N → M) y v := by
      rw [hynear.mfderiv_eq]
      rfl
    have hh := hinner y v w
    rw [hd v, hd w, hEq hy] at hh
    exact hh
  rw [laplacian_congr_of_eventuallyEq (LeviCivita gLift) gLift
    (hf.comp hπ).contMDiffAt
    (hf.contMDiffAt.comp x ((Φ.contMDiffOn_toFun.contMDiffAt
      (Φ.open_source.mem_nhds hxΦ)).of_le (by decide))) (hnear.fun_comp f)]
  rw [laplacian_eq_of_partialDiffeomorph_inner gLift g Φ hxΦ hinnerΦ
    (by simpa only [← hEq hxΦ] using (hf.contMDiffAt (x := π x)).of_le (by decide)), ← hEq hxΦ]

/-- A fixed smooth local isometry pulls back a heat solution with smooth
positive-time spatial slices, retaining the continuous initial datum. -/
theorem IsHeatSolution.comp_local_isometry_of_smooth_spatial_slices
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {a b : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g a b φ u)
    (husp : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    {π : N → M} (hπ : ContMDiff I I ∞ π)
    (hlocal : IsLocalDiffeomorphOn I I ∞ π univ)
    (hinner : ∀ t ∈ Icc a b, ∀ y, ∀ v w : TangentSpace I y,
      (gLift t).inner y v w =
        (g t).inner (π y) (mfderiv I I π y v) (mfderiv I I π y w)) :
    IsHeatSolution gLift a b (φ ∘ π) (fun t => u t ∘ π) := by
  refine ⟨?_, fun t ht => (hu.spatialC2 t ht).comp (hπ.of_le (by decide)), ?_,
    fun x => hu.initial (π x)⟩
  · exact hu.continuous.comp
      (continuous_fst.prodMk (hπ.continuous.comp continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  · intro t ht x
    have he := laplacian_comp_local_isometry (g t) (gLift t) hπ hlocal
      (hinner t (Ioo_subset_Icc_self ht)) (husp t ht) x
    simpa only [sliceLaplacian, he, Function.comp_apply] using hu.equation t ht (π x)

/-- The same supplied compact kernels intertwine on every continuous initial
function under a timewise local isometry. -/
theorem IsEvolvingHeatKernel.kernelEvolution_comp_local_isometry [CompactSpace M] [CompactSpace N]
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {K : KernelFunction M} {KLift : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hLift : IsEvolvingHeatKernel gLift a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {π : N → M} (hπ : ContMDiff I I ∞ π)
    (hlocal : IsLocalDiffeomorphOn I I ∞ π univ)
    (hinner : ∀ r ∈ Icc a b, ∀ y, ∀ v w : TangentSpace I y,
      (gLift r).inner y v w =
        (g r).inner (π y) (mfderiv I I π y v) (mfderiv I I π y w))
    {φ : M → ℝ} (hφ : Continuous φ) (q : N) :
    kernelEvolution gLift KLift s (φ ∘ π) t q = kernelEvolution g K s φ t (π q) := by
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  have husp : ∀ r ∈ Ioo s b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution g K s φ r) := by
    intro r hr
    exact (hK.smoothPositiveTimeData s hs φ hφ).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨⟨hr.1, hr.2.le⟩, mem_univ x⟩)
  have hu := (hK.solvesContinuousData s hs φ hφ).comp_local_isometry_of_smooth_spatial_slices
    husp hπ hlocal
    (fun r hr => hinner r ⟨has.trans hr.1, hr.2⟩)
  exact (hLift.uniqueContinuousData s hs (φ ∘ π) (hφ.comp hπ.continuous)
    (fun r => kernelEvolution g K s φ r ∘ π) hu t ⟨hst.le, htb⟩ q).symm

/-- Pushforward of the actual lifted conjugate probability is the actual base
probability. This follows from the metric local-isometry law and heat uniqueness;
no sum-of-densities formula is assumed. -/
theorem IsEvolvingHeatKernel.map_conjugateKernelMeasure_of_local_isometry
    [CompactSpace M] [CompactSpace N]
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {K : KernelFunction M} {KLift : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hLift : IsEvolvingHeatKernel gLift a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {π : N → M} (hπ : ContMDiff I I ∞ π)
    (hlocal : IsLocalDiffeomorphOn I I ∞ π univ)
    (hinner : ∀ r ∈ Icc a b, ∀ y, ∀ v w : TangentSpace I y,
      (gLift r).inner y v w =
        (g r).inner (π y) (mfderiv I I π y v) (mfderiv I I π y w)) (q : N) :
    Measure.map π (conjugateKernelMeasure gLift KLift t q s) =
      conjugateKernelMeasure g K t (π q) s := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb (π q)
  let := hLift.isProbabilityMeasure_conjugate has hst.le htb q
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  calc
    _ = ∫ y, f (π y) ∂conjugateKernelMeasure gLift KLift t q s :=
      integral_map hπ.continuous.measurable.aemeasurable
        (show AEStronglyMeasurable (fun x => f x) _ from f.continuous.aestronglyMeasurable)
    _ = kernelEvolution gLift KLift s (f ∘ π) t q :=
      (hLift.kernelEvolution_eq_integral has hst.le htb q (f ∘ π)).symm
    _ = kernelEvolution g K s f t (π q) :=
      hK.kernelEvolution_comp_local_isometry hLift has hst htb hπ hlocal hinner f.continuous q
    _ = _ := hK.kernelEvolution_eq_integral has hst.le htb (π q) f

end RicciFlow.Analysis.Heat.Evolving
