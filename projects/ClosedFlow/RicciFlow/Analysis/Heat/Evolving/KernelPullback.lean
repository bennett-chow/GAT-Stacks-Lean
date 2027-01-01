/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPullbackGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # The full kernel under an actual cross-model diffeomorphism

All fifteen fields concern the explicit transported kernel and actual pulled
metric. The manifolds and chart targets may differ, while the original time
set, one-sided derivative intervals and equal-time identity remain unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Local smooth kernel extensions compose with the actual product map, even
at the outer time faces. No identity-on-points condition is required. -/
theorem KernelSmoothOn.pullbackCross (Φ : M ≃ₘ⟮I, J⟯ N)
    {K : KernelFunction N} {a b : ℝ} (hK : KernelSmoothOn (I := J) K a b) :
    KernelSmoothOn (I := I) (fun x t y s => K (Φ x) t (Φ y) s) a b := by
  let Ψ : (ℝ × M) × (ℝ × M) → (ℝ × N) × (ℝ × N) :=
    fun p => ((p.1.1, Φ p.1.2), (p.2.1, Φ p.2.2))
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
      (fun p : ℝ × M => (p.1, Φ p.2)) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  have hΨ : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      ((𝓘(ℝ, ℝ).prod J).prod (𝓘(ℝ, ℝ).prod J)) ∞ Ψ :=
    (ht.comp contMDiff_fst).prodMk (ht.comp contMDiff_snd)
  intro p hp
  obtain ⟨U, hU, f, hf, heq⟩ := hK (Ψ p) hp
  refine ⟨Ψ ⁻¹' U, hΨ.continuous.continuousAt.preimage_mem_nhds hU,
    f ∘ Ψ, hf.comp hΨ.contMDiffOn (fun _ h => h), ?_⟩
  intro q hq
  exact heq ⟨hq.1, hq.2⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [T2Space M] [IsManifold J ∞ N] [T2Space N]
  [I.Boundaryless] [J.Boundaryless]

/-- Pullback transports the actual finite-regularity heat-solution class. -/
theorem IsHeatSolution.pullbackCross
    {g : ℝ → SmoothRiemannianMetric J N} {a b : ℝ} {f : N → ℝ} {u : ℝ → N → ℝ}
    (hu : IsHeatSolution g a b f u) (Φ : M ≃ₘ⟮I, J⟯ N) :
    IsHeatSolution (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) a b
      (f ∘ Φ) (fun t => u t ∘ Φ) := by
  refine ⟨hu.continuous.comp
    (continuous_fst.prodMk (Φ.continuous.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩),
    fun t ht => (hu.spatialC2 t ht).comp (Φ.contMDiff.of_le (by simp)), ?_, ?_⟩
  · intro t ht x
    rw [sliceLaplacian_pullbackCross g Φ t (hu.spatialC2 t ht).contMDiffAt]
    exact hu.equation t ht (Φ x)
  · intro x
    exact hu.initial (Φ x)

/-- Heat-solution conjugacy is an equivalence, so arbitrary source solutions
can be pushed to the original uniqueness class without an extra PDE premise. -/
theorem isHeatSolution_pullbackCross_iff
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    {a b : ℝ} {f : N → ℝ} {u : ℝ → N → ℝ} :
    IsHeatSolution (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) a b
      (f ∘ Φ) (fun t => u t ∘ Φ) ↔ IsHeatSolution g a b f u := by
  constructor
  · intro h
    have hback (t : ℝ) :
        Diffeomorph.pullbackMetricCross (Diffeomorph.pullbackMetricCross (g t) Φ) Φ.symm =
          g t := Diffeomorph.pullbackMetricCross_symm_eq_iff.mp rfl
    simpa only [hback, Function.comp_def, Φ.apply_symm_apply] using h.pullbackCross Φ.symm
  · exact fun h => h.pullbackCross Φ

variable [CompactSpace M] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [J.Boundaryless] in
/-- Exact integral evolution conjugacy for arbitrary data and times, including
the explicit identity at equal time. The sampling volume is the original one. -/
theorem kernelEvolution_pullbackCross
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (K : KernelFunction N) (s : ℝ) (f : M → ℝ) (t : ℝ) (x : M) :
    kernelEvolution (fun r => Diffeomorph.pullbackMetricCross (g r) Φ)
      (fun z v y u => K (Φ z) v (Φ y) u) s f t x =
        kernelEvolution g K s (f ∘ Φ.symm) t (Φ x) := by
  unfold kernelEvolution
  split_ifs
  · exact (congrArg f (Φ.symm_apply_apply x)).symm
  · simpa only [Function.comp_apply, Φ.symm_apply_apply] using
      integral_sliceVolume_pullbackCross g Φ s
        (fun y => K (Φ x) t y s * f (Φ.symm y))

/-- The explicit transported kernel satisfies ALL fifteen original kernel
fields on the same nondegenerate closed slab and for the actual pullback metric. -/
theorem IsEvolvingHeatKernel.pullbackCross
    {g : ℝ → SmoothRiemannianMetric J N} {a b : ℝ} {K : KernelFunction N}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (Φ : M ≃ₘ⟮I, J⟯ N) :
    IsEvolvingHeatKernel (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) a b
      (fun x t y s => K (Φ x) t (Φ y) s) := by
  have htmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
      (fun p : ℝ × M => (p.1, Φ p.2)) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  have hsp (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : N) :
      ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const)
  have hear (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : N) :
      ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hK.smooth.pullbackCross Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb x y
    exact hK.positive s t has hst htb (Φ x) (Φ y)
  · intro s t has hst htb x y
    change HasDerivWithinAt (fun r => K (Φ x) r (Φ y) s)
      (sliceLaplacian (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) t
        ((fun z => K z t (Φ y) s) ∘ Φ) x) (Icc s b) t
    rw [sliceLaplacian_pullbackCross g Φ t
      ((hsp s t has hst htb (Φ y)).of_le (by simp)).contMDiffAt]
    exact hK.forward s t has hst htb (Φ x) (Φ y)
  · intro s t has hst htb x y
    change HasDerivWithinAt (fun r => K (Φ x) t (Φ y) r)
      (-sliceLaplacian (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) s
        ((fun z => K (Φ x) t z s) ∘ Φ) y -
        volumeRateWithin (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) a b s y *
          K (Φ x) t (Φ y) s) (Icc a t) s
    rw [sliceLaplacian_pullbackCross g Φ s
      ((hear s t has hst htb (Φ x)).of_le (by simp)).contMDiffAt,
      volumeRateWithin_pullbackCross hg hab ⟨has, hst.le.trans htb⟩ Φ y]
    exact hK.adjoint s t has hst htb (Φ x) (Φ y)
  · intro s t has hst htb x f hf
    have hp := Diffeomorph.measurePreserving_pullbackMetricCross (g s) Φ
    have h := hp.integrable_comp_of_integrable
        (hK.integrableEarlier s t has hst htb (Φ x) (f ∘ Φ.symm)
          (hf.comp Φ.symm.continuous))
    simpa only [Function.comp_def, Φ.symm_apply_apply, sliceVolume] using h
  · intro s t has hst htb y f hf
    have hp := Diffeomorph.measurePreserving_pullbackMetricCross (g t) Φ
    have h := hp.integrable_comp_of_integrable
        (hK.integrableLater s t has hst htb (Φ y) (f ∘ Φ.symm)
          (hf.comp Φ.symm.continuous))
    simpa only [Function.comp_def, Φ.symm_apply_apply, sliceVolume] using h
  · intro s t has hst htb x
    exact (integral_sliceVolume_pullbackCross g Φ s (fun y => K (Φ x) t y s)).trans
      (hK.mass s t has hst htb (Φ x))
  · intro s r t has hsr hrt htb x y
    exact (hK.composition s r t has hsr hrt htb (Φ x) (Φ y)).trans
      (integral_sliceVolume_pullbackCross g Φ r
        (fun z => K (Φ x) t z r * K z r (Φ y) s)).symm
  · intro s hs f hf
    change IsHeatSolution (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) s b f
      (fun t x => kernelEvolution (fun r => Diffeomorph.pullbackMetricCross (g r) Φ)
        (fun z v y u => K (Φ z) v (Φ y) u) s f t x)
    have h := (hK.solvesContinuousData s hs (f ∘ Φ.symm)
      (hf.comp Φ.symm.continuous)).pullbackCross Φ
    simpa only [Function.comp_def, kernelEvolution_pullbackCross,
      Φ.symm_apply_apply] using h
  · intro s hs f hf u hu t ht x
    have hu' : IsHeatSolution g s b (f ∘ Φ.symm) (fun r => u r ∘ Φ.symm) :=
      (isHeatSolution_pullbackCross_iff g Φ).mp (by
        simpa only [Function.comp_def, Φ.symm_apply_apply] using hu)
    have h := hK.uniqueContinuousData s hs (f ∘ Φ.symm)
      (hf.comp Φ.symm.continuous) (fun r => u r ∘ Φ.symm) hu' t ht (Φ x)
    simpa only [Function.comp_apply, Φ.symm_apply_apply,
      kernelEvolution_pullbackCross] using h
  · intro s hs f hf
    change ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => kernelEvolution
        (fun r => Diffeomorph.pullbackMetricCross (g r) Φ)
        (fun z v y u => K (Φ z) v (Φ y) u) s f p.1 p.2)
      (Ioc s b ×ˢ univ)
    have h := (hK.smoothPositiveTimeData s hs (f ∘ Φ.symm)
      (hf.comp Φ.symm.continuous)).comp htmap.contMDiffOn
        (s := Ioc s b ×ˢ (univ : Set M)) (fun p hp => ⟨hp.1, mem_univ _⟩)
    simpa only [Function.comp_def, Function.uncurry, kernelEvolution_pullbackCross] using h
  · intro s hs f hf
    have h := (hK.uniformInitial s hs (f ∘ Φ.symm) (hf.comp Φ.symm.continuous)).comp Φ
    simpa only [Function.comp_def, Φ.symm_apply_apply,
      kernelEvolution_pullbackCross] using h
  · intro s hs f hf
    change ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => kernelEvolution
        (fun r => Diffeomorph.pullbackMetricCross (g r) Φ)
        (fun z v y u => K (Φ z) v (Φ y) u) s f p.1 p.2)
      (Icc s b ×ˢ univ)
    have h := (hK.smoothInitial s hs (f ∘ Φ.symm) (hf.comp Φ.symm.contMDiff)).comp
      htmap.contMDiffOn (s := Icc s b ×ˢ (univ : Set M))
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    simpa only [Function.comp_def, Function.uncurry, kernelEvolution_pullbackCross] using h
  · intro t ht x f hf
    have heq (s : ℝ) :
        (∫ y, K (Φ x) t (Φ y) s * f y
          ∂sliceVolume (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) s) =
        ∫ y, K (Φ x) t y s * (f ∘ Φ.symm) y ∂sliceVolume g s := by
      simpa only [Function.comp_apply, Φ.symm_apply_apply] using
        integral_sliceVolume_pullbackCross g Φ s
          (fun y => K (Φ x) t y s * f (Φ.symm y))
    simpa only [heq, Function.comp_apply, Φ.symm_apply_apply] using
      hK.weakEarlier t ht (Φ x) (f ∘ Φ.symm) (hf.comp Φ.symm.continuous)
  · intro s hs y f hf
    have heq (t : ℝ) :
        (∫ x, K (Φ x) t (Φ y) s * f x
          ∂sliceVolume (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) t) =
        ∫ x, K x t (Φ y) s * (f ∘ Φ.symm) x ∂sliceVolume g t := by
      simpa only [Function.comp_apply, Φ.symm_apply_apply] using
        integral_sliceVolume_pullbackCross g Φ t
          (fun x => K x t (Φ y) s * f (Φ.symm x))
    simpa only [heq, Function.comp_apply, Φ.symm_apply_apply] using
      hK.weakLater s hs (Φ y) (f ∘ Φ.symm) (hf.comp Φ.symm.continuous)

/-- The same explicit transported kernel works on every admitted closed
restriction of the original time set. No interval extension is introduced. -/
theorem IsEvolvingHeatKernelOn.pullbackCross
    {g : ℝ → SmoothRiemannianMetric J N} {V : Set ℝ} {K : KernelFunction N}
    (hK : IsEvolvingHeatKernelOn g V K)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g V)
    (Φ : M ≃ₘ⟮I, J⟯ N) :
    IsEvolvingHeatKernelOn (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) V
      (fun x t y s => K (Φ x) t (Φ y) s) := by
  intro a b hab hsub
  exact (hK a b hab hsub).pullbackCross hab
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub) Φ

end RicciFlow.Analysis.Heat.Evolving
