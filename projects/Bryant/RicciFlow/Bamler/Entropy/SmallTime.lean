/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Bamler.Entropy.PointedPerelman
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityContinuity
import Mathlib.Topology.Piecewise

/-! # The pointwise small-time limit of canonical Nash entropy

The proved weighted terminal law, specialized to weight one, applies to the
same kernel as the pointed entropy. No Ricci-flow equation is required.
This module does not assert uniformity over moving poles or metric families.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Nash entropy tends to zero as the backward scale decreases to zero at a
fixed pole, including a pole on the terminal slab face. -/
theorem tendsto_pointedNashEntropy_zero
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (x : M) :
    Tendsto (fun τ => pointedNashEntropy g K (T - τ) T x)
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 0) := by
  have hw := (analyticOutputs_of_full_kernel hK (hT.1.trans_le hT.2) hg).weightedEntropy
    T hT x (fun _ _ => (1 : ℝ)) 1 (fun _ _ => measurable_const)
    ⟨1, by norm_num, Filter.Eventually.of_forall (fun _ _ => by norm_num)⟩
    tendsto_const_nhds
  dsimp only [terminalPotential, terminalDensity] at hw
  have hd : Tendsto (fun τ => densityNashEntropy (g (T - τ)) τ
      (fun y => K x T y (T - τ)))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 0) := by
    simpa only [densityNashEntropy, terminalPotential, perelmanPotential, terminalDensity,
      sliceVolume, mul_one, one_mul, mul_comm, sub_self]
      using hw.2.sub_const ((Module.finrank ℝ E : ℝ) / 2)
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have he := densityNashEntropy_eq_pointedNashEntropy hK
    (show a ≤ T - τ by linarith [hτ.2])
    (show T - τ < T by linarith [hτ.1]) hT.2 x
  simpa only [sub_sub_cancel] using he

/-- Setting the zero-scale value to zero makes the canonical pointed entropy
continuous from the right on its physical scale interval. -/
theorem continuousWithinAt_update_pointedNashEntropy_zero
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (x : M) :
    ContinuousWithinAt (Function.update
      (fun τ => pointedNashEntropy g K (T - τ) T x) 0 0) (Icc 0 (T - a)) 0 := by
  classical
  rw [continuousWithinAt_update_same, Icc_sdiff_left]
  exact tendsto_pointedNashEntropy_zero hK hg hT x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Fixed-pole pointed entropy is continuous at every positive physical scale,
including the earliest-time endpoint, for a locally smooth evolving metric. -/
theorem pointedNashEntropy_continuousOn_scale
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hTb : T ≤ b) (x : M) :
    ContinuousOn (fun τ => pointedNashEntropy g K (T - τ) T x)
      (Ioc 0 (T - a)) := by
  let J := Ioc (0 : ℝ) (T - a)
  let G := fun τ => g (T - τ)
  let u := fun τ y => K x T y (T - τ)
  have hslab (τ : ℝ) (hτ : τ ∈ J) : T - τ ∈ Ico a T :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hmetric := hg.contMDiffOn.comp
    ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
    (show Set.MapsTo (fun p : ℝ × M => (T - p.1, p.2)) (J ×ˢ univ)
      (Icc a b ×ˢ univ) from fun p hp =>
        ⟨⟨(hslab p.1 hp.1).1, (hslab p.1 hp.1).2.le.trans hTb⟩, mem_univ _⟩)
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ) :=
    (hK.smooth.contMDiff_earlier hTb x).comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p hp => ⟨hslab p.1 hp.1, mem_univ _⟩)
  have hp : ∀ τ ∈ J, ∀ y, 0 < u τ y := fun τ hτ =>
    hK.positive (T - τ) T (hslab τ hτ).1 (hslab τ hτ).2 hTb x
  have hc := densityNashEntropy_continuousOn G hmetric u hu
    (show J ⊆ Ioi (0 : ℝ) from fun _ hτ => hτ.1) hp
  apply hc.congr
  intro τ hτ
  have he := densityNashEntropy_eq_pointedNashEntropy hK
    (hslab τ hτ).1 (hslab τ hτ).2 hTb x
  simpa only [sub_sub_cancel] using he.symm

/-- The actual pointed entropy, extended by zero at zero scale, is continuous
on the whole closed physical scale interval. -/
theorem continuousOn_update_pointedNashEntropy
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (x : M) :
    ContinuousOn (Function.update
      (fun τ => pointedNashEntropy g K (T - τ) T x) 0 0) (Icc 0 (T - a)) := by
  classical
  rw [continuousOn_update_iff, Icc_sdiff_left]
  exact ⟨pointedNashEntropy_continuousOn_scale hK hg hT.2 x,
    fun _ => tendsto_pointedNashEntropy_zero hK hg hT x⟩

end RicciFlow.Bamler.Entropy
