/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPerelmanEvolution
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedHeat
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas

/-!
# Monotonicity of the actual weighted Perelman pairing

The local adjoint inequality gives monotonicity against the same forward heat
weight, including its initial time face. This proves no terminal value and no
pointwise sign for Perelman v; those require the separate entropy limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Parabolic
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual signed Harnack pairing is continuous through its oldest time
face. No positivity or Ricci equation is needed for this regularity. -/
theorem harnackPairing_continuousOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {a b T s₀ : ℝ}
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    ContinuousOn (harnackPairing S K p T s₀ φ) (Ioc 0 (T - s₀)) := by
  have hv := (terminalV_forward_contMDiffOn S hg hK hT p).continuousOn.mono
    (show Ico s₀ T ×ˢ (univ : Set M) ⊆ Ico a T ×ˢ univ from
      fun _ hq => ⟨⟨hs.1.trans hq.1.1, hq.1.2⟩, hq.2⟩)
  have hh := (hK.smoothInitial s₀ ⟨hs.1, hs.2.trans_le hT⟩ φ hφ).continuousOn.mono
    (show Ico s₀ T ×ˢ (univ : Set M) ⊆ Icc s₀ b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1, hq.1.2.le.trans hT⟩, hq.2⟩)
  have hi := continuousOn_sliceVolume_integral hg
    (show Ico s₀ T ⊆ Icc a b from fun _ ht => ⟨hs.1.trans ht.1, ht.2.le.trans hT⟩)
    (v := fun r y => terminalV S K p T (T - r) y * kernelEvolution S.base.metric K s₀ φ r y)
    (hv.mul hh)
  have hc := hi.comp (continuous_const.sub continuous_id).continuousOn
    (show MapsTo (fun τ : ℝ => T - τ) (Ioc 0 (T - s₀)) (Ico s₀ T) from
      fun _ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_sub_cancel, harnackPairing] using! hc

/-- The original weighted Harnack pairing is antitone for every nonnegative
smooth datum, on the exact interval including the oldest time face. -/
theorem harnackPairing_antitoneOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s₀ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ x, 0 ≤ φ x) (p : M) :
    AntitoneOn (harnackPairing S K p T s₀ φ) (Ioc 0 (T - s₀)) := by
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => terminalV S K p T (T - q.1) q.2) (Ioo s₀ T ×ˢ univ) :=
    (terminalV_forward_contMDiffOn S hg hK hT p).mono
      (fun _ hq => ⟨⟨hs.1.trans hq.1.1.le, hq.1.2⟩, hq.2⟩)
  have hd (τ : ℝ) (hτ : τ ∈ Ioo 0 (T - s₀)) :=
    (heat_weight_pairing_hasDerivAt hg hK hs hT
      (t := T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ hφ
      (v := fun r => terminalV S K p T (T - r)) hv).comp_const_sub T τ
  have hd' (τ : ℝ) (hτ : τ ∈ Ioo 0 (T - s₀)) :
      HasDerivAt (harnackPairing S K p T s₀ φ)
        (∫ x, heatAdjoint S.base.metric (fun r => terminalV S K p T (T - r)) (T - τ) x *
          kernelEvolution S.base.metric K s₀ φ (T - τ) x ∂sliceVolume S.base.metric (T - τ)) τ := by
    simpa only [sub_sub_cancel, neg_neg, harnackPairing] using! hd τ hτ
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (harnackPairing_continuousOn S hg hK hT hs hφ p)
  · intro τ hτ
    exact (hd' τ (by simpa only [interior_Ioc] using hτ)).differentiableAt.differentiableWithinAt
  · intro τ hτ
    have ht : τ ∈ Ioo 0 (T - s₀) := by simpa only [interior_Ioc] using hτ
    rw [(hd' τ ht).deriv]
    apply integral_nonpos
    intro x
    exact mul_nonpos_of_nonpos_of_nonneg
      (terminalV_heatAdjoint_nonpos S hS hreg hK hT
        ⟨by linarith [ht.2, hs.1], by linarith [ht.1]⟩ p x)
      (kernelEvolution_nonneg S.base.metric hK hs.1 (by linarith [ht.2])
        (by linarith [ht.1]) hφpos x)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
