/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedTerminalLimits
import RicciFlow.Analysis.Calculus.WeightedEntropyBoundary

/-!
# The original terminal Harnack pairing, with its genuine integrability and sign

The exact same-kernel weighted identities combine with the original weighted
entropy law and the actual mixed-term limit. The scalar boundary argument
proves the full pairing limit and sign without a Fisher asymptotic.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Calculus
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual Harnack pairing is nonpositive at every positive age, including
the oldest face, and tends to zero at the terminal pole time. -/
theorem harnackPairing_nonpos_and_tendsto {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s₀ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hE : WeightedTerminalEntropyLaw S.base.metric K a b)
    (hT : T ∈ Ioc a b) (hs : s₀ ∈ Ico a T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 ≤ φ y) (p : M) :
    (∀ τ ∈ Ioc 0 (T - s₀), harnackPairing S K p T s₀ φ τ ≤ 0) ∧
      Tendsto (harnackPairing S K p T s₀ φ) (𝓝[Ioc (0 : ℝ) (T - s₀)] 0) (𝓝 0) := by
  have hh := weighted_entropy_boundary (sub_pos.mpr hs.2)
    (entropyPairing_continuousOn hg hK hT.2 hs hφ p)
    (fun τ hτ => (entropyPairing_hasDerivAt S hS hreg hg hK hT.2 hs hτ hφ p).differentiableAt)
    (entropyPairing_tendsto hK hE hT hs hφ.continuous p)
    (laplacianPairing_tendsto hg hK hT hs hφ p)
    (harnackPairing_antitoneOn S hS hreg hg hK hT.2 hs hφ hφpos p)
    (fun τ hτ => harnackPairing_eq_entropy_deriv S hS hreg hg hK hT.2 hs hτ hφ p)
  refine ⟨hh.1, ?_⟩
  rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr hs.2)]
  exact hh.2

/-- All three components of the original Ricci terminal-pairing field: genuine
integrability, the closed-age sign, and the full zero terminal limit. -/
theorem closed_harnack_pairing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hE : WeightedTerminalEntropyLaw S.base.metric K a b)
    {T : ℝ} (hT : T ∈ Ioc a b) (p : M) {s₀ : ℝ} (hs : s₀ ∈ Ico a T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 ≤ φ y) :
    (∀ τ ∈ Ioc 0 (T - s₀), Integrable
      (fun y => terminalV S K p T τ y * kernelEvolution S.base.metric K s₀ φ (T - τ) y)
      (sliceVolume S.base.metric (T - τ))) ∧
    (∀ τ ∈ Ioc 0 (T - s₀), harnackPairing S K p T s₀ φ τ ≤ 0) ∧
    Tendsto (harnackPairing S K p T s₀ φ) (𝓝[Ioc (0 : ℝ) (T - s₀)] 0) (𝓝 0) := by
  refine ⟨?_, harnackPairing_nonpos_and_tendsto S hS hreg hg hK hE hT hs hφ hφpos p⟩
  intro τ hτ
  apply terminalV_mul_integrable S hg hK hT.2 p ⟨hτ.1, by linarith [hτ.2, hs.1]⟩
  have hc := (hK.solvesContinuousData s₀ ⟨hs.1, hs.2.trans_le hT.2⟩ φ hφ.continuous).continuous
  exact hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨by linarith [hτ.2], by linarith [hτ.1, hT.2]⟩, mem_univ y⟩)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
