/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelHarnackPairing

/-!
# Pointwise Perelman Harnack sign for the actual same kernel

Pairing against a positive slice of the same heat kernel and taking its genuine
initial-data limit turns the proved weighted sign into the pointwise sign.
This avoids any auxiliary approximate identity or strengthened test hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original pointwise Harnack sign follows from the actual weighted
terminal argument for the same kernel, through the oldest time face. -/
theorem terminalV_nonpos {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hE : WeightedTerminalEntropyLaw S.base.metric K a b)
    (hT : T ∈ Ioc a b) (hτ : τ ∈ Ioc 0 (T - a)) (p x : M) :
    terminalV S K p T τ x ≤ 0 := by
  let s := T - τ
  have hs : s ∈ Ico a T := ⟨by dsimp [s]; linarith [hτ.2], by dsimp [s]; linarith [hτ.1]⟩
  have hsb : s ∈ Ico a b := ⟨hs.1, hs.2.trans_le hT.2⟩
  have hv : Continuous (terminalV S K p T τ) :=
    (terminalV_contMDiffOn S hg hK hT.2 p).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hτ, mem_univ y⟩)
  have hlim := (hK.uniformInitial s hsb (terminalV S K p T τ) hv).tendsto_at x
  rw [nhdsWithin_Ioc_eq_nhdsGT hsb.2] at hlim
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hsb.2] with r hr
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x r y s) :=
    (hK.smooth.contMDiffOn_fixed_pole hr.2.le x).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨hs.1, hr.1⟩, mem_univ y⟩)
  have hh := (harnackPairing_nonpos_and_tendsto S hS hreg hg hK hE hT hs hφ
    (fun y => (hK.positive s r hs.1 hr.1 hr.2.le x y).le) p).1 τ
    ⟨hτ.1, by dsimp [s]; linarith⟩
  change (∫ y, terminalV S K p T τ y *
    kernelEvolution S.base.metric K s (fun y => K x r y s) s y
      ∂sliceVolume S.base.metric s) ≤ 0 at hh
  simp only [kernelEvolution_self] at hh
  simpa only [kernelEvolution, ite_eq_right hr.1.ne', mul_comm] using hh

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
