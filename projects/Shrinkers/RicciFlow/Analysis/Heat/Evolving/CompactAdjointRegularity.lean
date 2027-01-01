/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactAdjointDef
import RicciFlow.Analysis.Heat.Evolving.KernelWithinRegularity
import RicciFlow.Analysis.IntegralKernel.ManifoldCompactSupportSmoothing

/-! # Regularity of actual compact terminal-data adjoint evolution -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact terminal data give jointly smooth actual adjoint evolution
on the open earlier-time slab, without finite total ambient volume. -/
theorem contMDiffOn_compactAdjointEvolution_open
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (htb : t ≤ b) {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (compactAdjointEvolution g K t f)) (Ioo a t ×ˢ univ) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hk : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × M => K p.2 t p.1.2 p.1.1)
      ((Ioo a t ×ˢ univ) ×ˢ univ) :=
    hK.comp (((contMDiffOn_const (c := t)).prodMk contMDiffOn_snd).prodMk contMDiffOn_fst)
      (fun p hp => ⟨hp.1.1.1.le, hp.1.1.2, htb⟩)
  have hi := hk.integral_smul_compact_support (isOpen_Ioo.prod isOpen_univ)
    (riemannianVolumeMeasure I M (g t)) _ f hf hc
  apply hi.congr
  intro p hp
  simp only [Function.uncurry, compactAdjointEvolution, ite_eq_right hp.1.2.ne,
    smul_eq_mul, mul_comm]

omit [I.Boundaryless] in
/-- The actual adjoint integral is jointly continuous through the original
earlier face, away from its terminal-data face. -/
theorem continuousOn_compactAdjointEvolution_before_terminal
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (htb : t ≤ b) {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousOn (Function.uncurry (compactAdjointEvolution g K t f)) (Ico a t ×ˢ univ) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hk : ContinuousOn (fun p : (ℝ × M) × M => K p.2 t p.1.2 p.1.1)
      ((Ico a t ×ˢ univ) ×ˢ univ) :=
    hK.continuousOn.comp ((continuous_const.prodMk continuous_snd).prodMk
      continuous_fst).continuousOn (fun p hp => ⟨hp.1.1.1, hp.1.1.2, htb⟩)
  have hi := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M (g t))
    (f := fun p : ℝ × M => fun x => K x t p.2 p.1 * f x) hc
    (hk.mul (hf.comp continuous_snd).continuousOn)
    (fun p x _ hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  apply hi.congr
  intro p hp
  simp only [Function.uncurry, compactAdjointEvolution, ite_eq_right hp.1.2.ne]

end RicciFlow.Analysis.Heat.Evolving
