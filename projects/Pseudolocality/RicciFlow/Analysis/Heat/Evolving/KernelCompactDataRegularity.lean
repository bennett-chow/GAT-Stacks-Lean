/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWithinRegularity
import RicciFlow.Analysis.IntegralKernel.ManifoldCompactSupportSmoothing

/-! # Actual compact-data evolution on a possibly noncompact original manifold -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual original-volume integral, with prescribed data at equal time.
The complete-manifold contract uses compactly supported smooth data; no finite
ambient volume or integrability of arbitrary continuous data is imposed. -/
def compactDataEvolution (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s : ℝ) (f : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  if t = s then f x else ∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)

/-- The actual compact-data integral has globally smooth spatial slices at every
positive time, including the original final endpoint. -/
theorem contMDiff_compactDataEvolution_slice
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (compactDataEvolution g K s f t) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  have hk : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun p : M × M => K p.1 t p.2 s) := by
    apply contMDiffOn_univ.mp
    exact hK.comp (s := univ)
      (((contMDiffOn_const (c := t)).prodMk contMDiffOn_fst).prodMk
        ((contMDiffOn_const (c := s)).prodMk contMDiffOn_snd))
      (fun _ _ => ⟨has, hst, htb⟩)
  have hh := hk.integral_smul_compact_support
    (riemannianVolumeMeasure I M (g s)) _ f hf hc
  change ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => compactDataEvolution g K s f t x)
  simpa only [compactDataEvolution, ite_eq_right hst.ne', smul_eq_mul, mul_comm] using hh

omit [I.Boundaryless] in
/-- The actual compact-data integral is jointly continuous on the positive-time
closed-final slab, with no smooth extension beyond the original slab. -/
theorem continuousOn_compactDataEvolution_positive
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousOn (Function.uncurry (compactDataEvolution g K s f)) (Ioc s b ×ˢ univ) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  have hk : ContinuousOn (fun p : (ℝ × M) × M => K p.1.2 p.1.1 p.2 s)
      ((Ioc s b ×ˢ univ) ×ˢ univ) :=
    hK.continuousOn.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      (fun _ hp => ⟨has, hp.1.1.1, hp.1.1.2⟩)
  have hi := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M (g s))
    (f := fun p : ℝ × M => fun y => K p.2 p.1 y s * f y) hc
    (hk.mul (hf.comp continuous_snd).continuousOn)
    (fun p y _ hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])
  apply hi.congr
  intro p hp
  simp only [Function.uncurry, compactDataEvolution, ite_eq_right hp.1.1.ne']

end RicciFlow.Analysis.Heat.Evolving
