/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.WindowSetIntegrals
import RicciFlow.Analysis.Integration.Measure.CompactProductSetIntegral

/-! # Earlier-time averaging and Fubini for the actual evolving kernel -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Averaging the actual earlier kernel mass over its original closed time
window gives a jointly continuous field in the later point and time. -/
theorem continuousOn_kernel_earlier_window_mass
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d e f : ℝ} {K : KernelFunction M}
    (hkernel : KernelSmoothOn (I := I) K a b) (hg : LocallySmoothOn g (Icc a b))
    (hae : a ≤ e) (hef : e ≤ f) (hfc : f < c) (hdb : d ≤ b)
    {A : Set M} (hA : MeasurableSet A) :
    ContinuousOn (fun z : ℝ × M =>
      ∫ w in e..f, ∫ y in A, K z.2 z.1 y w ∂sliceVolume g w) (Icc c d ×ˢ univ) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hmass := continuousOn_kernel_earlier_set_mass hkernel hg hae hfc hdb hA
  have hF : ContinuousOn (fun z : (ℝ × M) × ℝ =>
      ∫ y in A, K z.1.2 z.1.1 y z.2 ∂sliceVolume g z.2)
      ((Icc c d ×ˢ univ) ×ˢ Icc e f) :=
    hmass.comp (f := fun z : (ℝ × M) × ℝ => ((z.1.1, z.2), z.1.2))
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)).continuousOn
      (fun z hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩)
  have hi : ContinuousOn (fun z : ℝ × M =>
      ∫ w in Icc e f, ∫ y in A, K z.2 z.1 y w ∂sliceVolume g w)
      (Icc c d ×ˢ univ) :=
    continuousOn_setIntegral_of_compact_product (isCompact_Icc.prod isCompact_univ)
      isCompact_Icc measurableSet_Icc (Subset.refl _) hF (μ := volume)
  apply hi.congr
  intro z _
  dsimp only
  rw [intervalIntegral.integral_of_le hef, integral_Icc_eq_integral_Ioc]

/-- The later spatial integral and earlier time integral can be interchanged
for the actual earlier-set kernel mass. All integrability is proved from the
original positive-gap compact cylinder; no Fubini premise is assumed. -/
theorem kernel_earlier_window_integral_swap
    {g : ℝ → SmoothRiemannianMetric I M} {a b v e f : ℝ} {K : KernelFunction M}
    (hkernel : KernelSmoothOn (I := I) K a b) (hg : LocallySmoothOn g (Icc a b))
    (hae : a ≤ e) (hef : e ≤ f) (hfv : f < v) (hvb : v ≤ b)
    {A B : Set M} (hA : MeasurableSet A) :
    (∫ x in B, (∫ w in e..f, ∫ y in A, K x v y w ∂sliceVolume g w) ∂sliceVolume g v) =
      ∫ w in e..f, ∫ x in B, ∫ y in A, K x v y w ∂sliceVolume g w ∂sliceVolume g v := by
  let μ := sliceVolume g v
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g v)
  have hmass := continuousOn_kernel_earlier_set_mass hkernel hg hae hfv hvb hA
  have hF : ContinuousOn (fun z : ℝ × M => ∫ y in A, K z.2 v y z.1 ∂sliceVolume g z.1)
      (Icc e f ×ˢ univ) :=
    hmass.comp (f := fun z : ℝ × M => ((v, z.1), z.2))
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨⟨⟨le_rfl, le_rfl⟩, hz.1⟩, hz.2⟩)
  have hi := hF.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    (μ := volume.prod μ)
  have hi' : Integrable (fun z : ℝ × M => ∫ y in A, K z.2 v y z.1 ∂sliceVolume g z.1)
      ((volume.restrict (Icc e f)).prod (μ.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hi.mono_set (prod_mono le_rfl (subset_univ B))
  have he := integral_integral_swap
    (f := fun w x => ∫ y in A, K x v y w ∂sliceVolume g w) hi'
  simp_rw [intervalIntegral.integral_of_le hef, ← integral_Icc_eq_integral_Ioc]
  exact he.symm

end RicciFlow.Analysis.Heat.Evolving
