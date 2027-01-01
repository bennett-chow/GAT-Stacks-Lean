/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataRegularity
import RicciFlow.Analysis.IntegralKernel.ClosedParameterCompactSmoothing
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness

/-! # Actual compact-data evolution on closed coordinate domains -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact-data evolution is smooth on every convex regular closed
coordinate domain mapping into the original positive-time slab, including the
final time. The coordinate map and sample volume are the actual original ones. -/
theorem contDiffOn_compactDataEvolution_closed_pullback
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) {S : Set P} (hS : Convex ℝ S) (hD : UniqueDiffOn ℝ S)
    (hreg : closure (interior S) = S) (q : P → ℝ × M)
    (hq : ContMDiffOn 𝓘(ℝ, P) (𝓘(ℝ, ℝ).prod I) ∞ q S)
    (hqs : MapsTo q S (Ioc s b ×ˢ univ))
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContDiffOn ℝ ∞ (fun p => compactDataEvolution g K s f (q p).1 (q p).2) S := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  have hk : ContMDiffOn ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : P × M => K (q p.1).2 (q p.1).1 p.2 s) (S ×ˢ univ) := by
    apply hK.comp ((hq.comp contMDiffOn_fst (fun _ hp => hp.1)).prodMk
      ((contMDiffOn_const (c := s)).prodMk contMDiffOn_snd))
    intro p hp
    exact ⟨has, (hqs hp.1).1.1, (hqs hp.1).1.2⟩
  have hh := hk.integral_smul_compact_support_closed hS hD hreg
    (riemannianVolumeMeasure I M (g s)) _ f hf hc
  apply hh.congr
  intro p hp
  simp only [compactDataEvolution, ite_eq_right (hqs hp).1.1.ne', smul_eq_mul, mul_comm]

/-- The actual compact-data evolution is smooth in every original Euclidean
chart on a closed positive-time slab, including its final time. -/
theorem contDiffOn_compactDataEvolution_chart [I.Boundaryless]
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) {c d : ℝ} (hsc : s < c) (hcd : c < d) (hdb : d ≤ b)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (p : M) :
    ContDiffOn ℝ ∞ (Function.uncurry
      (DifferentialGeometry.Analysis.Schauder.parabolicEuclideanChartRepresentation I p
        (compactDataEvolution g K s f)))
      (Icc c d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  let Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let U := (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target
  let q : ℝ × Ec → ℝ × M :=
    fun z => (z.1, (extChartAt I p).symm ((toEuclidean (E := E)).symm z.2))
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage
    (toEuclidean (E := E)).symm.continuous
  have hq : ContMDiffOn 𝓘(ℝ, ℝ × Ec) (𝓘(ℝ, ℝ).prod I) ∞ q (Icc c d ×ˢ U) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm p).comp
      ((toEuclidean (E := E)).symm.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_snd)
      (fun _ hz => hz.2))
  have hk : ContMDiffOn ((𝓘(ℝ, ℝ × Ec)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × Ec) × M => K (q z.1).2 (q z.1).1 z.2 s)
      ((Icc c d ×ˢ U) ×ˢ univ) := by
    apply hK.comp ((hq.comp contMDiffOn_fst (fun _ hz => hz.1)).prodMk
      ((contMDiffOn_const (c := s)).prodMk contMDiffOn_snd))
    intro z hz
    exact ⟨has, hsc.trans_le hz.1.1.1, hz.1.1.2.trans hdb⟩
  have hh := hk.integral_smul_compact_support_cylinder hcd hU
    (riemannianVolumeMeasure I M (g s)) _ f hf hc
  apply hh.congr
  intro z hz
  simp only [DifferentialGeometry.Analysis.Schauder.parabolicEuclideanChartRepresentation,
    Function.uncurry, compactDataEvolution, ite_eq_right (hsc.trans_le hz.1.1).ne',
    q, smul_eq_mul, mul_comm]

end RicciFlow.Analysis.Heat.Evolving
