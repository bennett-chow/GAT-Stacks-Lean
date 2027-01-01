/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatArbitraryCoordinate
import RicciFlow.VolumeDichotomy.RegularityCompactCoordinateSmooth
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassOriginal
import RicciFlow.VolumeDichotomy.MinimalConjugatePastCompact
import RicciFlow.VolumeDichotomy.ClosedRegularityProposition22

/-! # Uniform closed-source regularity for the originally chosen strict-past kernels -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The model's strict-past kernels admit the compact spacetime approximations
required for every admissible heat coordinate, using local parabolic regularity. -/
theorem CandidateCanonicalLimitWitness.compact_heat_approximation_of_parabolic_interior
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (κ : M → Kernel ℝ M) (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (hinterior : SmoothParabolicInteriorRegularityStatement (M := M) (modelHaar (E := E))) :
    HasCompactHeatCoordinateApproximation hn (fun x t => κ x t) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; decide⟩
  let κ' := fun x => pastDiracKernel (κ x) x
  let : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  have hcut := hasCompactHeatCoordinateApproximation_of_joint_smooth hn W.source.dimension κ' (by
    intro p ε r Y hY a b _ hband
    exact ⟨Ioo (-ε⁻¹) (-ε), isOpen_Ioo, hband,
      SingleHeatCoordinateTest.interior_contMDiff_of_parabolic_regularity
        (modelHaar (E := E)) hinterior κ' (hmin.pastDiracKernel κ) p hY⟩)
  exact hcut.congr_past fun x _ ht => pastDiracKernel_apply_of_neg (κ x) x ht

/-- One tolerance is selected for the model before its center, scale and
test. The conclusion controls the entire two-sided admissible cylinder. -/
theorem CandidateCanonicalLimitWitness.liWangRegularity_of_split_static_and_parabolic_interior
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (κ : M → Kernel ℝ M) (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hinterior : SmoothParabolicInteriorRegularityStatement (M := M) (modelHaar (E := E))) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε := by
  let κ' := fun x => pastDiracKernel (κ x) x
  let : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  have hcut := W.compact_heat_approximation_of_parabolic_interior κ hmin hinterior
  have heq (x : M) (t : ℝ) (ht : t < 0) : κ' x t = κ x t := pastDiracKernel_apply_of_neg (κ x) x ht
  obtain ⟨ε,hε,hε1,hr⟩ := W.liWangRegularity_of_compact_heat_coordinate_approximation h17
    (pengLu_conjugate_kernel_compactness E M N) (fun x t => κ' x t)
    (fun _ _ => inferInstance) (hmin.pastDiracKernel κ)
    (hcut.congr_past (fun x t ht => (heq x t ht).symm))
  exact ⟨ε,hε,hε1,hr.congr_past heq⟩

end RicciFlow.VolumeDichotomy
