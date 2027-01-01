/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanConvergence
import RicciFlow.Analysis.Entropy.SlicePerelmanRegularity
import RicciFlow.Pseudolocality.Kernel.PotentialConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Smoothness
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothnessScalar

/-! # Actual Harnack convergence from coordinate geometry and positive densities -/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Compactness
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smooth positive densities and the same actual geometric coefficient
convergence give smooth convergence of the actual Harnack densities. All
potential and differential-operator convergence is derived here. -/
theorem mapCInfConvergence_slicePerelmanV_of_coordinate_geometry
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (g₀ : ℝ → SmoothRiemannianMetric I M)
    (u : ℕ → ℝ → M → ℝ) (u₀ : ℝ → M → ℝ) (p : M)
    {J : Set ℝ} (hJ : IsOpen J) (hJpos : ∀ t ∈ J, 0 < t)
    (hg : ∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g n z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hg₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g₀ z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hu : ∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u n)) (J ×ˢ univ))
    (hu₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u₀) (J ×ˢ univ))
    (hpos : ∀ n t, t ∈ J → ∀ x, 0 < u n t x)
    (hpos₀ : ∀ t ∈ J, ∀ x, 0 < u₀ t x)
    (hA : ∀ i j, MapCInfConvergenceOnCompacts (J ×ˢ (extChartAt I p).target)
      (fun n z => chartInvGramOnE (g n z.1) p i j z.2)
      (fun z => chartInvGramOnE (g₀ z.1) p i j z.2))
    (hΓ : ∀ i j k, MapCInfConvergenceOnCompacts (J ×ˢ (extChartAt I p).target)
      (fun n z => chartChristoffel (g n z.1) p i j k z.2)
      (fun z => chartChristoffel (g₀ z.1) p i j k z.2))
    (hR : MapCInfConvergenceOnCompacts (J ×ˢ (extChartAt I p).target)
      (fun n z => metricScalarAt (g n z.1) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (g₀ z.1) ((extChartAt I p).symm z.2)))
    (hconv : MapCInfConvergenceOnCompacts (J ×ˢ (extChartAt I p).target)
      (fun n z => scalarOnE (I := I) p (u n z.1) z.2)
      (fun z => scalarOnE (I := I) p (u₀ z.1) z.2)) :
    MapCInfConvergenceOnCompacts (J ×ˢ (extChartAt I p).target)
      (fun n z => slicePerelmanV (g n z.1) (u n z.1) z.1 ((extChartAt I p).symm z.2))
      (fun z => slicePerelmanV (g₀ z.1) (u₀ z.1) z.1 ((extChartAt I p).symm z.2)) := by
  let U := J ×ˢ (extChartAt I p).target
  have hU : IsOpen U := hJ.prod (isOpen_extChartAt_target (I := I) p)
  let f := fun n t => perelmanPotential (Module.finrank ℝ E) t (u n t)
  let f₀ := fun t => perelmanPotential (Module.finrank ℝ E) t (u₀ t)
  have hfjoint (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (f n)) (J ×ˢ univ) :=
    contMDiffOn_perelmanPotential (Module.finrank ℝ E) (hu n)
      (fun z hz => hJpos z.1 hz.1) (fun z hz => hpos n z.1 hz.1 z.2)
  have hf₀joint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f₀) (J ×ˢ univ) :=
    contMDiffOn_perelmanPotential (Module.finrank ℝ E) hu₀
      (fun z hz => hJpos z.1 hz.1) (fun z hz => hpos₀ z.1 hz.1 z.2)
  have hfs (n : ℕ) := scalarOnE_contDiffOn_prod p (hfjoint n)
  have hf₀s := scalarOnE_contDiffOn_prod p hf₀joint
  have hus (n : ℕ) := scalarOnE_contDiffOn_prod p (hu n)
  have hu₀s := scalarOnE_contDiffOn_prod p hu₀
  have hfconv : MapCInfConvergenceOnCompacts U
      (fun n z => scalarOnE (I := I) p (f n z.1) z.2)
      (fun z => scalarOnE (I := I) p (f₀ z.1) z.2) := by
    exact RicciFlow.Pseudolocality.Kernel.mapCInfConvergenceOnCompacts_perelmanPotential
      hU (Module.finrank ℝ E) Prod.fst contDiff_fst.contDiffOn
      (fun z hz => hJpos z.1 hz.1) _ _ hconv (Filter.Eventually.of_forall hus) hu₀s
      (fun z hz => hpos₀ z.1 hz.1 _)
  have hAs (n : ℕ) (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g n z.1) p i j z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartInvGramOnE_contDiffOn_of_contMDiffOn (g n) (hg n) p i j
  have hA₀s (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g₀ z.1) p i j z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartInvGramOnE_contDiffOn_of_contMDiffOn g₀ hg₀ p i j
  have hΓs (n : ℕ) (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartChristoffel (g n z.1) p i j k z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffelOnE_contDiffOn_of_contMDiffOn (g n) (hg n) hJ.uniqueDiffOn p i j k
  have hΓ₀s (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartChristoffel (g₀ z.1) p i j k z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffelOnE_contDiffOn_of_contMDiffOn g₀ hg₀ hJ.uniqueDiffOn p i j k
  have hLjoint (n : ℕ) := contMDiffOn_laplacian_of_joint_metric_within (g n) (hg n) (hfjoint n)
  have hL₀joint := contMDiffOn_laplacian_of_joint_metric_within g₀ hg₀ hf₀joint
  have hGjoint (n : ℕ) := contMDiffOn_gradient_energy_of_joint_metric_within (g n) (hg n)
    (hfjoint n)
  have hG₀joint := contMDiffOn_gradient_energy_of_joint_metric_within g₀ hg₀ hf₀joint
  have hLc := mapCInfConvergence_joint_laplacian g g₀ f f₀ p hU (fun z hz => hz.2)
    hA hAs hA₀s hfconv hfs hf₀s hΓ hΓs hΓ₀s
    (fun n z hz => (hfjoint n).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hz.1, mem_univ x⟩))
    (fun z hz => hf₀joint.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hz.1, mem_univ x⟩))
  have hGc := mapCInfConvergence_joint_gradient_energy g g₀ f f₀ p hU (fun z hz => hz.2)
    hA hAs hA₀s hfconv hfs hf₀s
  have hLs (n : ℕ) := scalarOnE_contDiffOn_prod (I := I) (P := ℝ) p
    (f := fun t x => laplacian (LeviCivita (g n t)) (g n t) (f n t) x) (hLjoint n)
  have hL₀s := scalarOnE_contDiffOn_prod (I := I) (P := ℝ) p
    (f := fun t x => laplacian (LeviCivita (g₀ t)) (g₀ t) (f₀ t) x) hL₀joint
  have hGs (n : ℕ) := scalarOnE_contDiffOn_prod (I := I) (P := ℝ) p
    (f := fun t x => (g n t).inner x (gradientFun (g n t) (f n t) x)
      (gradientFun (g n t) (f n t) x)) (hGjoint n)
  have hG₀s := scalarOnE_contDiffOn_prod (I := I) (P := ℝ) p
    (f := fun t x => (g₀ t).inner x (gradientFun (g₀ t) (f₀ t) x)
      (gradientFun (g₀ t) (f₀ t) x)) hG₀joint
  have hRs (n : ℕ) := scalarOnE_contDiffOn_prod (I := I) p
    (f := fun t x => metricScalarAt (g n t) x)
    (contMDiffOn_scalar_of_joint_metric (g n) (hg n))
  have hR₀s := scalarOnE_contDiffOn_prod (I := I) p
    (f := fun t x => metricScalarAt (g₀ t) x) (contMDiffOn_scalar_of_joint_metric g₀ hg₀)
  exact mapCInfConvergence_slicePerelmanV_of_operators g g₀ u u₀ p hU hconv hus hu₀s
    hfconv hfs hf₀s hLc hLs hL₀s hGc hGs hG₀s hR hRs hR₀s

end RicciFlow.Analysis.Entropy
