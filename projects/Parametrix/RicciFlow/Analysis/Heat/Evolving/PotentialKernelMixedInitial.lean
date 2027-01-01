/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelInitialJets
import RicciFlow.Analysis.Parabolic.PotentialExtension
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
import DifferentialGeometry.Analysis.Calculus.TimeJet.EndpointJets
import DifferentialGeometry.Analysis.Calculus.TimeJet.SliceSwap

/-!
# Genuine mixed initial jets and their differentiated equations

Actual spatial chart jets and all of their within-time derivatives are
jointly smooth through both original faces. Their genuine equations are
obtained by differentiating the original canonical potential equation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Parabolic DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual generator for smooth initial data is genuinely jointly
smooth on the original closed slab under the local coefficient hypotheses. -/
theorem IsEvolvingPotentialKernel.smooth_generator_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b)
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => laplacianSubPotential (g p.1) (Q p.1)
        (kernelEvolution g K s φ p.1) p.2) (Icc s b ×ˢ univ) := by
  have hsub : Icc s b ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc hs.1 le_rfl) Subset.rfl
  have hgs := (show RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b)
    from hg).contMDiffOn.mono hsub
  have hu := hK.smoothInitial s hs φ hφ
  have hl := contMDiffOn_laplacian_of_joint_metric_within_normed g hgs hu
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  have hQc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (Icc s b ×ˢ univ) := by
    apply hQext.contMDiffOn.congr
    intro p hp
    exact (congrFun (heQ (hsub hp).1) p.2).symm
  exact hl.sub (hQc.mul hu)

/-- Every actual spatial-then-time jet of the original kernel evolution is
jointly smooth on the entire preferred-chart cylinder, including both faces. -/
theorem IsEvolvingPotentialKernel.mixed_initial_jets_contDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (center : M) (k n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => iteratedDerivWithin n
      (fun r => iteratedFDeriv ℝ k
        (kernelEvolution g K s φ r ∘ (extChartAt I center).symm) p.2) (Icc s b) p.1)
      (Icc s b ×ˢ (extChartAt I center).target) := by
  have hu := scalarOnE_contDiffOn_prod center (hK.smoothInitial s hs φ hφ)
  exact mixed_endpoint_jets_contDiffOn (uniqueDiffOn_Icc hs.2)
    (isOpen_extChartAt_target center) hu k n

/-- All actual mixed spatial and time jets satisfy the differentiated
canonical equation as genuine one-sided derivatives on the closed slab. -/
theorem IsEvolvingPotentialKernel.mixed_spatial_time_equation
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b)
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (center : M) (k n : ℕ) (t : ℝ) (ht : t ∈ Icc s b) (v : E)
    (hv : v ∈ (extChartAt I center).target) :
    HasDerivWithinAt (iteratedDerivWithin n
      (fun r => iteratedFDeriv ℝ k
        (kernelEvolution g K s φ r ∘ (extChartAt I center).symm) v) (Icc s b))
      (iteratedDerivWithin n (fun r => iteratedFDeriv ℝ k
        (laplacianSubPotential (g r) (Q r) (kernelEvolution g K s φ r) ∘
          (extChartAt I center).symm) v) (Icc s b) t) (Icc s b) t := by
  let U := fun r => kernelEvolution g K s φ r ∘ (extChartAt I center).symm
  let A := fun r => laplacianSubPotential (g r) (Q r) (kernelEvolution g K s φ r) ∘
    (extChartAt I center).symm
  have hU : ContDiffOn ℝ ∞ (Function.uncurry U)
      (Icc s b ×ˢ (extChartAt I center).target) :=
    scalarOnE_contDiffOn_prod center (hK.smoothInitial s hs φ hφ)
  have hA : ContDiffOn ℝ ∞ (Function.uncurry A)
      (Icc s b ×ˢ (extChartAt I center).target) :=
    scalarOnE_contDiffOn_prod (I := I)
      (f := fun r => laplacianSubPotential (g r) (Q r) (kernelEvolution g K s φ r)) center
      (hK.smooth_generator_contMDiffOn hg hQ s hs φ hφ)
  have hUs (r : ℝ) (hr : r ∈ Icc s b) :
      ContDiffOn ℝ ∞ (U r) (extChartAt I center).target :=
    hU.comp (f := fun x : E => (r, x)) (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hx => ⟨hr, hx⟩)
  have hAs (r : ℝ) (hr : r ∈ Icc s b) :
      ContDiffOn ℝ ∞ (A r) (extChartAt I center).target :=
    hA.comp (f := fun x : E => (r, x)) (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hx => ⟨hr, hx⟩)
  have hd (r : ℝ) (hr : r ∈ Icc s b) :
      HasDerivWithinAt (fun q => iteratedFDeriv ℝ k (U q) v)
        (iteratedFDeriv ℝ k (A r) v) (Icc s b) r :=
    hasDerivWithin_iterF (G := U) (R := A) (isOpen_extChartAt_target center) k hUs hAs
      (fun q hq x _ => hK.smooth_evolution_hasDerivWithinAt hg
        (PotentialLocallySmoothOn.continuousOn hQ) s hs φ hφ q hq
          ((extChartAt I center).symm x))
      (fun j _ => (spatial_iteratedFDeriv_contDiffOn
        (isOpen_extChartAt_target center) hA j).continuousOn) hr hv
  have he : EqOn (derivWithin (fun q => iteratedFDeriv ℝ k (U q) v) (Icc s b))
      (fun q => iteratedFDeriv ℝ k (A q) v) (Icc s b) :=
    fun r hr => (hd r hr).derivWithin ((uniqueDiffOn_Icc hs.2) r hr)
  have huc : ContDiffOn ℝ ∞ (fun r => iteratedFDeriv ℝ k (U r) v) (Icc s b) :=
    (spatial_iteratedFDeriv_contDiffOn (isOpen_extChartAt_target center) hU k).comp
      (f := fun r : ℝ => (r, v))
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr, hv⟩)
  have hd' := (huc.differentiableOn_iteratedDerivWithin
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) (uniqueDiffOn_Icc hs.2) t ht).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ, iteratedDerivWithin_succ',
    iteratedDerivWithin_congr he ht] at hd'
  exact hd'

end RicciFlow.Analysis.Heat.Evolving
