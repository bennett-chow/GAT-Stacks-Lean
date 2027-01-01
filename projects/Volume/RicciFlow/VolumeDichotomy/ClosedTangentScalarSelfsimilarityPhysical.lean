/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityJets
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityPullback
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass

/-! # The scalar Perelman bracket of the actual original closed kernels

Comparison metric and density jets give the scalar-bracket limit at each
physical slice point. The native source potential, its original dimension
normalization and the actual chosen comparison maps are retained.
-/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The original closed-row scalar brackets converge using actual kernel
densities and genuine comparison metric jets. Source smoothness and
positivity are produced from the closed flow, and the model dimension is
transported by the same local diffeomorphisms. -/
theorem actual_kernel_scalar_bracket_on_comparison
    {s : ℝ} (hs : s < 0) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (g : SmoothRiemannianMetric (𝓡 d) M) (e : ℕ → M → N)
    (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hg : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (σ i) s) (e i) (he i)) g g)
    (v : M → ℝ) (hv : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ v) (hp : ∀ z, 0 < v z)
    (x : M) (hj : MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) x).target
      (fun i => scalarOnE (I := 𝓡 d) x (P.sliceKernelDensity s (σ i) ∘ e i))
      (scalarOnE (I := 𝓡 d) x v)) :
    let K i := heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth
    let c := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-s))
    let f i := kernelPotential (P.metric (σ i)) (K i) s 0 (P.pole (σ i))
    Tendsto (fun i => perelmanDifferentialBracket (P.metric (σ i) s) (0-s)
        (f i) (e i x)) atTop
      (𝓝 (perelmanDifferentialBracket g (0-s) (fun y => -Real.log (v y) - c) x)) := by
  intro K c f
  let k i := P.sliceKernelDensity s (σ i)
  let m i := localPullMetric (P.metric (σ i) s) (e i) (he i)
  have depth := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (P.depth_tendsto.comp hσ.tendsto_atTop)
  have regular : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (k i) ∧
      (∀ y, 0 < k i y) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f i) := by
    filter_upwards [depth.eventually (eventually_gt_atTop (-s))] with i hi
    let q := -((P.depth (σ i) : ℝ) + 1)
    have hq : q ≤ s := by dsimp only [q]; change -s < (P.depth (σ i) : ℝ) at hi; linarith
    have hall := hq.trans hs.le
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (σ i))
      ordConnected_Icc (P.ricciFlow (σ i)).locallySmooth q (left_mem_Icc.mpr hall) 0
      (right_mem_Icc.mpr hall) hall
    exact ⟨(hK.smooth.contMDiff_spatial hq hs le_rfl).comp (contMDiff_const.prodMk contMDiff_id),
      hK.positive s 0 hq hs le_rfl (P.pole (σ i)),
      kernelPotential_contMDiff hK hq hs le_rfl (P.pole (σ i))⟩
  have h := closedTangent_scalar_bracket_tendsto_of_density_jets m g g hg x
    (fun i => k i ∘ e i) v (regular.mono fun i hi =>
      ⟨hi.1.comp (he i).contMDiff, fun y => hi.2.1 (e i y)⟩) hv hp hj c (0-s)
  apply h.congr'
  filter_upwards [regular] with i hi
  have hpot : (fun y => -Real.log ((k i ∘ e i) y) - c) = f i ∘ e i := rfl
  rw [hpot]
  exact perelmanDifferentialBracket_localPull_cross_model
    (P.metric (σ i) s) (e i) (he i) (0-s) (f i) hi.2.2 x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
