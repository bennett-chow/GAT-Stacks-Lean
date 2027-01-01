/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.NormalKernelDiagonal
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialJointParameter
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Analysis.Manifold.ChartJetManifoldParameter
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity

/-!
# Continuity of the actual kernel correction through coincident times

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.VolumeDichotomy
open HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The genuine Volterra correction remains jointly continuous through its zero-time
interval, including both physical spatial poles. No kernel boundary law is assumed. -/
theorem regularTrajectory_kernel_correction_continuous
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    (T : ℝ) (hT : T ∈ Icc a z) :
    Continuous (fun w : (Icc a T × M) × M =>
      d.heatPotential b g Q N w.1.1.val T (fun r x =>
        normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
          (r, x) (w.1.1.val, w.1.2)) w.2) := by
  let P := Icc a T × M
  let f : ℝ → P → M → ℝ := fun r w x =>
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
      (r, x) (w.1.val, w.2)
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) (by simpa only [Nat.cast_zero] using hN) hKJ hJJ₀
  have hsK (s : Icc a T) : s.val ∈ Icc a z :=
    ⟨s.property.1, s.property.2.trans hT.2⟩
  have hf : ∀ r ∈ Icc a z, ∀ w : P, ContMDiff I 𝓘(ℝ) (0 : ℕ) (f r w) :=
    fun r hr w => hF (⟨r, hr⟩, (⟨w.1.val, hsK w.1⟩, w.2))
  have hc : Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores 0
      (f w.1.val w.2) (hf w.1.val w.1.property w.2)) := by
    exact hcF.comp (continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_snd.fst).subtype_mk
        (fun w => hsK w.2.1)).prodMk
        continuous_snd.snd))
  obtain ⟨hV, hcV⟩ := d.heatPotential_variable_endpoints_observations b g hJ₀ hJ hg Q N 0
    hKJ hJJ₀ f hf hc (fun w : P => w.1.val) (fun _ : P => T)
    (continuous_subtype_val.comp continuous_fst) continuous_const
    (fun w => hsK w.1) (fun _ => hT) (fun w => w.1.property.2)
  exact continuous_uncurry_of_finiteChartObservation d.cores d.cover 0 _ hV hcV

end RicciFlow.VolumeDichotomy
