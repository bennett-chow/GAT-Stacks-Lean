/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalKernelCanonicity

/-!
# Exact earlier mass for the actual kernel with constant potential

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace HeatParametrix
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

/-- The exact earlier mass with a spatially and temporally constant
potential is exp(-c(t-s)), for the actual changing metric and original earlier
volume. In particular zero potential has mass exactly one. -/
theorem NormalParametrixAtlas.correctedKernel_mass_constant_potential
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (c : ℝ)
    (d : NormalParametrixAtlas b g (fun _ _ => c) J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t) (x : M) :
    (∫ y, d.correctedKernel b q₀ g (fun _ _ => c) N a z s (t, y, x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) = Real.exp (-c * (t - s)) := by
  let u : ℝ → M → ℝ := fun r _ => Real.exp (-c * (r - s))
  have hu : IsPotentialHeatSolution g (fun _ _ => c) s z (fun _ => 1) u := by
    refine ⟨?_, fun _ _ => contMDiff_const, ?_, ?_⟩
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.sub continuous_const)))).continuousOn
    · intro r _ y
      have hd := (((hasDerivAt_id r).sub_const s).const_mul (-c)).exp
      have he := congrFun (laplacianSubPotential_const (g r) (fun _ => c)
        (Real.exp (-c * (r - s)))) y
      apply hd.congr_deriv
      rw [he]
      simp only [id_eq, mul_one]
      ring
    · intro y
      simp only [u, sub_self, mul_zero, Real.exp_zero]
  have he := d.continuousDataSolution_unique b q₀ g hJ₀ hJ hg (fun _ _ => c) contMDiffOn_const
    hN hKJ hJJ₀ hs (hst.trans_le ht.2) (fun _ => 1) continuous_const u hu
    t ⟨hst.le, ht.2⟩ x
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  have hrep := (d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg (fun _ _ => c)
    contMDiffOn_const hN₀ hKJ hJJ₀ hs ht hst (fun _ => 1) continuous_const x).2
  simp only [mul_one] at hrep
  exact hrep.symm.trans he.symm

end HeatParametrix
