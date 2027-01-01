/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalContinuousDataInitial
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialIntegral

/-!
# Representation by the actual corrected kernel

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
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

/-- The actual original corrected kernel is integrable against continuous
data and represents precisely the constructed solution, with the original
earlier Riemannian measure. No equal-time kernel value is asserted. -/
theorem NormalParametrixAtlas.correctedKernel_represents_solution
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
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    Integrable (fun y => d.correctedKernel b q₀ g Q N a z s (t, y, x) * φ y)
      (riemannianVolumeMeasure (I := I) (M := M) (g s)) ∧
    d.continuousDataSolution b q₀ g Q N a z s t φ x =
      ∫ y, d.correctedKernel b q₀ g Q N a z s (t, y, x) * φ y
        ∂riemannianVolumeMeasure (I := I) (M := M) (g s) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g s)
  let f : ℝ → M → M → ℝ := fun r y v =>
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z (r, v) (s, y)
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) (N := N) (by simpa only [Nat.cast_zero] using hN) hKJ hJJ₀
  have hf : ∀ r ∈ Icc s z, ∀ y, ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) (f r y) :=
    fun r hr y => hF (⟨r, hsub hr⟩, (⟨s, hs⟩, y))
  have hc : Continuous (fun w : Icc s z × M => finiteChartJetObservation d.cores 0
      (f w.1.val w.2) (hf w.1.val w.1.property w.2)) :=
    hcF.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun w : Icc s z × M => hsub w.1.property)).prodMk
      ((continuous_const (y := (⟨s, hs⟩ : Icc a z))).prodMk continuous_snd))
  have hfc : ∀ r ∈ Icc s z, Continuous (Function.uncurry (f r)) := by
    intro r hr
    exact (d.continuousOn_residualResolvent b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀).comp_continuous
      ((continuous_const.prodMk continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst))
      (fun _ => ⟨⟨hsub hr, mem_univ _⟩, ⟨hs, mem_univ _⟩⟩)
  obtain ⟨hiV, hV⟩ := d.heatPotential_integral b g hJ₀ hJ hg Q N (hsub.trans hKJ) hJJ₀
    (show t ∈ Icc s z from ⟨hst.le, ht.2⟩) μ f hf hc hfc φ hφ x
  let P : M → ℝ := fun y => normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)
  have hcP : Continuous P := by
    have h := (contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base
      d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero).continuousOn
    exact h.comp_continuous (continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun y => ⟨hst, d.full_base _ (hKJ ht) y⟩)
  have hiP : Integrable (fun y => P y * φ y) μ :=
    integrableOn_univ.mp ((hcP.mul hφ).continuousOn.integrableOn_compact isCompact_univ)
  have hiV' : Integrable (fun y => d.heatPotential b g Q N s t (fun r => f r y) x * φ y) μ := by
    simpa only [mul_comm] using hiV
  have hiK : Integrable (fun y => d.correctedKernel b q₀ g Q N a z s (t, y, x) * φ y) μ := by
    convert hiP.add hiV' using 1
    funext y
    simp only [correctedKernel, add_mul, P, f, Pi.add_apply]
  refine ⟨hiK, ?_⟩
  change d.extendedAction b g Q N s t φ x +
    d.heatPotential b g Q N s t (fun r v => ∫ y, φ y * f r y v ∂μ) x = _
  rw [hV]
  simp only [correctedKernel, add_mul]
  rw [integral_add hiP hiV']
  simp only [extendedAction, ite_eq_right hst.ne, normalParametrixOperator]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => mul_comm _ _)

end HeatParametrix
