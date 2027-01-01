/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolventSpatial

/-!
# The actual correction applied to continuous initial data

Integrating the original correction in its earlier pole against the fixed
original slice volume produces a genuine finite-smooth forcing. Continuous
initial data require no spatial derivatives. Causality gives the zero initial
forcing and continuous actual spatial observations on the original closed slab.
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

/-- The original correction acting on continuous initial data, with the
original fixed earlier Riemannian volume. -/
def NormalParametrixAtlas.correctionAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (a z s t : ℝ) (φ : M → ℝ) (x : M) : ℝ :=
  ∫ y, φ y * normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
    (t, x) (s, y) ∂riemannianVolumeMeasure (I := I) (M := M) (g s)

omit [I.Boundaryless] in
/-- Causality gives the genuine zero forcing at and before the initial time. -/
theorem NormalParametrixAtlas.correctionAction_eq_zero_of_le
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (a z s t : ℝ) (φ : M → ℝ) (hts : t ≤ s) :
    d.correctionAction b q₀ g Q N a z s t φ = 0 := by
  funext x
  simp only [correctionAction, normalResidualResolvent_causal q₀ g Q d.coefficients
    d.domain d.radius N a z (t, x) (s, _) hts, mul_zero, integral_zero, Pi.zero_apply]

/-- Continuous original initial data give genuinely integrable correction
slices and continuous actual Cm forcing observations on the original slab.
No derivatives of the initial data are assumed. -/
theorem NormalParametrixAtlas.correctionAction_regular
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (φ : M → ℝ) (hφ : Continuous φ) :
    (∀ t ∈ Icc a z, ∀ x : M, Integrable
      (fun y => φ y * normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
        (t, x) (s, y)) (riemannianVolumeMeasure (I := I) (M := M) (g s))) ∧
    ∃ hA : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m
        (d.correctionAction b q₀ g Q N a z s t φ),
      Continuous (fun t : Icc a z => finiteChartJetObservation d.cores m
        (d.correctionAction b q₀ g Q N a z s t.val φ) (hA t.val t.property)) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  let f : Icc a z → M → M → ℝ := fun t y x => φ y *
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z (t.val, x) (s, y)
  have hf : ∀ t y, ContMDiff I 𝓘(ℝ, ℝ) m (f t y) :=
    fun t y => contMDiff_const.mul (hF (t, (⟨s, hs⟩, y)))
  have hc : Continuous (fun w : Icc a z × M =>
      finiteChartJetObservation d.cores m (f w.1 w.2) (hf w.1 w.2)) := by
    have h := (hφ.comp continuous_snd).smul
      (hcF.comp (continuous_fst.prodMk
        ((continuous_const (y := (⟨s, hs⟩ : Icc a z))).prodMk continuous_snd)))
    apply h.congr
    intro w
    exact (finiteChartJetObservation_const_mul d.cores m (φ w.2) _
      (hF (w.1, (⟨s, hs⟩, w.2)))).symm
  obtain ⟨hi, _, hA, hcA, _⟩ := finiteChartJetObservation_parametric_integral d.cores d.cover m
    (riemannianVolumeMeasure (I := I) (M := M) (g s)) f hf hc
  exact ⟨fun t ht x => hi ⟨t, ht⟩ x, fun t ht => hA ⟨t, ht⟩, hcA⟩

end HeatParametrix
