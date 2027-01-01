/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotential
import RicciFlow.Analysis.Manifold.ChartJetParametricIntegral

/-!
# Actual parameter continuity of finite-smooth heat potentials

The input parameter is an arbitrary topological space. Continuous actual
Cm forcing observations yield continuous actual Cm potential observations,
without differentiating that parameter or extending the time interval.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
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

private instance (a b : ℝ) : IsFiniteMeasure (volume : Measure (Icc a b)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

/-- An arbitrary continuously observed parameter family of actual Cm
forcing gives a continuous family of actual Cm heat potentials at every
fixed later time, retaining the original closed time interval. -/
theorem NormalParametrixAtlas.heatPotential_parameter_observations
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {t : ℝ} (ht : t ∈ Icc a z)
    {P : Type*} [TopologicalSpace P] (f : ℝ → P → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ∀ y, ContMDiff I 𝓘(ℝ, ℝ) m (f r y))
    (hc : Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores m
      (f w.1.val w.2) (hf w.1.val w.1.property w.2))) :
    ∃ hV : ∀ y, ContMDiff I 𝓘(ℝ, ℝ) m (d.heatPotential b g Q N a t (fun r => f r y)),
      Continuous (fun y => finiteChartJetObservation d.cores m
        (d.heatPotential b g Q N a t (fun r => f r y)) (hV y)) := by
  let A : Icc a t × P → M → ℝ := fun w =>
    d.extendedAction b g Q N w.1.val t (f w.1.val w.2)
  have hrK (r : Icc a t) : r.val ∈ Icc a z := ⟨r.property.1, r.property.2.trans ht.2⟩
  have hA : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) m (A w) := fun w =>
    d.contMDiff_extendedAction b g Q hJ N m (f w.1.val w.2)
      (hf w.1.val (hrK w.1) w.2) (hKJ ht) w.1.property.2
  have hcA : Continuous (fun w => finiteChartJetObservation d.cores m (A w) (hA w)) := by
    have hh := d.continuousOn_extendedOperatorChartJet_family b g hJ₀ hg Q hJ hJJ₀ N m
      isCompact_Icc hKJ univ (fun w : Icc a z × P => f w.1.val w.2)
      (fun w => hf w.1.val w.1.property w.2) hc.continuousOn
    let k : Icc a t × P → (ℝ × ℝ) × (Icc a z × P) := fun w =>
      ((w.1.val, t), (⟨w.1.val, hrK w.1⟩, w.2))
    have hk : Continuous k :=
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk
        (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
    have hh' := hh.comp_continuous hk (fun w =>
      ⟨⟨hrK w.1, ht, w.1.property.2⟩, mem_univ _⟩)
    apply hh'.congr
    intro w
    exact (d.observation_extendedAction b g Q hJ N m (f w.1.val w.2)
      (hf w.1.val (hrK w.1) w.2) (hKJ ht) w.1.property.2 (hA w)).symm
  obtain ⟨_, _, hV, hcV, _⟩ := finiteChartJetObservation_parametric_integral d.cores d.cover m
    (volume : Measure (Icc a t)) (fun y r => A (r, y)) (fun y r => hA (r, y))
    (hcA.comp continuous_swap)
  have he (y : P) : (fun x => ∫ r : Icc a t, A (r, y) x) =
      d.heatPotential b g Q N a t (fun r => f r y) := by
    funext x
    rw [integral_subtype measurableSet_Icc
      (fun r => d.extendedAction b g Q N r t (f r y) x), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1]
    exact d.intervalIntegral_extendedAction b g Q N a t (fun r => f r y) x
  have hV' (y : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.heatPotential b g Q N a t (fun r => f r y)) := he y ▸ hV y
  refine ⟨hV', hcV.congr ?_⟩
  intro y
  exact finiteChartJetObservation_congr d.cores m (hV y) (hV' y) (he y)

end HeatParametrix
