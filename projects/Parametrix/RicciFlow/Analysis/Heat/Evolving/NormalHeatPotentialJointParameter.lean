/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotential
import RicciFlow.Analysis.Manifold.ChartJetParametricIntegral
import RicciFlow.Analysis.Manifold.ChartJetAlgebra

/-!
# Joint time and parameter continuity of actual finite-smooth potentials

The input parameter is an arbitrary topological space. Continuous actual
Cm forcing observations yield continuous actual Cm potential observations,
jointly with the upper time endpoint, including the original initial time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration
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

/-- Arbitrary continuously observed forcing parameters give actual finite
spatial heat potentials whose observations are jointly continuous with the
upper time endpoint, including both original closed endpoints. -/
theorem NormalParametrixAtlas.heatPotential_joint_parameter_observations
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {P : Type*} [TopologicalSpace P] (f : ℝ → P → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ∀ y, ContMDiff I 𝓘(ℝ, ℝ) m (f r y))
    (hc : Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores m
      (f w.1.val w.2) (hf w.1.val w.1.property w.2))) :
    ∃ hV : ∀ w : Icc a z × P,
        ContMDiff I 𝓘(ℝ, ℝ) m (d.heatPotential b g Q N a w.1.val (fun r => f r w.2)),
      Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores m
        (d.heatPotential b g Q N a w.1.val (fun r => f r w.2)) (hV w)) := by
  let Z := Icc a z × P
  let R := Icc (0 : ℝ) 1
  let τ (w : Z) (r : R) := (w.1.val - a) * r.val + a
  have hτ (w : Z) (r : R) : τ w r ∈ Icc a w.1.val := by
    dsimp only [τ]
    constructor <;> nlinarith [w.1.property.1, r.property.1, r.property.2]
  have hτK (w : Z) (r : R) : τ w r ∈ Icc a z :=
    ⟨(hτ w r).1, (hτ w r).2.trans w.1.property.2⟩
  let A : Z → R → M → ℝ := fun w r =>
    d.extendedAction b g Q N (τ w r) w.1.val (f (τ w r) w.2)
  have hA (w : Z) (r : R) : ContMDiff I 𝓘(ℝ, ℝ) m (A w r) :=
    d.contMDiff_extendedAction b g Q hJ N m (f (τ w r) w.2)
      (hf (τ w r) (hτK w r) w.2) (hKJ w.1.property) (hτ w r).2
  have hcA : Continuous (fun w : Z × R =>
      finiteChartJetObservation d.cores m (A w.1 w.2) (hA w.1 w.2)) := by
    have hh := d.continuousOn_extendedOperatorChartJet_family b g hJ₀ hg Q hJ hJJ₀ N m
      isCompact_Icc hKJ univ (fun w : Icc a z × P => f w.1.val w.2)
      (fun w => hf w.1.val w.1.property w.2) hc.continuousOn
    have hτc : Continuous (fun w : Z × R => τ w.1 w.2) :=
      (((continuous_subtype_val.comp continuous_fst.fst).sub continuous_const).mul
        (continuous_subtype_val.comp continuous_snd)).add continuous_const
    let k : Z × R → (ℝ × ℝ) × (Icc a z × P) := fun w =>
      ((τ w.1 w.2, w.1.1.val), (⟨τ w.1 w.2, hτK w.1 w.2⟩, w.1.2))
    have hk : Continuous k :=
      (hτc.prodMk (continuous_subtype_val.comp continuous_fst.fst)).prodMk
        ((hτc.subtype_mk _).prodMk continuous_fst.snd)
    have hh' := hh.comp_continuous (f := k) hk (fun w =>
      ⟨⟨hτK w.1 w.2, w.1.1.property, (hτ w.1 w.2).2⟩, mem_univ _⟩)
    apply hh'.congr
    intro w
    exact (d.observation_extendedAction b g Q hJ N m (f (τ w.1 w.2) w.1.2)
      (hf (τ w.1 w.2) (hτK w.1 w.2) w.1.2) (hKJ w.1.1.property)
      (hτ w.1 w.2).2 (hA w.1 w.2)).symm
  obtain ⟨_, _, hV, hcV, _⟩ := finiteChartJetObservation_parametric_integral d.cores d.cover m
    (volume : Measure R) A hA hcA
  let V (w : Z) (x : M) := (w.1.val - a) * ∫ r : R, A w r x
  have hVs (w : Z) : ContMDiff I 𝓘(ℝ, ℝ) m (V w) := contMDiff_const.mul (hV w)
  have hcVs : Continuous (fun w : Z => finiteChartJetObservation d.cores m (V w) (hVs w)) := by
    have hh := ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_const (y := a))).smul hcV
    apply hh.congr
    intro w
    exact (finiteChartJetObservation_const_mul d.cores m (w.1.val - a)
      (fun x => ∫ r : R, A w r x) (hV w)).symm
  have he (w : Z) : V w = d.heatPotential b g Q N a w.1.val (fun r => f r w.2) := by
    funext x
    have hh := intervalIntegral_eq_unit_average
      (fun r => d.extendedAction b g Q N r w.1.val (f r w.2) x) a w.1.val
    rw [d.intervalIntegral_extendedAction b g Q N a w.1.val (fun r => f r w.2) x] at hh
    exact hh.symm
  have hV' (w : Z) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.heatPotential b g Q N a w.1.val (fun r => f r w.2)) := he w ▸ hVs w
  exact ⟨hV', hcVs.congr (fun w =>
    finiteChartJetObservation_congr d.cores m (hVs w) (hV' w) (he w))⟩

/-- Both actual integration endpoints may vary continuously with the original
forcing parameter. No differentiability of that parameter is required. -/
theorem NormalParametrixAtlas.heatPotential_variable_endpoints_observations
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {P : Type*} [TopologicalSpace P] (f : ℝ → P → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ∀ y, ContMDiff I 𝓘(ℝ, ℝ) m (f r y))
    (hc : Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores m
      (f w.1.val w.2) (hf w.1.val w.1.property w.2)))
    (lo hi : P → ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hloK : ∀ p, lo p ∈ Icc a z) (hhiK : ∀ p, hi p ∈ Icc a z)
    (hle : ∀ p, lo p ≤ hi p) :
    ∃ hV : ∀ p : P,
        ContMDiff I 𝓘(ℝ, ℝ) m (d.heatPotential b g Q N (lo p) (hi p) (fun r => f r p)),
      Continuous (fun p : P => finiteChartJetObservation d.cores m
        (d.heatPotential b g Q N (lo p) (hi p) (fun r => f r p)) (hV p)) := by
  let R := Icc (0 : ℝ) 1
  let τ (p : P) (r : R) := (hi p - lo p) * r.val + lo p
  have hτ (p : P) (r : R) : τ p r ∈ Icc (lo p) (hi p) := by
    dsimp only [τ]
    constructor <;> nlinarith [hle p, r.property.1, r.property.2]
  have hτK (p : P) (r : R) : τ p r ∈ Icc a z :=
    ⟨(hloK p).1.trans (hτ p r).1, (hτ p r).2.trans (hhiK p).2⟩
  let A : P → R → M → ℝ := fun p r =>
    d.extendedAction b g Q N (τ p r) (hi p) (f (τ p r) p)
  have hA (p : P) (r : R) : ContMDiff I 𝓘(ℝ, ℝ) m (A p r) :=
    d.contMDiff_extendedAction b g Q hJ N m (f (τ p r) p)
      (hf (τ p r) (hτK p r) p) (hKJ (hhiK p)) (hτ p r).2
  have hcA : Continuous (fun w : P × R =>
      finiteChartJetObservation d.cores m (A w.1 w.2) (hA w.1 w.2)) := by
    have hh := d.continuousOn_extendedOperatorChartJet_family b g hJ₀ hg Q hJ hJJ₀ N m
      isCompact_Icc hKJ univ (fun w : Icc a z × P => f w.1.val w.2)
      (fun w => hf w.1.val w.1.property w.2) hc.continuousOn
    have hτc : Continuous (fun w : P × R => τ w.1 w.2) :=
      (((hhi.comp continuous_fst).sub (hlo.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).add (hlo.comp continuous_fst)
    let k : P × R → (ℝ × ℝ) × (Icc a z × P) := fun w =>
      ((τ w.1 w.2, hi w.1), (⟨τ w.1 w.2, hτK w.1 w.2⟩, w.1))
    have hk : Continuous k :=
      (hτc.prodMk (hhi.comp continuous_fst)).prodMk
        ((hτc.subtype_mk _).prodMk continuous_fst)
    have hh' := hh.comp_continuous (f := k) hk (fun w =>
      ⟨⟨hτK w.1 w.2, hhiK w.1, (hτ w.1 w.2).2⟩, mem_univ _⟩)
    apply hh'.congr
    intro w
    exact (d.observation_extendedAction b g Q hJ N m (f (τ w.1 w.2) w.1)
      (hf (τ w.1 w.2) (hτK w.1 w.2) w.1) (hKJ (hhiK w.1))
      (hτ w.1 w.2).2 (hA w.1 w.2)).symm
  obtain ⟨_, _, hV, hcV, _⟩ := finiteChartJetObservation_parametric_integral d.cores d.cover m
    (volume : Measure R) A hA hcA
  let V (p : P) (x : M) := (hi p - lo p) * ∫ r : R, A p r x
  have hVs (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m (V p) := contMDiff_const.mul (hV p)
  have hcVs : Continuous (fun p : P => finiteChartJetObservation d.cores m (V p) (hVs p)) := by
    apply ((hhi.sub hlo).smul hcV).congr
    intro p
    exact (finiteChartJetObservation_const_mul d.cores m (hi p - lo p)
      (fun x => ∫ r : R, A p r x) (hV p)).symm
  have he (p : P) : V p = d.heatPotential b g Q N (lo p) (hi p) (fun r => f r p) := by
    funext x
    have hh := intervalIntegral_eq_unit_average
      (fun r => d.extendedAction b g Q N r (hi p) (f r p) x) (lo p) (hi p)
    rw [d.intervalIntegral_extendedAction b g Q N (lo p) (hi p) (fun r => f r p) x] at hh
    exact hh.symm
  have hV' (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.heatPotential b g Q N (lo p) (hi p) (fun r => f r p)) := he p ▸ hVs p
  exact ⟨hV', hcVs.congr (fun p =>
    finiteChartJetObservation_congr d.cores m (hVs p) (hV' p) (he p))⟩

end HeatParametrix
