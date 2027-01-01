/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotential
import RicciFlow.Analysis.Heat.Evolving.NormalExtendedActionIntegral

/-!
# Compact-input integrals commute with the actual heat potential

The applied parametrix action is continuous through its identity diagonal.
This gives actual compact product integrability before exchanging the input
and time integrals; no singular pointwise kernel bound is integrated in time.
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

/-- The actual heat potential commutes with a continuous weighted compact
input integral. Integrability of the resulting scalar potential in its input
parameter is proved from the original continuous applied integrand. -/
theorem NormalParametrixAtlas.heatPotential_integral
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {t : ℝ} (ht : t ∈ Icc a z)
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [IsFiniteMeasure μ] (f : ℝ → P → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ∀ y, ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) (f r y))
    (hc : Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores 0
      (f w.1.val w.2) (hf w.1.val w.1.property w.2)))
    (hfc : ∀ r ∈ Icc a z, Continuous (Function.uncurry (f r)))
    (φ : P → ℝ) (hφ : Continuous φ) (x : M) :
    Integrable (fun y => φ y * d.heatPotential b g Q N a t (fun r => f r y) x) μ ∧
    d.heatPotential b g Q N a t (fun r v => ∫ y, φ y * f r y v ∂μ) x =
      ∫ y, φ y * d.heatPotential b g Q N a t (fun r => f r y) x ∂μ := by
  let A : Icc a t × P → M → ℝ := fun w =>
    d.extendedAction b g Q N w.1.val t (f w.1.val w.2)
  have hrK (r : Icc a t) : r.val ∈ Icc a z := ⟨r.property.1, r.property.2.trans ht.2⟩
  have hA : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) (A w) := fun w =>
    d.contMDiff_extendedAction b g Q hJ N 0 (f w.1.val w.2)
      (hf w.1.val (hrK w.1) w.2) (hKJ ht) w.1.property.2
  have hcA : Continuous (fun w => finiteChartJetObservation d.cores 0 (A w) (hA w)) := by
    have hh := d.continuousOn_extendedOperatorChartJet_family b g hJ₀ hg Q hJ hJJ₀ N 0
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
    exact (d.observation_extendedAction b g Q hJ N 0 (f w.1.val w.2)
      (hf w.1.val (hrK w.1) w.2) (hKJ ht) w.1.property.2 (hA w)).symm
  have hcG : Continuous (fun w : Icc a t × P => A w x) :=
    continuous_apply_of_finiteChartObservation d.cores d.cover 0 A hA hcA x
  have he (y : P) : (∫ r : Icc a t, A (r, y) x) =
      d.heatPotential b g Q N a t (fun r => f r y) x := by
    rw [integral_subtype measurableSet_Icc
      (fun r => d.extendedAction b g Q N r t (f r y) x), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1]
    exact d.intervalIntegral_extendedAction b g Q N a t (fun r => f r y) x
  have hcV : Continuous (fun y => d.heatPotential b g Q N a t (fun r => f r y) x) := by
    have hh : Continuous (fun y => ∫ r : Icc a t, A (r, y) x) := by
      apply continuousOn_univ.mp
      apply continuousOn_integral_of_compact_support (k := univ) isCompact_univ
      · exact (hcG.comp continuous_swap).continuousOn
      · intro p y _ hy
        exact (hy (mem_univ y)).elim
    exact hh.congr he
  refine ⟨integrableOn_univ.mp ((hφ.mul hcV).continuousOn.integrableOn_compact
    isCompact_univ), ?_⟩
  have hswap := integral_continuous_kernel_action_swap μ (volume : Measure (Icc a t))
    (fun _ => 1) (fun w : Icc a t × P => A w x) φ continuous_const hcG hφ
  simp only [one_mul] at hswap
  have hleft : (∫ r : Icc a t, ∫ y, φ y * A (r, y) x ∂μ) =
      d.heatPotential b g Q N a t (fun r v => ∫ y, φ y * f r y v ∂μ) x := by
    calc
      _ = ∫ r : Icc a t, d.extendedAction b g Q N r.val t
          (fun v => ∫ y, φ y * f r.val y v ∂μ) x := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro r
        exact (d.extendedAction_integral b g Q N (hKJ ht) r.property.2 μ (f r.val) φ
          (hfc r.val (hrK r)) hφ x).symm
      _ = _ := by
        rw [integral_subtype measurableSet_Icc
          (fun r => d.extendedAction b g Q N r t (fun v => ∫ y, φ y * f r y v ∂μ) x),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
        exact d.intervalIntegral_extendedAction b g Q N a t
          (fun r v => ∫ y, φ y * f r y v ∂μ) x
  rw [hleft] at hswap
  simpa only [he] using hswap

end HeatParametrix
