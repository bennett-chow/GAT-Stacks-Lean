/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CompactSupportSurvivors
import RicciFlow.Geometry.Flow.AveragedTrajectory

/-!
# Actual survivor source measure and Riemannian action

This is the explicit final-weighted initial measure whose pushforward is
the whole-trajectory plan. Evaluation at zero identifies their masses.
Its forward pushforwards inherit every-time domination, and its actual
real Riemannian action is bounded by the prescribed Eulerian energy.
The measuring metric may differ from the reference metric defining the
weighted volume and continuity residual.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.RicciFlow.Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace C(ℝ, M) := borel C(ℝ, M)
private local instance : BorelSpace C(ℝ, M) := ⟨rfl⟩
open MeasureTheory
/-- The actual initial measure weighted by survival through the final time. -/
def compactSupportSurvivorSource
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    (m : M → ℝ) (ρ : ℝ → M → ℝ) (L : ℝ) : Measure M :=
  let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  (ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x))).withDensity
    (fun x => ENNReal.ofReal (ODE.survivalWeight
      (fun s => max (-continuityResidual g m v ρ s (γ x s)) 0 / ρ s (γ x s)) L))

/-- The whole-path measure is the pushforward of the actual survivor source. -/
theorem compactSupportSurvivorPlan_eq_map_source
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    (m : M → ℝ) (ρ : ℝ → M → ℝ) (L : ℝ) :
    compactSupportSurvivorPlan g v hsupp m ρ L =
      Measure.map (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp)
        (compactSupportSurvivorSource g v hsupp m ρ L) := rfl

/-- Flowing the survivor source gives precisely each whole-path marginal. -/
theorem map_compactSupportSurvivorSource_eq_marginal
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    (m : M → ℝ) (ρ : ℝ → M → ℝ) (L : ℝ) (s : ℝ) :
    Measure.map
      (fun x => _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s)
      (compactSupportSurvivorSource g v hsupp m ρ L) =
    Measure.map (fun c : C(ℝ, M) => c s) (compactSupportSurvivorPlan g v hsupp m ρ L) := by
  rw [compactSupportSurvivorPlan_eq_map_source,
    Measure.map_map (continuous_eval_const s).measurable
      (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp).measurable]
  rfl

/-- Evaluation at zero recovers the explicit survivor source measure. -/
theorem map_initial_compactSupportSurvivorPlan
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    (m : M → ℝ) (ρ : ℝ → M → ℝ) (L : ℝ) :
    Measure.map (fun c : C(ℝ, M) => c 0) (compactSupportSurvivorPlan g v hsupp m ρ L) =
      compactSupportSurvivorSource g v hsupp m ρ L := by
  have h := map_compactSupportSurvivorSource_eq_marginal g v hsupp m ρ L 0
  rw [← h]
  simp only [_root_.Diffeomorph.compactSupportTrajectories_initial]
  exact Measure.map_id
variable [BoundarylessManifold I M]
/-- Source survivors retain actual mass and have all flow pushforwards dominated. -/
theorem compactSupportSurvivorSource_bounds
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) (hρpos : ∀ s x, 0 < ρ s x)
    [IsProbabilityMeasure (((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x))).withDensity (fun x => ENNReal.ofReal (ρ 0 x)))]
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hbudget : (∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
      ENNReal.ofReal (max (-continuityResidual g m v ρ s x) 0)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) ≤
      ENNReal.ofReal ε) :
    let μ := compactSupportSurvivorSource g v hsupp m ρ L
    IsFiniteMeasure μ ∧ 1 - ε ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 ∧
      ∀ s ∈ Set.Icc 0 L,
        Measure.map
          (fun x => _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s) μ ≤
        ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
          (fun x => ENNReal.ofReal (ρ s x)) := by
  have hb := compactSupportSurvivorPlan_bounds g v hsupp hm hmpos hρ hρpos hL hε hbudget
  let : IsFiniteMeasure (compactSupportSurvivorPlan g v hsupp m ρ L) := hb.1
  have hf : IsFiniteMeasure (compactSupportSurvivorSource g v hsupp m ρ L) := by
    rw [← map_initial_compactSupportSurvivorPlan g v hsupp m ρ L]
    infer_instance
  have heq : (compactSupportSurvivorPlan g v hsupp m ρ L).real Set.univ =
      (compactSupportSurvivorSource g v hsupp m ρ L).real Set.univ := by
    rw [Measure.real_def, compactSupportSurvivorPlan_eq_map_source,
      Measure.map_apply
        (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp).measurable
        MeasurableSet.univ, Set.preimage_univ]
    rfl
  refine ⟨hf, heq ▸ hb.2.1, heq ▸ hb.2.2.1, ?_⟩
  intro s hs
  rw [map_compactSupportSurvivorSource_eq_marginal]
  exact hb.2.2.2 s hs
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.RicciFlow.Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace C(ℝ, M) := borel C(ℝ, M)
private local instance : BorelSpace C(ℝ, M) := ⟨rfl⟩
open MeasureTheory
variable [BoundarylessManifold I M]
open DifferentialGeometry.Geometry.Riemannian
/-- The actual real averaged source action is bounded by the Eulerian energy integral. -/
theorem compactSupportSurvivorSource_action_le
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) (hρpos : ∀ s x, 0 < ρ s x)
    [IsProbabilityMeasure (((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x))).withDensity (fun x => ENNReal.ofReal (ρ 0 x)))]
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hbudget : (∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
      ENNReal.ofReal (max (-continuityResidual g m v ρ s x) 0)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) ≤
      ENNReal.ofReal ε)
    (h : SmoothRiemannianMetric I M) :
    let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
    ENNReal.ofReal (∫ x, (∫ s in (0 : ℝ)..L,
      h.inner (γ x s) (v (γ x s)) (v (γ x s)))
      ∂compactSupportSurvivorSource g v hsupp m ρ L) ≤
    ∫⁻ s in Set.Ioc 0 L, ∫⁻ x, ENNReal.ofReal (h.inner x (v x) (v x))
      ∂((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
        (fun x => ENNReal.ofReal (ρ s x)) := by
  dsimp only
  let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
  let μ := compactSupportSurvivorSource g v hsupp m ρ L
  have hb := compactSupportSurvivorSource_bounds g v hsupp hm hmpos hρ hρpos hL hε hbudget
  let : IsFiniteMeasure μ := hb.1
  have ha := integrable_compactSupportTrajectory_action h v hsupp μ hL
  have hq := (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner h v v).continuous
  have hn (x : M) : 0 ≤ ∫ s in (0 : ℝ)..L, h.inner (γ x s) (v (γ x s)) (v (γ x s)) :=
    intervalIntegral.integral_nonneg hL (fun s _ => metric_inner_self_nonneg h _ _)
  have heq (x : M) : ENNReal.ofReal
      (∫ s in (0 : ℝ)..L, h.inner (γ x s) (v (γ x s)) (v (γ x s))) =
      ∫⁻ s in Set.Ioc 0 L, ENNReal.ofReal (h.inner (γ x s) (v (γ x s)) (v (γ x s))) := by
    rw [intervalIntegral.integral_of_le hL]
    apply ofReal_integral_eq_lintegral_ofReal
    · exact ((hq.comp (γ x).continuous).intervalIntegrable 0 L).1
    · exact Filter.Eventually.of_forall (fun s => metric_inner_self_nonneg h _ _)
  rw [ofReal_integral_eq_lintegral_ofReal ha (Filter.Eventually.of_forall hn)]
  calc
    _ = ∫⁻ x, (∫⁻ s in Set.Ioc 0 L,
        ENNReal.ofReal (h.inner (γ x s) (v (γ x s)) (v (γ x s)))) ∂μ :=
      lintegral_congr heq
    _ ≤ _ := by
      have hflow := (_root_.Diffeomorph.contMDiff_compactSupportFlow
        v v.contMDiff hsupp).continuous.comp continuous_swap
      have hj := ENNReal.measurable_ofReal.comp (hq.comp hflow).measurable
      change Measurable (fun p : M × ℝ =>
        ENNReal.ofReal (h.inner (γ p.1 p.2) (v (γ p.1 p.2)) (v (γ p.1 p.2)))) at hj
      apply lintegral_action_le_of_marginals_le
        (μ := μ) (τ := volume.restrict (Set.Ioc 0 L))
        (e := fun s x => γ x s) (f := fun _ x => ENNReal.ofReal (h.inner x (v x) (v x)))
        (ν := fun s => ((riemannianVolumeMeasure I M g).withDensity
          (fun x => ENNReal.ofReal (m x))).withDensity (fun x => ENNReal.ofReal (ρ s x)))
        hj.aemeasurable
      · exact Filter.Eventually.of_forall (fun s =>
          ((continuous_eval_const s).comp γ.continuous).measurable.aemeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hb.2.2.2 s ⟨hs.1.le, hs.2⟩
      · exact Filter.Eventually.of_forall (fun _ =>
          (ENNReal.measurable_ofReal.comp hq.measurable).aemeasurable)
end DifferentialGeometry.Integral.Measure

