/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.GeometricSurvivorPlan
import RicciFlow.Analysis.Integration.MarginalDomination

/-!
# Actual survivors for a smooth compactly supported vector field

The global flow, its whole trajectories, geometric Jacobians, killing weights,
mass bound and dominated marginals are all constructed from the geometric data.
Only the initial density is required to be a probability; the prescribed densities
at other times need not be normalized. No completeness of the metric, compactness
of the manifold, uniform bound on the killing rate, or supplied Jacobian identity
is assumed. The density and weight are globally smooth, and the density is positive.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.RicciFlow.Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace C(ℝ, M) := borel C(ℝ, M)
private local instance : BorelSpace C(ℝ, M) := ⟨rfl⟩
open MeasureTheory
/-- The explicit final-weighted measure on whole compact-support flow trajectories. -/
def compactSupportSurvivorPlan
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    (m : M → ℝ) (ρ : ℝ → M → ℝ) (L : ℝ) : Measure C(ℝ, M) :=
  let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  Measure.map γ ((ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x))).withDensity
    (fun x => ENNReal.ofReal (ODE.survivalWeight
      (fun s => max (-continuityResidual g m v ρ s (γ x s)) 0 / ρ s (γ x s)) L)))

/-- The actual compact-support construction retains mass and dominates every marginal. -/
theorem compactSupportSurvivorPlan_bounds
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
    let plan := compactSupportSurvivorPlan g v hsupp m ρ L
    IsFiniteMeasure plan ∧ 1 - ε ≤ plan.real Set.univ ∧ plan.real Set.univ ≤ 1 ∧
      ∀ s ∈ Set.Icc 0 L, Measure.map (fun c : C(ℝ, M) => c s) plan ≤
        ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
          (fun x => ENNReal.ofReal (ρ s x)) := by
  exact geometric_survivor_plan_bounds g v
    (_root_.Diffeomorph.compactSupportFlow v v.contMDiff hsupp)
    (_root_.Diffeomorph.isMIntegralCurve_compactSupportFlow v v.contMDiff hsupp)
    (_root_.Diffeomorph.contMDiff_compactSupportFlow v v.contMDiff hsupp)
    (_root_.Diffeomorph.compactSupportFlow_zero v v.contMDiff hsupp)
    hm hmpos hρ hρpos
    (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp)
    (fun _ _ => rfl) hL hε hbudget
/-- Every nonnegative measurable spacetime cost is dominated by its prescribed Eulerian cost. -/
theorem compactSupportSurvivorPlan_action_le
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
    {a : ℝ × M → ℝ≥0∞} (ha : Measurable a) :
    (∫⁻ c, (∫⁻ s in Set.Ioc 0 L, a (s, c s))
      ∂compactSupportSurvivorPlan g v hsupp m ρ L) ≤
    ∫⁻ s in Set.Ioc 0 L, ∫⁻ x, a (s, x)
      ∂((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
        (fun x => ENNReal.ofReal (ρ s x)) := by
  have hb := compactSupportSurvivorPlan_bounds g v hsupp hm hmpos hρ hρpos hL hε hbudget
  let : IsFiniteMeasure (compactSupportSurvivorPlan g v hsupp m ρ L) := hb.1
  have hev : Continuous (fun p : C(ℝ, M) × ℝ => p.1 p.2) := continuous_eval
  have hj := ha.comp (continuous_snd.prodMk hev).measurable
  change Measurable (fun p : C(ℝ, M) × ℝ => a (p.2, p.1 p.2)) at hj
  apply lintegral_action_le_of_marginals_le
    (μ := compactSupportSurvivorPlan g v hsupp m ρ L)
    (e := fun s (c : C(ℝ, M)) => c s) (f := fun s x => a (s, x))
    (τ := volume.restrict (Set.Ioc 0 L))
    (ν := fun s => ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x))).withDensity (fun x => ENNReal.ofReal (ρ s x)))
    hj.aemeasurable
  · exact Filter.Eventually.of_forall (fun s => (continuous_eval_const s).measurable.aemeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hb.2.2.2 s ⟨hs.1.le, hs.2⟩
  · exact Filter.Eventually.of_forall (fun s =>
      (ha.comp (measurable_const.prodMk measurable_id)).aemeasurable)
end DifferentialGeometry.Integral.Measure

