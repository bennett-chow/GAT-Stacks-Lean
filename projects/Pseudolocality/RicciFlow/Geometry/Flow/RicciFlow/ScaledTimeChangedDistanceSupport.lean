/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.TimeChangeDistanceSupport
import RicciFlow.Analysis.Parabolic.MaximumPrinciple.ScaledDistanceSupport

/-! # Scaled distance supports for either time orientation of Ricci flow -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- The actual metric and Levi-Civita connection after a time change. This
construction makes no assertion that the new family solves forward Ricci flow. -/
def timeChangedFlowG {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ : ℝ → ℝ) :
    MetricConnectionFamily (I := I) (M := M) ℝ where
  metric := fun t => S.base.metric (τ t)
  connection := fun t => S.base.connection (τ t)
  metricCompatible := fun t => (flowG S).metricCompatible (τ t)

omit [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem distance_positive (g : SmoothRiemannianMetric I M) {p q : M} (hpq : p ≠ q) :
    0 < riemannianEDistOf g p q := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  exact hpq
    (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_eq_zero_imp_eq p q hz)

/-- Actual distance barriers after a time change, with the possible negative
time derivative compensated by exponential scaling. -/
theorem exists_scaled_time_changed_distance_support
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (τ : ℝ → ℝ) {T t K : ℝ}
    (ht : 0 < t) (htT : t ≤ T)
    (hτ : DifferentiableAt ℝ τ t) (hspeed : |deriv τ t| ≤ 1)
    (hreg : τ t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric (τ t)))
    (hn : 2 ≤ Module.finrank ℝ E) (hK : 0 ≤ K)
    (hRic : ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.base.metric (τ t)) y v v| ≤
        K * (S.base.metric (τ t)).inner y v v)
    (O x : M) (hx : 0 < (riemannianEDistOf (I := I) (S.base.metric (τ t)) O x).toReal) :
    let G := timeChangedFlowG S τ
    let r := (riemannianEDistOf (I := I) (G.metric t) O x).toReal
    let n : ℝ := (Module.finrank ℝ E - 1 : ℕ)
    ∃ ψ : ℝ → M → ℝ,
      ψ t x = Real.exp (K * t) * r ∧
      (∀ᶠ p in 𝓝[Icc 0 T ×ˢ (univ : Set M)] (t, x),
        Real.exp (K * p.1) * (riemannianEDistOf (G.metric p.1) O p.2).toReal ≤ ψ p.1 p.2) ∧
      DifferentiableAt ℝ (fun s => ψ s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ψ t) y) ∧
      MDiffAt (T% fun y => gradientFun (G.metric t) (ψ t) y) x ∧
      (G.metric t).inner x (gradientFun (G.metric t) (ψ t) x)
        (gradientFun (G.metric t) (ψ t) x) = Real.exp (2 * K * t) ∧
      -Real.exp (K * t) * (2 * n / r + n * Real.sqrt K) ≤
        parabolicOperatorWithDrift G T (fun _ y => (0 : TangentSpace I y)) ψ t x := by
  obtain ⟨ρ, heq, hupper, htime, hspace, hgrad, hnorm, hlap, habs⟩ :=
    distance_upper_support_under_time_change S hS τ hτ hspeed hreg hcomplete hn hK hRic O x hx
  have hxO : x ≠ O := by
    intro he
    rw [he, riemannianEDistOf_self, ENNReal.toReal_zero] at hx
    exact lt_irrefl _ hx
  have hreal : ∀ᶠ y in 𝓝 x, ∀ s : ℝ,
      (riemannianEDistOf (S.base.metric (τ s)) O y).toReal ≤ ρ s y := by
    filter_upwards [hupper, eventually_ne_nhds hxO] with y hy hyO s
    have hp : 0 < ρ s y := ENNReal.ofReal_pos.mp
      ((distance_positive (S.base.metric (τ s)) hyO.symm).trans_le (hy s))
    exact ENNReal.toReal_le_of_le_ofReal hp.le (hy s)
  have hdt : -K * (riemannianEDistOf (S.base.metric (τ t)) O x).toReal ≤
      deriv (fun s => ρ s x) t := by
    have hh := (abs_le.mp habs).1
    nlinarith only [hh]
  obtain ⟨he, hd, hs, hg, hsq, hp⟩ :=
    RicciFlow.Analysis.Parabolic.exponential_distance_support (timeChangedFlowG S τ)
      ht htT x ρ heq htime hspace hgrad hnorm hlap hdt
  refine ⟨fun s y => Real.exp (K * s) * ρ s y, he, ?_, hd, hs, hg, hsq, hp⟩
  have hh := (continuous_snd.continuousAt :
    ContinuousAt (fun p : ℝ × M => p.2) (t, x)).eventually hreal
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with p hp
  exact mul_le_mul_of_nonneg_left (hp p.1) (Real.exp_pos _).le

end RicciFlow.Geometry.Flow
