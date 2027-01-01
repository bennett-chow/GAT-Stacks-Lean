/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Cutoff.WeakDistance
import RicciFlow.Pseudolocality.Cutoff.InitialGradient
import RicciFlow.Analysis.Cutoff.SquareRootShift
import RicciFlow.Geometry.Flow.RicciFlow.RelativeDistanceCutoff
import RicciFlow.Geometry.Flow.RicciFlow.MetricComparison
import RicciFlow.Geometry.Flow.RicciFlow.HeatAdjoint
import RicciFlow.Analysis.Parabolic.LowerSupport

/-! # One actual distance cutoff supplies every analytic entropy input -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Pseudolocality.Cutoff
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Flow RicciFlow.Analysis.Cutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The identical explicit quintic distance cutoff supplies continuity, range,
common compact support, the weak Ricci-volume inequality, initial local Lipschitz
regularity, the actual gradient bound and support inside the initial unit ball. -/
theorem quintic_cutoff_entropy_inputs [PreconnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T B Γ A ε₀ b α : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hΓ : 1 ≤ Γ) (hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ)
    (hε₀ : 0 < ε₀) (hTε : T ≤ ε₀ ^ 2) (hα : α ≤ 1)
    (hA : 41 * Γ * (Module.finrank ℝ E : ℝ) ≤ A) (hb : 5 * A * ε₀ ≤ b)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioo 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (S.base.metric t))
    (hRm : ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) x 4
        (metricRm04At (S.base.metric t) x)) ≤ B)
    (O : M)
    (hlocal : ∀ t ∈ Ioo 0 T, ∀ x : M,
      riemannianEDistOf (S.base.metric t) O x ≤ ENNReal.ofReal ε₀ →
      Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) x 4
        (metricRm04At (S.base.metric t) x)) ≤ α / t + 2 * (ε₀ ^ 2)⁻¹)
    (hsmall : 2 * b < 1) :
    let h : ℝ → M → ℝ := fun t x => quinticProfile
      (((riemannianEDistOf (S.base.metric t) O x).toReal +
        200 * Γ * (Module.finrank ℝ E : ℝ) * Real.sqrt t) / b)
    ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, ∀ x, h t x ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc 0 T, ∃ U ∈ 𝓝[Icc 0 T] t,
        ∃ K : Set M, IsCompact K ∧ ∀ r ∈ U, ∀ x ∉ K, h r x = 0) ∧
      (∀ ζ : ℝ → M → ℝ,
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ) →
        HasCompactSupport (Function.uncurry ζ) →
        tsupport (Function.uncurry ζ) ⊆ Ioo 0 T ×ˢ univ →
        (∀ t x, 0 ≤ ζ t x) →
        (∫ t, ∫ x, h t x * (heatAdjoint S.base.metric ζ t x - 40 / b ^ 2 * ζ t x)
          ∂riemannianVolumeMeasure I M (S.base.metric t)) ≤ 0) ∧
      (∀ α : M, LocallyLipschitzOn (extChartAt I α).target
        ((fun x => Real.sqrt (h 0 x)) ∘ (extChartAt I α).symm)) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M (S.base.metric 0),
        4 * (S.base.metric 0).inner x
          (gradientFun (S.base.metric 0) (fun y => Real.sqrt (h 0 y)) x)
          (gradientFun (S.base.metric 0) (fun y => Real.sqrt (h 0 y)) x) ≤ 40 / b ^ 2) ∧
      tsupport (h 0) ⊆ riemannianBallOf (S.base.metric 0) O 1 := by
  have hn : 1 ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hgn : 1 ≤ Γ * (Module.finrank ℝ E : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hΓ) (sub_nonneg.mpr hn)]
  have hA0 : 0 < A := by nlinarith only [hA, hgn]
  have hb0 : 0 < b := (mul_pos (mul_pos (by norm_num) hA0) hε₀).trans_le hb
  let h : ℝ → M → ℝ := fun t x => quinticProfile
    (((riemannianEDistOf (S.base.metric t) O x).toReal +
      200 * Γ * (Module.finrank ℝ E : ℝ) * Real.sqrt t) / b)
  have hzero : 0 ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hK0 : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * B := by positivity
  have hcmp := (metric_comparison_and_compact_tubes_of_rmNorm_le S hS hT hB
    hslab hreg hRm hzero (hcomplete 0 hzero)).2.1
  obtain ⟨hrange, hinit, hcont, _hlip, hsupp, hcompact, hcommon⟩ :=
    quintic_distance_cutoff_localization S.base.metric hT hK0
      (show 0 ≤ 200 * Γ * (Module.finrank ℝ E : ℝ) by positivity) hb0
      (fun s hs t ht p q => (hcmp s hs t ht p q).2) (hcomplete 0 hzero) O
  refine ⟨hcont, fun t _ x => hrange t x, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ht
    refine ⟨Icc 0 T, self_mem_nhdsWithin, _, hcompact, ?_⟩
    intro r hr x hx
    by_contra hne
    exact hx (hcommon r hr (subset_tsupport (h r) hne))
  · intro ζ hζ hζc hζs hζ0
    have hh := (weak_quintic_distance_cutoff S hS hT hB hΓ hD hε₀ hTε hα hA hb
      hslab hreg hcomplete hRm O hlocal hζ hζc hζs hζ0).2.2
    have hs : tsupport (Function.uncurry ζ) ⊆ D.regular ×ˢ univ :=
      fun z hz => ⟨hreg (hζs hz).1, mem_univ _⟩
    simpa only [heatAdjoint_eq_ricci_of_support S hS hs] using hh
  · have hl := RicciFlow.Analysis.Integration.Measure.locallyLipschitzOn_chart_of_distance_bound
      (S.base.metric 0) (sqrt_quintic_distance_lipschitz (S.base.metric 0) O hb0 0)
    simpa only [h, Real.sqrt_zero, mul_zero, add_zero] using hl
  · have hh := ae_sqrt_quintic_distance_gradient_bound (S.base.metric 0) O hb0 0
    have hconst : 225 / (16 * b ^ 2) ≤ 40 / b ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [sq_nonneg b]
    filter_upwards [hh] with x hx
    simpa only [h, Real.sqrt_zero, mul_zero, add_zero] using hx.2.trans hconst
  · intro x hx
    exact (hsupp 0 hzero hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hsmall)

end RicciFlow.Pseudolocality.Cutoff
