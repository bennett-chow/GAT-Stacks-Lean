/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Cutoff.SquareRootProfile
import RicciFlow.Analysis.Cutoff.SquareRootShift
import RicciFlow.Geometry.Flow.RicciFlow.RelativeDistanceCutoff
import RicciFlow.Geometry.Flow.RicciFlow.MetricComparison
import RicciFlow.Geometry.Flow.RicciFlow.HeatAdjoint
import RicciFlow.Analysis.Parabolic.LowerSupport

/-!
# The explicit weak distance cutoff for pseudolocality

The quintic cutoff of `(d_t(O,x) + 200 Γ n sqrt t) / b` satisfies
`(∂t - Δ) h ≤ 40 h / b²` for the actual Ricci flow and its evolving volume.
The weak adjoint test has the required `+ R ζ` term. Almost-everywhere slice
integrability and time integrability are included in the conclusion.

Global curvature boundedness supplies comparison and regularity constants for
one flow. The PDE error uses only the first-contact bound on the base ball.
The general profile theorem keeps these two inputs separate. The localization
theorem supplies range, initial value, closed-time continuity, positive-time
local Lipschitz regularity, moving-ball support and one explicit compact
initial-metric support container. Neither differentiability nor Lipschitz
regularity of the square-root shift at time zero is asserted.
-/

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

/-- Global lower supports give the weak inequality for an actual distance profile. -/
theorem weak_distance_profile_of_comparison [PreconnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T K₀ b C : ℝ} (hT : 0 ≤ T) (hK₀ : 0 ≤ K₀) (hb : 0 < b) (hC : 0 ≤ C)
    (hreg : Ioo 0 T ⊆ D.regular)
    (hcmp : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ p q : M,
      riemannianEDistOf (S.base.metric s) p q ≤
        ENNReal.ofReal (Real.exp (K₀ * |s - t|)) * riemannianEDistOf (S.base.metric t) p q)
    (hcomplete : ∀ t ∈ Ioo 0 T, RiemannianMetricComplete (S.base.metric t))
    (O : M) {φ σ R K : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφanti : Antitone φ) (hφ0 : ∀ s, 0 ≤ φ s)
    (hφone : ∀ s, s ≤ 1 → φ s = 1)
    (hφgrad : ∀ s, (deriv φ s) ^ 2 ≤ C * φ s)
    (hφlap : ∀ s, -C * φ s ≤ deriv (deriv φ) s)
    (hσcont : ContinuousOn σ (Icc 0 T))
    (hσlip : LocallyLipschitzOn (Ioo 0 T) σ)
    (hσdiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ σ t)
    (hR : ∀ t ∈ Ioo 0 T, 0 < R t) (hK : ∀ t ∈ Ioo 0 T, 0 ≤ K t)
    (hRic : ∀ t ∈ Ioo 0 T, ∀ y : M,
      riemannianEDistOf (S.base.metric t) O y < ENNReal.ofReal (R t) →
      ∀ v : TangentSpace I y, ricciTensor (S.base.metric t) y v v ≤
        K t * (S.base.metric t).inner y v v)
    (hshift : ∀ t ∈ Ioo 0 T,
      2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R t +
        K t * R t ≤ deriv σ t)
    (hradius : ∀ t ∈ Ioo 0 T, ∀ x : M,
      1 ≤ ((riemannianEDistOf (S.base.metric t) O x).toReal + σ t) / b →
        R t ≤ (riemannianEDistOf (S.base.metric t) O x).toReal)
    {ζ : ℝ → M → ℝ}
    (hζ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ))
    (hζc : HasCompactSupport (Function.uncurry ζ))
    (hζs : tsupport (Function.uncurry ζ) ⊆ Ioo 0 T ×ˢ univ)
    (hζ0 : ∀ t x, 0 ≤ ζ t x) :
    let h : ℝ → M → ℝ := fun t x =>
      φ (((riemannianEDistOf (S.base.metric t) O x).toReal + σ t) / b)
    let F : ℝ → M → ℝ := fun t x => h t x *
      (-deriv (fun s => ζ s x) t -
        laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (ζ t) x +
        metricScalarAt (S.base.metric t) x * ζ t x - C / b ^ 2 * ζ t x)
    (∀ᵐ t ∂volume, Integrable (F t)
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) ∧
    Integrable (fun t => ∫ x, F t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) volume ∧
    (∫ t, ∫ x, F t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) ≤ 0 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let h : ℝ → M → ℝ := fun t x =>
    φ (((riemannianEDistOf (S.base.metric t) O x).toReal + σ t) / b)
  have hL (α : M) : LocallyLipschitzOn (Ioo 0 T ×ˢ (extChartAt I α).target)
      (fun p : ℝ × E => h p.1 ((extChartAt I α).symm p.2)) :=
    RicciFlow.Geometry.Metric.locallyLipschitzOn_chart_distance_profile S.base.metric
      hT hK₀ hcmp O (hφ.of_le (by norm_num)) Ioo_subset_Icc_self hσlip b α
  have hargcont : ContinuousOn (fun p : ℝ × M =>
      ((riemannianEDistOf (S.base.metric p.1) O p.2).toReal + σ p.1) / b)
      (Icc 0 T ×ˢ univ) :=
    ((RicciFlow.Geometry.Metric.continuousOn_spacetime_distance_of_exp_comparison
      S.base.metric hT hK₀ hcmp O).add
        (hσcont.comp continuous_fst.continuousOn (fun _ hp => hp.1))).div_const b
  have hlower : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set M), ∃ q : ℝ → M → ℝ,
      q p.1 p.2 = h p.1 p.2 ∧
      (∀ᶠ z : ℝ × M in 𝓝 p, q z.1 z.2 ≤ h z.1 z.2) ∧
      DifferentiableAt ℝ (fun s => q s p.2) p.1 ∧
      (∀ᶠ y in 𝓝 p.2, MDifferentiableAt I 𝓘(ℝ, ℝ) (q p.1) y) ∧
      MDiffAt (T% fun y => gradientFun (S.base.metric p.1) (q p.1) y) p.2 ∧
      deriv (fun s => q s p.2) p.1 -
        laplacian (LeviCivita (S.base.metric p.1)) (S.base.metric p.1) (q p.1) p.2 ≤
          (C / b ^ 2) * h p.1 p.2 := by
    intro p hp
    have hc : ContinuousAt (fun z : ℝ × M =>
        ((riemannianEDistOf (S.base.metric z.1) O z.2).toReal + σ z.1) / b) p :=
      (hargcont p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩).continuousAt
        (prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2) Filter.univ_mem)
    obtain ⟨q, hqe, hql, hqt, hqs, hqg, hqP, _⟩ :=
      exists_global_distance_profile_lower_support S hS (hreg hp.1) (hcomplete p.1 hp.1)
        O (hR p.1 hp.1) (hK p.1 hp.1) (hRic p.1 hp.1) p.2
        hφ hφanti hφ0 hφone hC hφgrad hφlap (hσdiff p.1 hp.1)
        (hshift p.1 hp.1) hb hc (hradius p.1 hp.1 p.2)
    exact ⟨q, hqe, hql.mono (fun _ hz => hz.2), hqt, hqs, hqg, hqP⟩
  have hw := weak_heat_inequality_of_lower_supports (g := S.base.metric)
    hS.smoothMetric isOpen_Ioo hreg (C / b ^ 2) hL hlower hζ hζc hζs hζ0
  have hs : tsupport (Function.uncurry ζ) ⊆ D.regular ×ˢ univ :=
    fun _ hp => ⟨hreg (hζs hp).1, mem_univ _⟩
  simpa only [heatAdjoint_eq_ricci_of_support S hS hs] using hw


/-- The explicit quintic distance cutoff satisfies the actual Ricci-volume weak inequality. -/
theorem weak_quintic_distance_cutoff [PreconnectedSpace M]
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
    {ζ : ℝ → M → ℝ}
    (hζ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ))
    (hζc : HasCompactSupport (Function.uncurry ζ))
    (hζs : tsupport (Function.uncurry ζ) ⊆ Ioo 0 T ×ˢ univ)
    (hζ0 : ∀ t x, 0 ≤ ζ t x) :
    let h : ℝ → M → ℝ := fun t x => quinticProfile
      (((riemannianEDistOf (S.base.metric t) O x).toReal +
        200 * Γ * (Module.finrank ℝ E : ℝ) * Real.sqrt t) / b)
    let F : ℝ → M → ℝ := fun t x => h t x *
      (-deriv (fun s => ζ s x) t -
        laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (ζ t) x +
        metricScalarAt (S.base.metric t) x * ζ t x - 40 / b ^ 2 * ζ t x)
    (∀ᵐ t ∂volume, Integrable (F t)
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) ∧
    Integrable (fun t => ∫ x, F t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) volume ∧
    (∫ t, ∫ x, F t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) ≤ 0 := by
  have hn : 1 ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hn0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := sub_nonneg.mpr hn
  have hgn : 1 ≤ Γ * (Module.finrank ℝ E : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hΓ) (sub_nonneg.mpr hn)]
  have hA0 : 0 < A := by nlinarith only [hA, hgn]
  have hb0 : 0 < b := (mul_pos (mul_pos (by norm_num) hA0) hε₀).trans_le hb
  have hK₀ : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * B := mul_nonneg hn0 hB
  have hcmp := (metric_comparison_and_compact_tubes_of_rmNorm_le S hS hT hB
    hslab hreg hRm (show 0 ∈ Icc 0 T from ⟨le_rfl, hT⟩)
      (hcomplete 0 ⟨le_rfl, hT⟩)).2.1
  apply weak_distance_profile_of_comparison S hS hT hK₀ hb0 (by norm_num) hreg
    (fun s hs t ht p q => (hcmp s hs t ht p q).2)
    (fun t ht => hcomplete t (Ioo_subset_Icc_self ht)) O
    (R := Real.sqrt) (K := fun t => 3 * ((Module.finrank ℝ E : ℝ) - 1) / t)
    quinticProfile_contDiff quinticProfile_antitone (fun s => (quinticProfile_mem_Icc s).1)
    (fun _ hs => quinticProfile_eq_one hs) ?_ ?_
    (continuous_const.mul Real.continuous_sqrt).continuousOn
    ((sqrt_shift_locallyLipschitzOn _).mono (fun _ ht => ht.1)) ?_ ?_ ?_ ?_ ?_ ?_ hζ hζc hζs hζ0
  · intro s
    nlinarith only [quinticProfile_deriv_sq_le s, (quinticProfile_mem_Icc s).1]
  · intro s
    linarith only [quinticProfile_second_deriv_ge s, (quinticProfile_mem_Icc s).1]
  · intro t ht
    exact ((Real.hasDerivAt_sqrt ht.1.ne').const_mul
      (200 * Γ * (Module.finrank ℝ E : ℝ))).differentiableAt
  · intro t ht
    exact Real.sqrt_pos.mpr ht.1
  · intro t ht
    exact div_nonneg (mul_nonneg (by norm_num) hn0) ht.1.le
  · intro t ht x hx v
    have htε : t ≤ ε₀ ^ 2 := ht.2.le.trans hTε
    have hs : Real.sqrt t ≤ ε₀ := (Real.sqrt_le_iff).mpr ⟨hε₀.le, htε⟩
    have hRm' := (hlocal t ht x (hx.le.trans (ENNReal.ofReal_le_ofReal hs))).trans
      (first_contact_curvature_le hα ht.1 htε)
    have hv : 0 ≤ (S.base.metric t).inner x v v := by
      by_cases hv : v = 0
      · rw [hv]
        simp
      · exact ((S.base.metric t).pos x v hv).le
    have hr := (le_abs_self _).trans
      (RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm
        (S.base.metric t) x v)
    have hh := hr.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRm' hn0) hv)
    convert hh using 1
    ring
  · intro t ht
    exact shift_derivative_bound hn hΓ hD ht.1
  · intro t ht x hx
    exact shift_transition_radius hn hΓ hε₀ hA hb (ht.2.le.trans hTε) hx


/-- The explicit profile has the required closed-time regularity and actual support sets. -/
theorem quintic_distance_cutoff_localization [PreconnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {T K a b : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 < b)
    (hcmp : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (hcomplete : RiemannianMetricComplete (g 0)) (O : M) :
    let h : ℝ → M → ℝ := fun t x =>
      quinticProfile (((riemannianEDistOf (g t) O x).toReal + a * Real.sqrt t) / b)
    let C := riemannianClosedBallOf (g 0) O (Real.exp (K * T) * (2 * b))
    (∀ t x, h t x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x, h 0 x = quinticProfile ((riemannianEDistOf (g 0) O x).toReal / b)) ∧
    ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ univ) ∧
    (∀ α : M, LocallyLipschitzOn (Ioc 0 T ×ˢ (extChartAt I α).target)
      (fun p : ℝ × E => h p.1 ((extChartAt I α).symm p.2))) ∧
    (∀ t ∈ Icc 0 T, tsupport (h t) ⊆ riemannianClosedBallOf (g t) O (2 * b)) ∧
    IsCompact C ∧ ∀ t ∈ Icc 0 T, tsupport (h t) ⊆ C := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hσ (t : ℝ) : 0 ≤ a * Real.sqrt t := mul_nonneg ha (Real.sqrt_nonneg t)
  have hφzero : ∀ s, 2 ≤ s → quinticProfile s = 0 :=
    fun _ hs => quinticProfile_eq_zero hs
  have hcompact := RicciFlow.Geometry.Metric.distance_profile_uniform_compact_support g
    hT hK hb hcmp hcomplete O hφzero (fun t _ => hσ t)
  dsimp only
  refine ⟨fun _ _ => quinticProfile_mem_Icc _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Real.sqrt_zero, mul_zero, add_zero]
  · exact RicciFlow.Geometry.Metric.continuousOn_distance_profile g hT hK hcmp O
      quinticProfile_contDiff.continuous
      (continuous_const.mul Real.continuous_sqrt).continuousOn b
  · intro α
    exact RicciFlow.Geometry.Metric.locallyLipschitzOn_chart_distance_profile g hT hK hcmp O
      (quinticProfile_contDiff.of_le (by norm_num)) (fun _ ht => ⟨ht.1.le, ht.2⟩)
      ((sqrt_shift_locallyLipschitzOn a).mono (fun _ ht => ht.1)) b α
  · intro t ht
    have hcmpt : ∀ s ∈ Icc t t, ∀ u ∈ Icc t t, ∀ p q : M,
        riemannianEDistOf (g s) p q ≤
          ENNReal.ofReal (Real.exp (K * |s - u|)) * riemannianEDistOf (g u) p q := by
      intro s hs u hu p q
      have hs' : s = t := le_antisymm hs.2 hs.1
      have hu' : u = t := le_antisymm hu.2 hu.1
      subst s
      subst u
      exact hcmp t ht t ht p q
    have hh := RicciFlow.Geometry.Metric.distance_profile_tsupport_subset_initial_ball g
      (le_refl t) hK hb hcmpt O hφzero (fun s _ => hσ s) (t := t) ⟨le_rfl, le_rfl⟩
    simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hh
  · simpa only [sub_zero] using hcompact


end RicciFlow.Pseudolocality.Cutoff
