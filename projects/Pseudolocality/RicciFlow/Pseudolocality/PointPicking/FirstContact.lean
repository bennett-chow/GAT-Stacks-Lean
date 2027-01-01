/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Selection.FirstContact
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Flow.RicciFlow.MetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessClosedBallJets

/-!
# Stop an actual pseudolocality counterexample at first contact

The original metric family, basepoint, initial geometry and coefficient remain
unchanged. One global bound for this flow excludes an initial time interval.
Compact moving tubes and inward approximation then retain an interior bad point
at a shorter positive terminal time and bound the whole closed base ball.
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.PointPicking
open RicciFlow.Geometry.Flow RicciFlow.Analysis
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- First-contact shortening with a retained interior bad point and a stronger
3/(2 epsilon0²) bound on every closed core ball. The same source flow is restricted. -/
theorem exists_shortened_counterexample
    {g : ℝ → SmoothRiemannianMetric I M} {α ε ε₀ C t₁ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hε₀ : 0 < ε₀) (hεle : ε ≤ ε₀)
    (hg : IsRicciFlowOn g (Icc 0 (ε ^ 2)))
    (hcomplete : ∀ t ∈ Icc 0 (ε ^ 2), RiemannianMetricComplete (g t))
    (hC : 0 ≤ C)
    (hRm : ∀ t ∈ Icc 0 (ε ^ 2), ∀ x : M,
      Real.sqrt (Tensor0SBundle.normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ C)
    (p x₁ : M) (ht₁ : t₁ ∈ Ioc 0 (ε ^ 2))
    (hx₁ : x₁ ∈ riemannianBallOf (g t₁) p ε₀)
    (hbad : α / t₁ + 1 / ε₀ ^ 2 <
      Real.sqrt (Tensor0SBundle.normSq0S (g t₁) x₁ 4 (metricRm04At (g t₁) x₁))) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ ε₀ ∧
      IsRicciFlowOn g (Icc 0 (ε' ^ 2)) ∧
      (∃ y ∈ riemannianBallOf (g (ε' ^ 2)) p ε₀,
        α / (ε' ^ 2) + 1 / ε₀ ^ 2 <
          Real.sqrt (Tensor0SBundle.normSq0S (g (ε' ^ 2)) y 4 (metricRm04At (g (ε' ^ 2)) y))) ∧
      ∀ t ∈ Ioc 0 (ε' ^ 2), ∀ x ∈ riemannianClosedBallOf (g t) p ε₀,
        Real.sqrt (Tensor0SBundle.normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤
          α / t + 3 / (2 * ε₀ ^ 2) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let T := ε ^ 2
  have hT : 0 < T := sq_pos_of_pos hε
  let δ := min (t₁ / 2) (α / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (half_pos ht₁.1) (by positivity)
  have hδt₁ : δ < t₁ := (min_le_left _ _).trans_lt (half_lt_self ht₁.1)
  have hδT : δ < T := hδt₁.trans_le ht₁.2
  let D := RealTimeInterval.closed 0 T hT.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hT)
  let R : ℝ × M → ℝ := fun z =>
    Real.sqrt (Tensor0SBundle.normSq0S (g z.1) z.2 4 (metricRm04At (g z.1) z.2))
  let F : ℝ × M → ℝ := fun z => R z - α / z.1
  let d : ℝ × M → ℝ := fun z => (riemannianEDistOf (g z.1) p z.2).toReal
  let k := 1 / ε₀ ^ 2
  let θ := 3 / (2 * ε₀ ^ 2)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkθ : k < θ := by
    dsimp [k, θ]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_pos_of_pos hε₀]
  have hslab : Icc δ T ⊆ D.carrier := fun _ ht => ⟨hδ.le.trans ht.1, ht.2⟩
  have hreg : Ioo δ T ⊆ D.regular := fun _ ht => ⟨hδ.trans ht.1, ht.2⟩
  have hmetric := metric_comparison_and_compact_tubes_of_rmNorm_le S hS hδT.le hC
    hslab hreg (fun t ht x => hRm t (hslab ht) x)
    (τ := δ) ⟨le_rfl, hδT.le⟩ (hcomplete δ ⟨hδ.le, hδT.le⟩)
  have hcompact : IsCompact {z : ℝ × M | z.1 ∈ Icc δ T ∧ d z ≤ ε₀} :=
    hmetric.2.2 p ε₀
  have hRcont : ContinuousOn R (Icc 0 T ×ˢ (univ : Set M)) := by
    simpa only [R, S, D, RealTimeInterval.closed, SolutionFamily.rm04, metricRm04_apply] using
      hS.continuousOn_riemannNorm
  have hF : ContinuousOn F (Icc δ T ×ˢ (univ : Set M)) := by
    apply (hRcont.mono (fun z hz => ⟨hslab hz.1, hz.2⟩)).sub
    exact continuousOn_const.div continuous_fst.continuousOn
      (fun z hz => ne_of_gt (hδ.trans_le hz.1.1))
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hK : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * C :=
    mul_nonneg (sub_nonneg.mpr hn) hC
  have hd : ContinuousOn d (Icc δ T ×ˢ (univ : Set M)) :=
    RicciFlow.Geometry.Metric.continuousOn_spacetime_distance_of_exp_comparison
      g hδT.le hK (fun s hs t ht x y => (hmetric.2.1 s hs t ht x y).2) p
  have hinward : ∀ t ∈ Icc δ T, ∀ x : M, d (t, x) ≤ ε₀ →
      ∀ c < F (t, x), ∃ y : M, d (t, y) < ε₀ ∧ c < F (t, y) := by
    intro t ht x hx c hc
    have hball : x ∈ riemannianClosedBallOf (g t) p ε₀ :=
      (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ p x) hε₀.le).mpr hx
    have hclosure : x ∈ closure (riemannianBallOf (g t) p ε₀) := by
      rwa [closure_riemannianBallOf
        (g t) (hcomplete t (hslab ht)) p hε₀]
    have hFx : Continuous (fun y => F (t, y)) := hF.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨ht, mem_univ y⟩)
    have hnb : {y | c < F (t, y)} ∈ 𝓝 x := hFx.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hc)
    obtain ⟨y, hyF, hyball⟩ := mem_closure_iff_nhds.mp hclosure _ hnb
    exact ⟨y, ENNReal.toReal_lt_of_lt_ofReal hyball, hyF⟩
  have hsmall : ∀ t ∈ Ioc 0 δ, ∀ x : M, d (t, x) ≤ ε₀ → F (t, x) < k := by
    intro t ht x _
    have htd : t ≤ α / (2 * (C + 1)) := ht.2.trans (min_le_right _ _)
    have hprod := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp htd
    have hquot : 2 * (C + 1) ≤ α / t := (le_div_iff₀ ht.1).mpr (by nlinarith)
    have hR := hRm t ⟨ht.1.le, ht.2.trans hδT.le⟩ x
    dsimp only [F, R]
    linarith
  have hd₁ : d (t₁, x₁) < ε₀ := ENNReal.toReal_lt_of_lt_ofReal hx₁
  have hbad' : k < F (t₁, x₁) := by dsimp [k, F, R]; linarith
  obtain ⟨τ, hτ, y, hyd, hyF, hcore⟩ := exists_first_contact_on_moving_sublevel
    hδ hkθ hcompact hF hd hinward hsmall ht₁ x₁ hd₁ hbad'
  have hsqrt : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.1.le
  have hε' : Real.sqrt τ ≤ ε := by
    simpa only [T, Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hτ.2
  refine ⟨Real.sqrt τ, Real.sqrt_pos.mpr hτ.1, hε', hε'.trans hεle, ?_, ?_, ?_⟩
  · rw [hsqrt]
    exact hg.mono (Icc_subset_Icc le_rfl hτ.2)
  · rw [hsqrt]
    refine ⟨y, ?_, ?_⟩
    · change riemannianEDistOf (g τ) p y < ENNReal.ofReal ε₀
      rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ p y)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε₀).mpr hyd
    · dsimp only [F, R, k] at hyF
      linarith
  · rw [hsqrt]
    intro t ht x hx
    have hd' : d (t, x) ≤ ε₀ := ENNReal.toReal_le_of_le_ofReal hε₀.le hx
    have h := hcore t ht x hd'
    dsimp only [F, R, θ] at h
    linarith

end RicciFlow.Pseudolocality.PointPicking
