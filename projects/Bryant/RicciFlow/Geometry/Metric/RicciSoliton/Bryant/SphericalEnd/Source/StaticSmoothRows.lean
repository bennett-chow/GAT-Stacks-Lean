/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticLiYau
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticLogGradient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatEvolution

/-! # Two-depth physical domination for the ordinary heat equation

Start the Li--Yau test at an arbitrary interior time `a > s`, and regularize
by adding `a - s` to the heat evolution of the nonnegative test. Taking
`a` down to the initial time recovers the original differential comparison
without imposing strict positivity or joint smoothness at that initial time.
-/
open Set Filter MeasureTheory Real Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.Parabolic.Energy DifferentialGeometry.Geometry.Connection
open scoped ENNReal NNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [LocallyCompactSpace M]
  [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  (g : SmoothRiemannianMetric I M) {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g)
    (fun φ => ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (fun _ φ => laplacian (LeviCivita g) g φ))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [LocallyCompactSpace M]
  [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
include he in
/-- The raw separate heat equation gives an ordinary time derivative at interior times. -/
theorem kernelEvolutionIn_interior_heat_equation
    (s : Iio (0 : ℝ)) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hK : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) {r : ℝ} (hr : r ∈ Ioo (s : ℝ) 0) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolutionIn e s φ r) ∧ ∀ x,
      HasDerivAt (fun τ => kernelEvolutionIn e s φ τ x)
        (laplacian (LeviCivita g) g (kernelEvolutionIn e s φ r) x) r := by
  let t : Iio (0 : ℝ) := ⟨r / 2, mem_Iio.mpr (div_neg_of_neg_of_pos hr.2 two_pos)⟩
  have hrt : r < (t : ℝ) := by dsimp [t]; linarith [hr.2]
  have hw := he.solves s t (hr.1.trans hrt) (fun z hz => hz.2.trans_lt t.property) φ hφ hK hn
  have H := hw.2.2 r ⟨hr.1, hrt.le⟩
  exact ⟨H.1, fun x => (H.2 x).hasDerivAt (Icc_mem_nhds hr.1 hrt)⟩

include he in
/-- The only heat regularity beyond the source's pointwise heat presentation used here
is joint space-time smoothness at positive elapsed time. -/
theorem physicalHeatDepthDomination_of_interior_smooth_ricciFlat_rows
    (hg : RiemannianMetricComplete g) (hfour : Module.finrank ℝ E = 4)
    (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
    (hsm : ∀ (s : Iio (0 : ℝ)) (φ : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ φ →
      HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => kernelEvolutionIn e s φ p.1 p.2) (Ioo (s : ℝ) 0 ×ˢ univ))
    (t : Iio (0 : ℝ)) (p : M) : HasPhysicalHeatDepthDomination e t p := by
  apply physicalHeatDepthDomination_of_differential_harnack e he t p
  intro s _ φ hφ hK hn r hr
  let w := kernelEvolutionIn e s φ
  have hr0 : r < 0 := hr.2.trans t.property
  have H (a : ℝ) (ha : a ∈ Ioo (s : ℝ) r) :
      0 ≤ 2 * (w r p + (a - s)) + (r - a) * laplacian (LeviCivita g) g (w r) p := by
    let ε : ℝ≥0 := ⟨a - s, sub_nonneg.mpr ha.1.le⟩
    have hε : 0 < ε := sub_pos.mpr ha.1
    let D := RealTimeInterval.openInterval ((s : ℝ) - a) (-a) 0
      (by constructor <;> linarith [ha.1, ha.2])
    let U := fun τ x => w (τ + a) x + ε
    have hmap {τ : ℝ} (hτ : τ ∈ D.carrier) : τ + a ∈ Ioo (s : ℝ) 0 := by
      change (s : ℝ) - a < τ ∧ τ < -a at hτ
      constructor <;> linarith [hτ.1, hτ.2]
    have hrow (τ : ℝ) (hτ : τ ∈ D.carrier) :=
      kernelEvolutionIn_interior_heat_equation g e he s hφ hK hn (hmap hτ)
    have hpos (τ : ℝ) (x : M) : 0 < U τ x :=
      add_pos_of_nonneg_of_pos (kernelEvolutionIn_nonneg e s hn _ _) hε
    have hU : IsHeatOnStationary D g U := by
      have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => U p.1 p.2) (D.regular ×ˢ univ) := by
        apply ContMDiffOn.add _ contMDiffOn_const
        apply (hsm s φ hφ hK hn).comp
          ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn
        exact fun _ hz => ⟨hmap hz.1, mem_univ _⟩
      refine ⟨hh, hh.continuousOn, fun τ hτ => (hrow τ hτ).1.add contMDiff_const, ?_⟩
      intro τ hτ x
      have hW := (hrow τ hτ).1
      have hder := (((hrow τ hτ).2 x).comp τ ((hasDerivAt_id τ).add_const a)).add_const (ε : ℝ)
      simp only [zero_mul, add_zero]
      change HasDerivAt _ (laplacian (LeviCivita g) g (U τ) x) τ
      have hfun : U τ = fun y => (ε : ℝ) + w (τ + a) y := funext fun y => add_comm _ _
      rw [hfun, laplacian_add_const (LeviCivita g) g _
        (Eventually.of_forall fun y => hW.mdifferentiableAt (x := y) (by simp))
        (gradientFun_mdiffAt g hW x)]
      simpa only [Function.comp_apply, id_eq, mul_one] using hder
    obtain ⟨B, hB⟩ := exists_bound_log_gradient_kernelEvolutionIn e g he.distance hg hφ hK hn ε hε
    have hslab : Icc 0 (r - a) ⊆ D.regular := by
      intro z hz
      change (s : ℝ) - a < z ∧ z < -a
      constructor <;> linarith [hz.1, hz.2, ha.1]
    have hly := liYau_of_complete_ricciFlat_of_bounded_logGradient g hg hric hU
      (fun τ _ y => hpos τ y) (T := r - a) (sub_nonneg.mpr ha.2.le) B.property hslab (by
        intro τ hτ y
        have hz := hmap (hslab ⟨hτ.1.le, hτ.2⟩)
        exact hB s ⟨τ + a, hz.2⟩ hz.1.le y) p
    have hrr : r - a + a = r := by ring
    have Heq := (((hrow (r - a) (hslab (right_mem_Icc.mpr (sub_nonneg.mpr ha.2.le)))).2 p).comp
      (r - a) ((hasDerivAt_id (r - a)).add_const a)).add_const (ε : ℝ)
    have HD : HasDerivAt (fun τ => U τ p) (laplacian (LeviCivita g) g (w r) p) (r - a) := by
      simpa only [hrr, Function.comp_apply, id_eq, mul_one] using Heq
    have hl := (HD.log (hpos _ _).ne').deriv
    have hgg := metric_inner_self_nonneg g p (gradientFun g (fun y => log (U (r - a) y)) p)
    unfold liYauQuantity at hly
    rw [hl, hfour] at hly
    norm_num only [Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] at hly
    have Hterm := mul_nonneg (sub_nonneg.mpr ha.2.le) hgg
    have ht' : -(r - a) * laplacian (LeviCivita g) g (w r) p / U (r - a) p ≤ 2 := by
      rw [neg_mul, neg_div, mul_div_assoc]
      linarith only [hly, Hterm]
    have ht'' := (div_le_iff₀ (hpos _ _)).mp ht'
    change -(r - a) * laplacian (LeviCivita g) g (w r) p ≤
      2 * (w (r - a + a) p + (a - s)) at ht''
    rw [hrr] at ht''
    linarith only [ht'']
  have hc : Continuous (fun a : ℝ => 2 * (w r p + (a - s)) +
      (r - a) * laplacian (LeviCivita g) g (w r) p) := by fun_prop
  have hlim := ge_of_tendsto
    (hc.continuousAt (x := (s : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ a in 𝓝[>] (s : ℝ), 0 ≤ 2 * (w r p + (a - s)) +
      (r - a) * laplacian (LeviCivita g) g (w r) p by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.1)]
          with a ha ha'
        exact H a ⟨ha, ha'⟩)
  simpa only [sub_self, add_zero] using hlim

end
end BryantBlueprint.SphericalEnd
