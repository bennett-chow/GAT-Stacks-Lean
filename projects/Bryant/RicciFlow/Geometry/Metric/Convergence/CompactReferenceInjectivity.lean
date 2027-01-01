/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.CompactFixedManifold
import RicciFlow.Geometry.Measure.CompactBallFloor
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local

/-! # Intrinsic injectivity in a compact family comparable with a reference metric -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Measure Geometry.Curvature PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
universe u
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Global quadratic comparison to one compact metric and an intrinsic curvature
bound give a positive uniform injectivity radius on all sufficiently late stages.
The proof uses Cheeger–Gromov–Taylor at a fixed physical radius. -/
theorem exists_uniform_injectivity_of_compact_reference (h : SmoothRiemannianMetric I M)
    (g : ℕ → SmoothRiemannianMetric I M) (p : M)
    (hquad : ∀ᶠ i in atTop, ∀ x (v : TangentSpace I x),
      h.inner x v v ≤ 4 * (g i).inner x v v ∧ (g i).inner x v v ≤ 4 * h.inner x v v)
    {K : ℝ} (hK : 0 ≤ K) (hcurv : ∀ᶠ i in atTop, ∀ x, curvDerivNorm 0 (g i) x ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ x,
      HasInjRadiusAt ((fixedPointedMetricSequence g p).obj i) x η := by
  let d := Module.finrank ℝ E
  let r : ℝ := 1/(K+1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hK' : K ≤ r⁻¹^2 := by
    simp only [r,one_div,inv_inv]
    nlinarith [sq_nonneg K]
  let c : ℝ := Real.sqrt (4^d)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨b,hb,hvol⟩ := exists_pos_le_compact_ball_volume h (half_pos hr)
  let κ := b / (c*r^d)
  have hκ : 0 < κ := div_pos hb (mul_pos hc (pow_pos hr _))
  obtain ⟨ι,hι,hcgt⟩ := local_metric_injectivity.{u} (I := I) hκ
  refine ⟨ι*r,mul_pos hι hr,?_⟩
  filter_upwards [hquad,hcurv] with i hq hKbound
  intro x
  have hvol' := riemannianVolumeMeasure_ball_le_of_inner_bounds h (g i)
    (C := 4) (D := 4) (by norm_num) (by norm_num) x (r/2)
    (fun y _ v => (hq y v).1) (fun y v => (hq y v).2)
  rw [show Real.sqrt 4 * (r/2) = r by norm_num; ring] at hvol'
  have hb' := (hvol x).trans hvol'
  have hcκ : c*(κ*r^d) = b := by
    dsimp [κ]
    field_simp
  rw [← hcκ,ENNReal.ofReal_mul hc.le] at hb'
  have hvolume := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp hb'
  apply hasInjRadiusAt_of_expMap_injOn _ x (mul_pos hι hr)
  apply hcgt M (g i) (RiemannianMetricComplete.of_compact _) x r hr _ hvolume
  intro y _
  have h := (Real.sqrt_le_iff.mp (hKbound y)).2
  change Tensor0SBundle.normSq0S (g i) y 4 (metricRm04At (g i) y) ≤ K^2 at h
  calc
    _ ≤ r^4*(r⁻¹^2)^2 := mul_le_mul_of_nonneg_left
      (h.trans (pow_le_pow_left₀ hK hK' 2)) (by positivity)
    _ = 1 := by field_simp

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
/-- The upper quadratic comparison controls all intrinsic radii from the original
basepoint against the same fixed compact reference. -/
theorem exists_uniform_radius_of_compact_reference (h : SmoothRiemannianMetric I M)
    (g : ℕ → SmoothRiemannianMetric I M) (p : M)
    (hup : ∀ᶠ i in atTop, ∀ x (v : TangentSpace I x), (g i).inner x v v ≤ 4 * h.inner x v v) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in atTop, ∀ x, riemannianEDistOf (g i) p x ≤ ENNReal.ofReal R := by
  have hcont := Geometry.Riemannian.continuous_riemannianEDist h p
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn ⟨p,mem_univ _⟩ hcont.continuousOn
  let r := riemannianEDistOf h p q
  refine ⟨Real.sqrt 4 * r.toReal,mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg,?_⟩
  filter_upwards [hup] with i hi x
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)]
  exact (edistOf_le_of_quad h (g i) (by norm_num : (0:ℝ) < 4) hi p x).trans
    (mul_le_mul' le_rfl (hq (mem_univ x)))

/-- Uniform comparison of quadratic forms to the same compact reference metric, together
with stagewise bounds at every intrinsic curvature order, produces one global gauge and
one smooth limit metric on the original manifold. -/
theorem exists_global_gauge_of_compact_reference (h : SmoothRiemannianMetric I M)
    (g : ℕ → SmoothRiemannianMetric I M) (p : M)
    (hquad : ∀ᶠ i in atTop, ∀ x (v : TangentSpace I x),
      h.inner x v v ≤ 4 * (g i).inner x v v ∧ (g i).inner x v v ≤ 4 * h.inner x v v)
    (hjets : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x, curvDerivNorm k (g i) x ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : SmoothRiemannianMetric I M,
      ∃ Φ : ℕ → (M ≃ₘ⟮I,I⟯ M), (∀ i, Φ i p = p) ∧
        MetricCInfConvergenceOnCompacts (fun i => Diffeomorph.pullbackMetricCross
          (g (σ i)) (Φ i)) q q := by
  obtain ⟨K,hK,hK'⟩ := hjets 0
  obtain ⟨η,hη,hi⟩ := exists_uniform_injectivity_of_compact_reference h g p hquad hK hK'
  obtain ⟨R,hR,hr⟩ := exists_uniform_radius_of_compact_reference h g p
    (hquad.mono fun _ hx y v => (hx y v).2)
  exact exists_global_convergent_reparametrization g p hR hη hr hi hjets

end DifferentialGeometry.CheegerGromovCompactness
