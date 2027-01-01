/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussLevel
import DifferentialGeometry.Geometry.Metric.Sphere.Round.ProjectedConnection
import DifferentialGeometry.Geometry.Measure.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # Two-sided growth of the Riemannian area of the actual potential levels -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold InnerProductSpace ENNReal
namespace BryantBlueprint.NormalEndChart
private abbrev V := Euc 4
private abbrev S := sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp [V]⟩
private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The angular parametrization covers precisely the physical level set. -/
theorem range_levelSphereMap_eq {s : ℝ} (hs : C.start < s) :
    range (C.levelSphereMap s) = {p | f p = s} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact C.potential_ray hs (norm_eq_of_mem_sphere q)
  · intro hp
    have hfs : f p = s := hp
    have ht : p ∈ C.chart.target := by
      rw [C.target_eq]
      change C.start < f p
      rwa [hfs]
    let x := C.chart.symm p
    have hx : x ∈ C.chart.source := C.chart.map_target ht
    have hnorm : ‖x‖ = s :=
      (C.potential_eq _ hx).symm.trans ((congrArg f (C.chart.right_inv ht)).trans hfs)
    have hxpos : 0 < ‖x‖ := hnorm ▸ C.start_pos.trans hs
    let q : S := ⟨radialDirection x, by simpa using norm_radialDirection hxpos⟩
    refine ⟨q, ?_⟩
    change C.chart (s • radialDirection x) = p
    rw [← hnorm, norm_smul_radialDirection (hnorm ▸ C.start_pos.trans hs)]
    exact C.chart.right_inv ht

/-- Uniform comparison of the actual transported link metric with the round metric.
The comparison uses the pointwise angular estimate with error one half. -/
theorem UniformRoundLimit.eventually_level_comparison (hr : C.UniformRoundLimit) :
    ∀ᶠ s : ℝ in atTop, ∀ q : S, ∀ v : TangentSpace (𝓡 3) q,
      (roundMetric (E := V) (n := 3)).inner q v v / 2 ≤ (C.normalizedLevelMetric s).inner q v v ∧
      (C.normalizedLevelMetric s).inner q v v ≤
        2 * (roundMetric (E := V) (n := 3)).inner q v v := by
  filter_upwards [hr (1/2) (by norm_num),eventually_gt_atTop C.start] with s h hs
  intro q v
  let z := dIncl (n := 3) q v
  have hz : angularPart (q : V) z = z := by
    have hperp : ⟪(q : V), z⟫_ℝ = 0 := by
      change ⟪(q : V), dIncl (n := 3) q v⟫_ℝ = 0
      rw [← dInclEquiv_coe (n := 3) q]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (dInclEquiv (n := 3) q v).property
    simp [angularPart,hperp]
  have hh := h q (norm_eq_of_mem_sphere q) z z
  have he : C.angularForm s (q : V) z z / (4*s) = (C.normalizedLevelMetric s).inner q v v := by
    rw [C.normalizedLevelMetric_inner hs,angularForm,hz]
    change s^2 * C.gram _ z z / (4*s) = _
    field_simp [(C.start_pos.trans hs).ne']
    rfl
  rw [he,hz,real_inner_self_eq_norm_sq] at hh
  rw [roundMetric_inner,real_inner_self_eq_norm_sq]
  change ‖z‖^2 / 2 ≤ _ ∧ _ ≤ 2*‖z‖^2
  constructor <;> nlinarith [abs_le.mp hh, sq_nonneg ‖z‖]

private theorem level_scale_volume (h : SmoothRiemannianMetric (𝓡 3) S) {c : ℝ} (hc : 0 < c) :
    (riemannianVolumeMeasure (𝓡 3) S (scaleMetric c hc h)).real univ =
      (Real.sqrt c)^3 * (riemannianVolumeMeasure (𝓡 3) S h).real univ := by
  rw [measureReal_def,volume_scale_apply,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),finrank_euclideanSpace_fin]
  rfl

/-- The Riemannian three-volume of the entire induced level grows as s to
the power three halves, with positive uniform lower and upper constants. -/
theorem UniformRoundLimit.level_area_three_halves (hr : C.UniformRoundLimit) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ hs : C.start < s,
      c * s ^ (3 / 2 : ℝ) ≤
        (riemannianVolumeMeasure (𝓡 3) S (C.inducedLevelMetric ⟨s, hs⟩)).real univ ∧
      (riemannianVolumeMeasure (𝓡 3) S (C.inducedLevelMetric ⟨s, hs⟩)).real univ ≤
        K * s ^ (3 / 2 : ℝ) := by
  let h := roundMetric (E := V) (n := 3)
  let m (G : SmoothRiemannianMetric (𝓡 3) S) := riemannianVolumeMeasure (𝓡 3) S G
  let (G : SmoothRiemannianMetric (𝓡 3) S) : IsFiniteMeasure (m G) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace G
  let : Nonempty S := ⟨⟨north, by simp⟩⟩
  let : (m h).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hv : 0 < (m h).real univ := ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne'
    (measure_ne_top _ _)
  let A := Real.sqrt (2 ^ (3 : ℕ))
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨8*(m h).real univ/A, by positivity, 8*A*(m h).real univ, by positivity, ?_⟩
  filter_upwards [hr.eventually_level_comparison C] with s hcmp hs
  let G := C.normalizedLevelMetric s
  have h₁ := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le G h
    (by norm_num : 0 < (2:ℝ)) MeasurableSet.univ (fun x _ v => by linarith [(hcmp x v).1])
  have h₂ := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le h G
    (by norm_num : 0 < (2:ℝ)) MeasurableSet.univ (fun x _ v => (hcmp x v).2)
  have tr (G H : SmoothRiemannianMetric (𝓡 3) S)
      (hv : m G univ ≤ ENNReal.ofReal A * m H univ) :
      (m G).real univ ≤ A * (m H).real univ := by
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hA.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hv
  have hlo := tr h G (by simpa only [finrank_euclideanSpace_fin] using h₁)
  have hup := tr G h (by simpa only [finrank_euclideanSpace_fin] using h₂)
  have hs₀ := (C.start_pos.trans hs).le
  have hpow : (Real.sqrt (4*s))^3 = 8 * s^(3/2:ℝ) := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),Real.sqrt_eq_rpow s, mul_pow,
      ← Real.rpow_mul_natCast hs₀]
    norm_num
  rw [inducedLevelMetric,level_scale_volume,hpow]
  change _ ≤ 8*s^(3/2:ℝ)*(m G).real univ ∧ 8*s^(3/2:ℝ)*(m G).real univ ≤ _
  constructor
  · have hh := (div_le_iff₀ hA).mpr (by linarith : (m h).real univ ≤ (m G).real univ*A)
    calc
      _ = 8*s^(3/2:ℝ)*((m h).real univ/A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  · calc
      _ ≤ 8*s^(3/2:ℝ)*(A*(m h).real univ) := mul_le_mul_of_nonneg_left hup (by positivity)
      _ = _ := by ring

end BryantBlueprint.NormalEndChart
