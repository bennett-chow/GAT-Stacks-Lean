/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.PotentialDistance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.StableTensor

/-! # Decay modulo Ricci in intrinsic geodesic distance

This is the distance-weighted form of Law's Proposition 3.5 and Lemma 3.7
for the smooth spherical end, with an arbitrary fixed origin.
-/

noncomputable section
open Filter Set Manifold MeasureTheory
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness BryantLaw
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem ratio_power_mul {d s : ℝ} (hd : 0 ≤ d) (hs : 0 < s) (a : ℝ) :
    (d / s) ^ a * s ^ a = d ^ a := by
  rw [Real.div_rpow hd hs.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs _).ne']

/-- With distance from any base point, half-power decay of a symmetric stationary
tensor gives every real decay order and a global exponentially weighted integral.
The Ricci coefficient is chosen before the order. -/
theorem NormalEndChart.stable_tensor_distance_decay_modulo_ricci (C : NormalEndChart g f)
    (hs : NormalizedSmoothSoliton g f) (he : IntrinsicSphericalEndEstimates C) (o : M)
    (H : Two) (hH : SteadyStabilityEquation g (-f) H)
    (hsym : ∀ y v w, H y (vec2 (I := I₄) v w) = H y (vec2 (I := I₄) w v)) :
    let d := fun y => (riemannianEDistOf g o y).toReal
    ∀ B ≥ 0, (∀ᶠ y in comap d atTop, √(normSq0S g y 2 (H y)) ≤ B * d y ^ (-(1 / 2 : ℝ))) →
    ∃ c : ℝ, let V := correctedStrain g H c
      (∀ a : ℝ, Tendsto (fun y => d y ^ a * √(normSq0S g y 2 (V y))) (comap d atTop) (𝓝 0)) ∧
      Integrable (fun y => Real.exp (f y) * normSq0S g y 2 (V y)) (riemannianVolumeMeasure I₄ M g)
      := by
  let d := fun y => (riemannianEDistOf g o y).toReal
  let L := comap (f : M → ℝ) atTop
  have hfilters : comap d atTop = L := hs.comap_intrinsicDistance_eq_potential o
  have heq : ∀ᶠ x in L∞, f (C.chart x) = ‖x‖ :=
    (tendsto_comap.eventually_gt_atTop C.start).mono fun x hx =>
      C.potential_eq x ((C.source_iff x).2 hx)
  have hchart : Tendsto C.chart L∞ L :=
    tendsto_comap_iff.mpr (tendsto_comap.congr' (heq.mono fun _ h => h.symm))
  have hr (a : ℝ) : Tendsto (fun y => (d y / f y) ^ a) L (𝓝 1) := by
    have h := C.intrinsic_distance_div_potential_tendsto_one hs he o
    simpa only [Real.one_rpow] using h.rpow_const (p := a) (Or.inl one_ne_zero)
  have hf : ∀ᶠ y : M in L, 0 < f y := tendsto_comap.eventually_gt_atTop 0
  intro _ B hB hdec
  change ∀ᶠ y in comap d atTop, _ at hdec
  rw [hfilters] at hdec
  let b : ℝ := -(1 / 2 : ℝ)
  have hhalf : ∀ᶠ y in L, √(normSq0S g y 2 (H y)) ≤ (B * 2) * (f y) ^ b := by
    filter_upwards [hdec,(hr b).eventually_le_const (by norm_num : (1 : ℝ) < 2),hf]
      with y hy hratio hpos
    apply hy.trans
    rw [← ratio_power_mul (d := d y) (s := f y) ENNReal.toReal_nonneg hpos b, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hB)
      (Real.rpow_nonneg hpos.le _)
  obtain ⟨c,hc⟩ := stable_tensor_rapid_decay_modulo_ricci C hs.toChart he.curvature he.uniform_round
    he.angular_jets he.scalar_leading H hH hsym (mul_nonneg hB (by norm_num : (0 : ℝ) ≤ 2))
    ((hchart.eventually hhalf).mp (heq.mono fun x hx h => hx ▸ h))
  let V := correctedStrain g H c
  have hV := steadyStabilityEquation_correctedStrain hs.toChart.soliton hH c
  obtain ⟨D,hD,hvol⟩ := he.volume_growth
  refine ⟨c,fun a => ?_,C.integrable_stable_tensor_of_rapid_decay hs he.curvature V hV hD hvol hc⟩
  change Tendsto (fun y => d y ^ a * √(normSq0S g y 2 (V y))) (comap d atTop) (𝓝 0)
  rw [hfilters]
  have hp : Tendsto (fun y => f y ^ a * √(normSq0S g y 2 (V y))) L (𝓝 0) := by
    apply C.tendsto_of_chart
    apply (C.all_real_decay_of_squared_powers V hc a).congr'
    filter_upwards [heq] with x hx
    rw [hx]
  have h := (hr a).mul hp
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hf] with y hy
  rw [← mul_assoc,ratio_power_mul ENNReal.toReal_nonneg hy]

end BryantBlueprint
