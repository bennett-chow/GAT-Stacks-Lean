/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandCoordinates
import RicciFlow.Geometry.Metric.Convergence.OrthonormalCoordinates
import RicciFlow.Analysis.Calculus.ContinuousBilinearVariation

/-! # A uniform spatial coordinate frame for all round times near a given negative time -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
private abbrev V := Euc 4
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ, ℝ)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- The polar-coordinate tensor of the cylinder at different times varies affinely
in the earlier time, including across the entire height range of the polar chart. -/
theorem polar_metric_coefficients_affine (t : Iio (0 : ℝ)) (y : V) :
    let B := fun s =>
      pullbackMetricCoefficients (cylinderSliceMetric s) roundPolarDiffeomorph.symm y
    B t = (-(t : ℝ) - 1) • (B ⟨-2, by norm_num⟩ - B ⟨-1, by norm_num⟩) +
      B ⟨-1, by norm_num⟩ := by
  intro B
  ext v w
  let x := roundPolarDiffeomorph.symm y
  let D := mfderiv (𝓡 4) Ic roundPolarDiffeomorph.symm y
  change (cylinderSliceMetric t).inner x (D v) (D w) =
    (-(t : ℝ)-1)*((cylinderSliceMetric ⟨-2, by norm_num⟩).inner x (D v) (D w) -
      (cylinderSliceMetric ⟨-1, by norm_num⟩).inner x (D v) (D w)) +
        (cylinderSliceMetric ⟨-1, by norm_num⟩).inner x (D v) (D w)
  simp only [cylinderSliceMetric_inner]
  ring

/-- A single frame, radius and time tolerance work throughout the coordinate ball.
Recentering the cylindrical marking first makes this independent of the axial position. -/
theorem exists_calibrated_round_heat_coordinates (t : Iio (0 : ℝ)) (q : RoundLink)
    {η : ℝ} (hη : 0 < η) :
    let p := roundPolarMap (q, 0)
    ∃ (L : V ≃L[ℝ] V) (d : ℝ), 0 < d ∧ closedBall p d ⊆ roundBandOpen (-1) 1 ∧
      ∀ (s : Iio (0 : ℝ)), |(s : ℝ) - t| < d → ∀ y ∈ closedBall p d, ∀ v : V,
        let z := pullbackMetricCoefficients (cylinderSliceMetric s) roundPolarDiffeomorph.symm y
        (1 - η) * ‖v‖ ^ 2 ≤ z (L v) (L v) ∧ z (L v) (L v) ≤ (1 + η) * ‖v‖ ^ 2 := by
  intro p
  let U := roundBandOpen (-1) 1
  have hp : p ∈ U := ⟨(q,0),⟨mem_univ _,by norm_num⟩,rfl⟩
  let y₀ : U := ⟨p,hp⟩
  let L : V ≃L[ℝ] V := normalFrame (roundBandMetric t (-1) 1) y₀
  let B (s : Iio (0 : ℝ)) (y : V) :=
    pullbackMetricCoefficients (cylinderSliceMetric s) roundPolarDiffeomorph.symm y
  have hframe (v : V) : B t p (L v) (L v) = ‖v‖^2 := by
    have h := normalFrame_inner (roundBandMetric t (-1) 1) y₀ v v
    unfold roundBandMetric at h
    rw [localPullMetric_inner,mfderiv_restrict_open,real_inner_self_eq_norm_sq] at h
    exact h
  have hsp (s : Iio (0:ℝ)) : ContinuousAt (B s) p :=
    ((contDiffOn_pullback_metric_coefficients (cylinderSliceMetric s) U.isOpen
      (fun x hx => ((roundBandInverse_isLocalDiffeomorphOn (-1) 1 ⟨x,hx⟩).contMDiffAt
        ).contMDiffWithinAt)).continuousOn.continuousAt (U.isOpen.mem_nhds hp))
  let γ := min (η/4) (1/4:ℝ)
  have hγ : 0 < γ := lt_min (by positivity) (by norm_num)
  have hg1 : γ ≤ 1/4 := min_le_right _ _
  have hgη : γ ≤ η/4 := min_le_left _ _
  let M := ‖(L : V →L[ℝ] V)‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  have htol : 0 < γ/M^2 := div_pos hγ (sq_pos_of_pos hM)
  have hnear := RicciFlow.Analysis.eventually_bilinear_variation (hsp t) htol
  obtain ⟨a,ha,hd⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨b,hb,hu⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hp)
  let d := min (min a b / 2) (γ * (-(t:ℝ)))
  have hd₀ : 0 < d := lt_min (div_pos (lt_min ha hb) (by norm_num))
    (mul_pos hγ (neg_pos.mpr t.2))
  have hda : d < a := (min_le_left _ _).trans_lt (by linarith [min_le_left a b])
  have hdb : d < b := (min_le_left _ _).trans_lt (by linarith [min_le_right a b])
  refine ⟨L,d,hd₀,(closedBall_subset_ball hdb).trans hu,?_⟩
  intro s hs y hy v z
  have hy' : dist y p < a := (mem_closedBall.mp hy).trans_lt hda
  have hLv : ‖L v‖ ≤ M*‖v‖ := ((L : V →L[ℝ] V).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg v))
  have habs := (hd (show y ∈ ball p a from hy') (L v) (L v)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hLv htol.le) hLv
      (norm_nonneg _) (mul_nonneg htol.le (by positivity)))
  rw [hframe,show γ/M^2*(M*‖v‖)*(M*‖v‖) = γ*‖v‖^2 by field_simp] at habs
  obtain ⟨h₁,h₂⟩ := abs_le.mp habs
  let x := roundPolarDiffeomorph.symm y
  let w : TangentSpace Ic x := mfderiv (𝓡 4) Ic roundPolarDiffeomorph.symm y (L v)
  let A := (roundMetric (E := V) (n := 3)).inner x.1 w.1 w.1
  have hA : 0 ≤ A := metric_inner_self_nonneg _ _ _
  have hB (t' : Iio (0:ℝ)) : B t' y (L v) (L v) = (-4*(t':ℝ))*A + w.2^2 :=
    (cylinderSliceMetric_inner t' x w w).trans (by dsimp [A]; ring)
  obtain ⟨ht1,ht2⟩ := abs_lt.mp (hs.trans_le (min_le_right _ _))
  have htl : (1-γ)*(-4*(t:ℝ)) ≤ -4*(s:ℝ) := by linarith
  have htu : -4*(s:ℝ) ≤ (1+γ)*(-4*(t:ℝ)) := by linarith
  have hbaseL : (1-γ)*‖v‖^2 ≤ B t y (L v) (L v) := by linarith
  have hbaseU : B t y (L v) (L v) ≤ (1+γ)*‖v‖^2 := by linarith
  have htimeL : (1-γ)*B t y (L v) (L v) ≤ B s y (L v) (L v) := by
    rw [hB,hB]; nlinarith only [mul_le_mul_of_nonneg_right htl hA,mul_nonneg hγ.le (sq_nonneg w.2)]
  have htimeU : B s y (L v) (L v) ≤ (1+γ)*B t y (L v) (L v) := by
    rw [hB,hB]; nlinarith only [mul_le_mul_of_nonneg_right htu hA,mul_nonneg hγ.le (sq_nonneg w.2)]
  have hLL : 1-η ≤ (1-γ)*(1-γ) := by nlinarith [sq_nonneg γ]
  have hUU : (1+γ)*(1+γ) ≤ 1+η := by nlinarith [mul_le_mul_of_nonneg_left hg1 hγ.le]
  constructor
  · apply (le_trans (mul_le_mul_of_nonneg_right hLL (sq_nonneg ‖v‖)) ?_).trans htimeL
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbaseL (by linarith)
  · apply htimeU.trans ((mul_le_mul_of_nonneg_left hbaseU (by linarith)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hUU (sq_nonneg ‖v‖)
end BryantBlueprint.SphericalEnd
