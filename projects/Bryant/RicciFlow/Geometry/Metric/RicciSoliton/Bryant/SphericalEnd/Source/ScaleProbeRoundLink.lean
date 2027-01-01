/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.RadialLog
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-! # Intrinsic distance and angular distance on a round sphere

For the lower bound take a minimizing initial velocity in Hopf--Rinow
and evaluate the ambient inner product using Qin's great-circle formula.
For the upper bound the explicit radial logarithm gives a competing
geodesic. The two arguments use the metric induced by the round tensor.
-/
open Set Metric Manifold Bundle MeasureTheory Real
open DifferentialGeometry DifferentialGeometry.Geometry Module
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped NNReal ENNReal Topology Manifold ContDiff RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]
private abbrev S (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private local instance : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [finrank_euclideanSpace_fin]
  infer_instance

omit [FiniteDimensional ℝ E] [NeZero n] in
private theorem sqrt_round_speed (p : S E) (v : TangentSpace (𝓡 n) p) :
    √((roundMetric (E := E) (n := n)).inner p v v) = ‖dIncl (n := n) p v‖ := by
  change √(roundInner (n := n) p v v) = _
  rw [roundInner_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Exact round Riemannian distance off the antipodal cut locus. -/
theorem round_length_distance_eq_arccos_of_ne_antipode [ConnectedSpace (S E)]
    (p q : S E) (hq : q ≠ -p) :
    (riemannianEDistOf (I := 𝓡 n) (roundMetric (E := E) (n := n)) p q).toReal =
      arccos ⟪(p : E), (q : E)⟫ := by
  let G := roundMetric (E := E) (n := n)
  let : RiemannianBundle (TangentSpace (𝓡 n) : S E → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : S E → Type _) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace (S E) := .ofRiemannianMetric (𝓡 n) _
  let : IsRiemannianManifold (𝓡 n) (S E) := ⟨fun _ _ => rfl⟩
  have hN : Riemannian.IsMetricNorm G := Riemannian.isMetricNorm_of_riemannianBundle G
  rw [riemannianEDistOf_eq_riemannianEDist G hN]
  have hp : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  have hq' : ‖(q : E)‖ = 1 := norm_eq_of_mem_sphere q
  by_cases hpq : q = p
  · subst q
    rw [riemannianEDist_self, real_inner_self_eq_norm_sq, hp]
    simp
  have hl := round_exp_log_ne hN p q hq
  let vq : TangentSpace (𝓡 n) p := roundLog (n := n) p q
  have hvlen : √(G.inner p vq vq) =
      arccos ⟪(p : E), (q : E)⟫ := by
    have hspeed := sqrt_round_speed p vq
    apply hspeed.trans
    change ‖dIncl (n := n) p (roundLog (n := n) p q)‖ = _
    rw [roundLog_val]
    exact radialLog_norm hp hq' (fun h => hpq (Subtype.ext h)) (fun h => hq (Subtype.ext h))
  apply le_antisymm
  · have h := intrinsicGeodesic_riemannianEDist_le (I := 𝓡 n) G hN p
      vq (s := 0) (t := 1) (by norm_num)
    rw [intrinsicGeodesic_zero, ← expMapIntrinsic_def, hl, hvlen, sub_zero, mul_one] at h
    simpa [ENNReal.toReal_ofReal (arccos_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  · obtain ⟨v, hev, hlen⟩ := hopf_rinow_expMapIntrinsic_surjective_minimizing
      (I := 𝓡 n) G hN p q
    have hz : v ≠ 0 := by
      intro hv
      rw [hv, expMapIntrinsic_zero] at hev
      exact hpq hev.symm
    let r := ‖dIncl (n := n) p v‖
    have hr : 0 < r := norm_pos_iff.mpr (dIncl_ne_zero hz)
    let w := r⁻¹ • v
    have hw : ‖dIncl (n := n) p w‖ = 1 := by
      rw [show dIncl (n := n) p w = r⁻¹ • dIncl (n := n) p v from map_smul ..,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    have hrv : r • w = v := by rw [show r • w = (r * r⁻¹) • v from smul_smul ..,
      mul_inv_cancel₀ hr.ne', one_smul]
    have hqv := round_exp_val hN p w hw r
    rw [hrv, hev] at hqv
    have hinner : ⟪(p : E), (q : E)⟫ = cos r := by
      rw [hqv, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hp, dIncl_orth]
      ring
    rw [← hlen, sqrt_round_speed, hinner]
    by_cases hrπ : r ≤ Real.pi
    · exact (arccos_cos hr.le hrπ).le
    · exact (arccos_le_pi _).trans (le_of_not_ge hrπ)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The arccosine formula extends to antipodes by continuity. -/
theorem round_length_distance_eq_arccos [ConnectedSpace (S E)] (p q : S E) :
    (riemannianEDistOf (I := 𝓡 n) (roundMetric (E := E) (n := n)) p q).toReal =
      arccos ⟪(p : E), (q : E)⟫ := by
  let G := roundMetric (E := E) (n := n)
  let : Nontrivial (S E) := ⟨⟨p, -p, ne_neg_of_mem_unit_sphere ℝ p⟩⟩
  have hF : Continuous fun x : S E => (riemannianEDistOf (I := 𝓡 n) G p x).toReal := by
    let : RiemannianBundle (TangentSpace (𝓡 n) : S E → Type _) := ⟨G.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : S E → Type _) :=
      ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
    let : PseudoEMetricSpace (S E) := .ofRiemannianMetric (𝓡 n) _
    have hc : Continuous fun x => riemannianEDistOf (I := 𝓡 n) G p x :=
      continuous_const.edist continuous_id
    exact ENNReal.continuousOn_toReal.comp_continuous hc fun x => riemannianEDistOf_ne_top G p x
  have hA : Continuous fun x : S E => arccos ⟪(p : E), (x : E)⟫ :=
    Real.continuous_arccos.comp (continuous_const.inner continuous_subtype_val)
  have hEq : EqOn (fun x => (riemannianEDistOf (I := 𝓡 n) G p x).toReal)
      (fun x => arccos ⟪(p : E), (x : E)⟫) ({-p}ᶜ : Set (S E)) :=
    fun x hx => round_length_distance_eq_arccos_of_ne_antipode p x hx
  exact hEq.closure hF hA ((dense_compl_singleton (-p)) q)

end
end BryantBlueprint.SphericalEnd
