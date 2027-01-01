/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartUniformChartRiemannianChildren
import RicciFlow.Geometry.Exponential.JacobiGradientOscillation
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity

/-! # Normal-coordinate oscillation of a gradient-bounded function

Proof of `SliceChartNormalOscillationStatement`. For `F(v) = f(exp_x(L v))`,
`DF(v) w = df(J(1))`, where `J` is the Jacobi field along `t ↦ exp_x(t L v)` with
`J(0) = 0` and `J'(0) = L w`. The estimate
`|df(J(1)) - df_x(L w)| ≤ e (2 B |v| + A κ) |w|` of
`RicciFlow.Geometry.JacobiGradient.intrinsicJacobi_gradient_endpoint_sub_le`,
with `A = |K|`, `B = |K| / r` and `κ = 2 |v|² / r²`, vanishes at `v = 0` and is at most
`θ |w|` for `|v| < ρ₁ r`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The numerical step: `e (2 K a / r + 2 K a² / r²) ≤ θ` when `a < min (1/2) (θ/(9K+1)) r`. -/
private theorem osc_numeric {K θ r a : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha : a < min (1 / 2) (θ / (9 * K + 1)) * r) :
    Real.exp 1 * (2 * (K / r) * a + K * (2 * r⁻¹ ^ 2 * a ^ 2)) ≤ θ := by
  set s : ℝ := a / r with hsdef
  have hs0 : 0 ≤ s := div_nonneg ha0 hr.le
  have has : a = s * r := by rw [hsdef]; field_simp
  have hsρ : s < min (1 / 2) (θ / (9 * K + 1)) := by
    rw [hsdef, div_lt_iff₀ hr]; exact ha
  have hs1 : s ≤ 1 / 2 := (hsρ.trans_le (min_le_left _ _)).le
  have hs2 : s ≤ θ / (9 * K + 1) := (hsρ.trans_le (min_le_right _ _)).le
  have h9 : 0 < 9 * K + 1 := by linarith
  have hKs : 9 * K * s ≤ θ := by
    have h := (le_div_iff₀ h9).mp hs2
    nlinarith [mul_nonneg hK hs0]
  have heq : 2 * (K / r) * a + K * (2 * r⁻¹ ^ 2 * a ^ 2) = K * (2 * s + 2 * s ^ 2) := by
    rw [has]; field_simp
  rw [heq]
  have he : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hinner : 0 ≤ K * (2 * s + 2 * s ^ 2) := by positivity
  have hbound : K * (2 * s + 2 * s ^ 2) ≤ 3 * K * s := by nlinarith [mul_nonneg hK hs0]
  calc Real.exp 1 * (K * (2 * s + 2 * s ^ 2)) ≤ 3 * (K * (2 * s + 2 * s ^ 2)) :=
        mul_le_mul_of_nonneg_right he hinner
    _ ≤ 3 * (3 * K * s) := by linarith
    _ = 9 * K * s := by ring
    _ ≤ θ := hKs

theorem sliceChartNormalOscillation : SliceChartNormalOscillationStatement.{u, uE} := by
  intro K θ hθ
  set K' : ℝ := |K| with hK'def
  have hK' : 0 ≤ K' := abs_nonneg K
  refine ⟨min (1 / 2) (θ / (9 * K' + 1)), lt_min (by norm_num) (div_pos hθ (by positivity)), ?_⟩
  intro E _ _ _ hE M _ _ _ _ _ _ g x r hr hRm L hL f hf hfb v hv
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hE]; norm_num⟩
  let : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, E) p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M => TangentSpace 𝓘(ℝ, E) p) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M).toPseudoEMetricSpace
  let : CompleteSpace M := inferInstance
  have hc : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g :=
    fun p w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g p w
  set ρ₁ : ℝ := min (1 / 2) (θ / (9 * K' + 1)) with hρ₁def
  have hρ₁ : ρ₁ ≤ 1 / 2 := min_le_left _ _
  set F : EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun v => f (expMap g x (show TangentSpace 𝓘(ℝ, E) x from L v)) with hFdef
  have hFeq : F = fun v => f (expMapIntrinsic (I := 𝓘(ℝ, E)) g hc x (L v)) := by
    funext v
    simp only [F, expMap_eq_expMapIntrinsic g hc]
  have hFsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ F := by
    rw [hFeq]
    exact hf.comp ((intrinsicFiber_smooth (I := 𝓘(ℝ, E)) g hc x).comp L.contDiff.contMDiff)
  have hFdiff : ∀ v', DifferentiableAt ℝ F v' := fun v' =>
    (contMDiff_iff_contDiff.mp hFsmooth).differentiable (by simp) v'
  -- the derivative is the gradient along the Jacobi field
  have hderiv : ∀ v' w : EuclideanSpace ℝ (Fin 4), fderiv ℝ F v' w =
      @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f
        (intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') 1)
        (intrinsicJacobi (I := 𝓘(ℝ, E)) g hc x (L v') (L w) 1)) := by
    intro v' w
    set c : ℝ → M := fun s => intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x
      ((L v' : TangentSpace 𝓘(ℝ, E) x) + s • (L w : TangentSpace 𝓘(ℝ, E) x)) 1 with hcdef
    have hcsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c := by
      have haff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ => (L v' : E) + s • (L w : E)) :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
      exact (intrinsicFiber_smooth (I := 𝓘(ℝ, E)) g hc x).comp haff
    have hcF : (fun s : ℝ => F (v' + s • w)) = fun s => f (c s) := by
      funext s
      rw [hFeq]
      simp only [c, map_add, map_smul]
      rfl
    have hline : HasDerivAt (fun s : ℝ => v' + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v'
    have h1 : HasDerivAt (fun s : ℝ => F (v' + s • w)) (fderiv ℝ F v' w) 0 :=
      (hFdiff v').hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [← h1.deriv, hcF]
    change fderiv ℝ (f ∘ c) 0 1 = _
    have hm : fderiv ℝ (f ∘ c) 0 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ c) 0 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hm, mfderiv_comp_apply (0 : ℝ) (hf.mdifferentiableAt (by simp))
      (hcsmooth.mdifferentiableAt (by simp))]
    have hc0 : c 0 = intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') 1 := by
      exact congrArg (fun z : E => intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x z 1)
        (by simp : (L v' : E) + (0 : ℝ) • (L w : E) = L v')
    rw [hc0]
    rfl
  have hsqrtL : ∀ v' : EuclideanSpace ℝ (Fin 4), Real.sqrt (g.inner x (L v') (L v')) = ‖v'‖ :=
    fun v' => by rw [hL v', Real.sqrt_sq (norm_nonneg _)]
  have hcard : Real.sqrt (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) = 2 := by
    rw [Fintype.card_fin, hE, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρr : ρ₁ * r ≤ r / 2 := by nlinarith
  have hpt : ∀ v' : EuclideanSpace ℝ (Fin 4), ‖v'‖ < ρ₁ * r → ∀ w : EuclideanSpace ℝ (Fin 4),
      |fderiv ℝ F v' w - @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (L w))| ≤
        Real.exp 1 * (2 * (K' / r) * ‖v'‖ + K' * (2 * r⁻¹ ^ 2 * ‖v'‖ ^ 2)) * ‖w‖ := by
    intro v' hv' w
    have hv'r : ‖v'‖ < r := by linarith
    have hdist : ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianEDistOf g x (intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') t) <
          ENNReal.ofReal r := by
      intro t ht
      have h := intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hc x (L v')
        (s := 0) (t := t) ht.1
      have hz : intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') 0 = x :=
        intrinsicGeodesic_zero (I := 𝓘(ℝ, E)) g hc x (L v')
      rw [hz, sub_zero, hsqrtL] at h
      change riemannianEDist 𝓘(ℝ, E) x _ < _
      refine h.trans_lt ?_
      rw [ENNReal.ofReal_lt_ofReal_iff hr]
      calc ‖v'‖ * t ≤ ‖v'‖ * 1 := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
        _ = ‖v'‖ := mul_one _
        _ < r := hv'r
    have hRm' : IntrinsicRm04Bound (I := 𝓘(ℝ, E)) g hc x (L v') (r⁻¹ ^ 2) := by
      intro t ht
      have h0 : curvCovDeriv (I := 𝓘(ℝ, E)) (M := M) g 0 =
          metricRm04 (I := 𝓘(ℝ, E)) (M := M) g := rfl
      have hb := hRm _ (hdist t (Ico_subset_Icc_self ht))
      rw [curvDerivNorm, curvDerivNormSq, h0, metricRm04_apply] at hb
      exact hb
    have hgrad : ∀ t ∈ Icc (0 : ℝ) 1,
        Real.sqrt (g.inner (intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') t)
          (gradFun g f (intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') t))
          (gradFun g f (intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') t))) ≤ K' := by
      intro t ht
      have h := (hfb _ (hdist t ht)).1
      calc _ ≤ Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt h
        _ = K' := Real.sqrt_sq_eq_abs K
    have hhess : ∀ t ∈ Icc (0 : ℝ) 1,
        Real.sqrt (Tensor0SBundle.normSq0S g (intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') t) 2
          (hessTensorAt g f (intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x (L v') t))) ≤ K' / r := by
      intro t ht
      have h := (hfb _ (hdist t ht)).2
      calc _ ≤ Real.sqrt ((K / r) ^ 2) := Real.sqrt_le_sqrt h
        _ = K' / r := by rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
    have hκ : Real.sqrt (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * r⁻¹ ^ 2 *
        g.inner x (L v') (L v') ≤ 1 := by
      rw [hcard, hL v']
      have hq : ‖v'‖ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
      have hq0 : 0 ≤ ‖v'‖ / r := div_nonneg (norm_nonneg _) hr.le
      have heq : 2 * r⁻¹ ^ 2 * ‖v'‖ ^ 2 = 2 * (‖v'‖ / r) ^ 2 := by field_simp
      rw [heq]
      nlinarith
    have hmain := RicciFlow.Geometry.JacobiGradient.intrinsicJacobi_gradient_endpoint_sub_le
      (I := 𝓘(ℝ, E)) g hc x (L v') (L w) hf (A := K') (B := K' / r) (R := r⁻¹ ^ 2) hK'
      (by positivity) (by positivity) hRm' hκ hgrad hhess
    rw [hcard, hsqrtL v', hsqrtL w, hL v'] at hmain
    rw [hderiv v' w]
    exact hmain
  have hv' : ‖v‖ < ρ₁ * r := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 4))‖ < ρ₁ * r := by
    rw [norm_zero]; exact mul_pos (lt_min (by norm_num) (div_pos hθ (by positivity))) hr
  refine ⟨hFdiff v, ContinuousLinearMap.opNorm_le_bound _ hθ.le (fun w => ?_)⟩
  set m : ℝ := @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (L w)) with hmdef
  have hA := hpt v hv' w
  have hz : Real.exp 1 * (2 * (K' / r) * ‖(0 : EuclideanSpace ℝ (Fin 4))‖ +
      K' * (2 * r⁻¹ ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin 4))‖ ^ 2)) * ‖w‖ = 0 := by simp
  have hB := (hpt 0 h0 w).trans_eq hz
  have hnum := osc_numeric hK' hr (norm_nonneg v) hv'
  rw [sub_apply, Real.norm_eq_abs]
  calc |fderiv ℝ F v w - fderiv ℝ F 0 w| =
        |(fderiv ℝ F v w - m) - (fderiv ℝ F 0 w - m)| := by ring_nf
    _ ≤ |fderiv ℝ F v w - m| + |fderiv ℝ F 0 w - m| := abs_sub _ _
    _ ≤ Real.exp 1 * (2 * (K' / r) * ‖v‖ + K' * (2 * r⁻¹ ^ 2 * ‖v‖ ^ 2)) * ‖w‖ + 0 :=
        add_le_add hA hB
    _ ≤ θ * ‖w‖ := by
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right hnum (norm_nonneg w)

end RicciFlow.Bamler.Structure
