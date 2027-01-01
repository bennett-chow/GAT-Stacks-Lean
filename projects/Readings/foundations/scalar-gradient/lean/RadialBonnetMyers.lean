/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.LengthBound
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PathLength
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Diameter
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong

section
/-!
# Ricci curvature along one minimizing segment

We use the sine-field second variation in Hamilton, *Three-manifolds with
positive Ricci curvature*, Theorem 15.1. The ambient comparison library's
`bonnet_myers_length_le_of_ricci_bound` takes a lower Ricci bound on the whole
manifold. The parallel-frame and minimization interface, and the verification of
nonnegativity of the sine fields, follow its original proof (© 2026 the
DifferentialGeometry contributors, Apache 2.0, revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342). Here the bound is imposed on
the tangent to the geodesic segment.
-/

namespace RicciFlow.Geometry.Comparison

open MeasureTheory Set Real

private theorem integral_half_turn (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L)
    (hf : ∫ s in (0 : ℝ)..π, f s = π / 2) :
    ∫ t in (0 : ℝ)..L, f (π * t / L) = L / 2 := by
  have harg : ∀ t : ℝ, π * t / L = (π / L) * t := fun _ => by ring
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_left f (div_pos pi_pos hL).ne',
    mul_zero, div_mul_cancel₀ _ hL.ne', hf, smul_eq_mul]
  field_simp

/-- An index integral testing only the Ricci curvature sampled along the segment. -/
private theorem sine_index_upper {L m K : ℝ} (hL : 0 < L) (q : ℝ → ℝ)
    (hq : IntervalIntegrable q volume 0 L)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, m * K ≤ q t) :
    (∫ t in (0 : ℝ)..L,
      m * (π / L)^2 * cos (π * t / L)^2 - sin (π * t / L)^2 * q t) ≤
      m * (L / 2) * ((π / L)^2 - K) := by
  have hc : Continuous (fun t : ℝ => cos (π * t / L)^2) := by fun_prop
  have hs : Continuous (fun t : ℝ => sin (π * t / L)^2) := by fun_prop
  have hcos := hc.intervalIntegrable (μ := volume) 0 L
  have hsin := hs.intervalIntegrable (μ := volume) 0 L
  have left := (hcos.const_mul (m * (π / L)^2)).sub (hq.continuousOn_mul hs.continuousOn)
  have right := (hcos.const_mul (m * (π / L)^2)).sub (hsin.const_mul (m * K))
  have hcosInt : ∫ t in (0 : ℝ)..L, cos (π * t / L)^2 = L / 2 :=
    integral_half_turn (fun t => cos t ^ 2) hL (by simp [integral_cos_sq])
  have hsinInt : ∫ t in (0 : ℝ)..L, sin (π * t / L)^2 = L / 2 :=
    integral_half_turn (fun t => sin t ^ 2) hL (by simp [integral_sin_sq])
  calc
    _ ≤ ∫ t in (0 : ℝ)..L,
        m * (π / L)^2 * cos (π * t / L)^2 - (m * K) * sin (π * t / L)^2 := by
      apply intervalIntegral.integral_mono_on hL.le left right
      intro t ht
      exact sub_le_sub_left (by
        rw [mul_comm (m * K)]
        exact mul_le_mul_of_nonneg_left (hbound t ht) (sq_nonneg _)) _
    _ = _ := by
      rw [intervalIntegral.integral_sub (hcos.const_mul _) (hsin.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcosInt, hsinInt]
      ring


open Manifold Bundle
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A unit-speed minimizing segment with Ricci curvature at least `(n - 1)K`
in its tangent direction has length at most `π / √K`. The frame and
integrability hypotheses are those of the sine-field second variation. -/
theorem bonnetMyers_length_le_of_ricci_along
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {L : ℝ} (hL : 0 < L)
    (hgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 L)) {K : ℝ}
    (hK : 0 < K)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L, g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (hRicAlong : ∀ t ∈ Set.Icc (0 : ℝ) L,
      ((Module.finrank ℝ E : ℝ) - 1) * K ≤
        ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ)
    (heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0)
    (hIntegrandSum : ∀ i : Fin (Module.finrank ℝ E - 1),
      IntervalIntegrable
        (fun t : ℝ => indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t)
        MeasureTheory.volume 0 L)
    (hRicIntegrable : IntervalIntegrable
      (fun t : ℝ => ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
      MeasureTheory.volume 0 L)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Set.Icc 0 L) →
      η 0 = γ 0 → η L = γ L →
      arcLength (I := I) g γ 0 L ≤ arcLength (I := I) g η 0 L)
    (hVbundle : ∀ i : Fin (Module.finrank ℝ E - 1),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
        (fun t : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t)))) :
    L ≤ Real.pi / Real.sqrt K := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hupper := sine_index_upper hL _ hRicIntegrable hRicAlong
  rw [← sum_index_form_frame_evaluation (I := I) g γ hL uPrime huPrimeEq
    hUnit e heDiff hParallel hON hPerp hIntegrandSum] at hupper
  have h_each_nonneg : ∀ i : Fin (Module.finrank ℝ E - 1),
      0 ≤ indexForm (I := I) g γ 0 L
        ((SectionAlongCurve.smulFun
          (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
        ((SectionAlongCurve.smulFun
          (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun) := by
    intro i
    have hUnit_mfd : ∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (γ t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1 := by
      intro t ht
      rw [huPrimeEq t ht]
      exact hUnit t ht
    have hVperp : ∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (γ t)
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 0 := by
      intro t ht
      rw [huPrimeEq t ht, SectionAlongCurve.smulFun_toFun]
      rw [show (g.inner (γ t)) (Real.sin (Real.pi * t / L) • (e i).toFun t)
            = Real.sin (Real.pi * t / L) • (g.inner (γ t)) ((e i).toFun t) from
          map_smul (g.inner (γ t)) _ _]
      with_unfolding_all
        change Real.sin (Real.pi * t / L) *
          g.inner (γ t) ((e i).toFun t) (uPrime t) = 0
        rw [hPerp t ht i, mul_zero]
    refine indexForm_nonneg_of_minimising_geodesic
      (I := I) g γ L
      (fun t => (SectionAlongCurve.smulFun
        (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun t)
      hL.le (hVbundle i) hgeo hmin hUnit_mfd hVperp ?_ ?_
    · simp [SectionAlongCurve.smulFun_toFun, Real.sin_zero]
    · have hL_ne : L ≠ 0 := ne_of_gt hL
      have h_arg : Real.pi * L / L = Real.pi := by field_simp
      simp [SectionAlongCurve.smulFun_toFun, h_arg, Real.sin_pi]
  have h_sum_nonneg :
      (0 : ℝ) ≤ ∑ i : Fin (Module.finrank ℝ E - 1),
          indexForm (I := I) g γ 0 L
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun) :=
    Finset.sum_nonneg (fun i _ => h_each_nonneg i)
  have hm : 0 < (Module.finrank ℝ E : ℝ) - 1 := by
    have hn : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hproduct := h_sum_nonneg.trans hupper
  have hfreq : 0 ≤ (π / L)^2 - K :=
    nonneg_of_mul_nonneg_right hproduct (mul_pos hm (by linarith : 0 < L / 2))
  have hsqrt : √K ≤ π / L := by
    nlinarith [Real.sq_sqrt hK.le, Real.sqrt_nonneg K, div_pos pi_pos hL]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hK)).2 (by
    simpa [mul_comm] using (le_div_iff₀ hL).1 hsqrt)

end RicciFlow.Geometry.Comparison
end

section
/-! # A Ricci lower bound on one ball in a complete manifold -/

open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The sine-field length estimate for an actual smooth, unit-speed minimizing
geodesic. Parallel fields and the required integrability are supplied here. -/
theorem length_le_of_unit_minimizer (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : IsGeodesic g γ) {L K : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hn : 2 ≤ Module.finrank ℝ E)
    (hunit : ∀ t, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1)
    (hRic : ∀ t ∈ Icc 0 L, ((Module.finrank ℝ E : ℝ) - 1) * K ≤
      ricciTensor g (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = γ 0 → η L = γ L → arcLength g γ 0 L ≤ arcLength g η 0 L) :
    L ≤ Real.pi / √K := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let vel := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  obtain ⟨e, heDiff, hpar, hON, hperp, hbundle⟩ :=
    exists_parallel_perp_frame g γ hγ hL (hgeo.isGeodesicOn _) (hunit 0)
  have hcont : Continuous (fun t => ricciTensor g (γ t) (vel t) (vel t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h := tensor_eval_deriv g (metricRicci g) γ (fun _ => vel) t
      ((hγ t).mdifferentiableAt (by decide))
      (fun _ => MFDerivAlongCurve.velocity_coord_diff γ t ((hγ t).of_le (by decide)))
    have hr : (fun t => metricRicci g (γ t) (fun _ : Fin 2 => vel t)) =
        (fun t => ricciTensor g (γ t) (vel t) (vel t)) := by
      funext s
      rw [metricRicci_apply, ← metricRicciAt_apply_eq_ricciTensor]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [← hr]
    exact h.continuousAt
  refine bonnetMyers_length_le_of_ricci_along g γ hL (hgeo.isGeodesicOn _) hK hn vel
    (fun _ _ => rfl) (fun t _ => hunit t) hRic e heDiff hpar hON hperp ?_
    (hcont.intervalIntegrable 0 L) hmin ?_
  · exact indexFormIntegrand_intervalIntegrable g γ L hL
      ((hγ.of_le (by decide)).contMDiffOn) e heDiff hpar
  · intro i
    have χ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => Real.sin (Real.pi * t / L)) :=
      contMDiff_iff_contDiff.mpr
        (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const L))
    exact (contMDiff_smul_bundleField hγ χ (hbundle i)).of_le (by simp)
-- End of length_le_of_unit_minimizer

variable [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem radial_bound_with_metric
    {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [T2Space (TangentBundle I N)] [SigmaCompactSpace N] [ConnectedSpace N]
    [RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N] [CompleteSpace N]
    [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
    (g : SmoothRiemannianMetric I N) (hnorm : IsMetricNorm g) (p : N)
    (hn : 2 ≤ Module.finrank ℝ E) {L K : ℝ} (hK : 0 < K) (hL : Real.pi / √K < L)
    (hRic : ∀ y, edist p y ≤ ENNReal.ofReal L → ∀ v : TangentSpace I y, g.inner y v v = 1 →
      ((Module.finrank ℝ E : ℝ) - 1) * K ≤ ricciTensor g y v v) (y : N) :
    edist p y ≤ ENNReal.ofReal (Real.pi / √K) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hLpos : 0 < L := lt_trans (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK)) hL
  have hrad (z : N) (hz : edist p z ≤ ENNReal.ofReal L) :
      edist p z ≤ ENNReal.ofReal (Real.pi / √K) := by
    by_cases hpz : p = z
    · simp [hpz]
    obtain ⟨γ, l, hl, h0, hend, hc, hg, hu, hmin, hd⟩ :=
      Exponential.exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hnorm p z hpz
    rw [← IsRiemannianManifold.out (I := I)] at hd
    have hlL : l ≤ L := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hd ▸ hz)
    have hcurve (t : ℝ) (ht : t ∈ Icc 0 l) : edist p (γ t) ≤ ENNReal.ofReal L := by
      rw [← h0, IsRiemannianManifold.out (I := I)]
      have hlen : arcLength g γ 0 t = t := by simp [arcLength, hu]
      apply (riemannianEDist_le_arcLength g ht.1 ((hc.of_le (by decide)).contMDiffOn)
        (fun s _ => hnorm (γ s) _)).trans
      rw [hlen]
      exact ENNReal.ofReal_le_ofReal (ht.2.trans hlL)
    rw [hd]
    exact ENNReal.ofReal_le_ofReal (length_le_of_unit_minimizer g γ hc hg hl hK hn hu
      (fun t ht => hRic (γ t) (hcurve t ht) _ (hu t)) hmin)
  by_cases hy : edist p y ≤ ENNReal.ofReal L
  · exact hrad y hy
  · obtain ⟨z, hz⟩ : ENNReal.ofReal L ∈ range (fun z : N => edist p z) :=
      intermediate_value_univ p y (continuous_const.edist continuous_id) ⟨by simp, le_of_not_ge hy⟩
    change edist p z = _ at hz
    have h := hrad z hz.le
    rw [hz] at h
    exact False.elim ((not_le.mpr hL) ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On a connected complete manifold of dimension at least two, a Ricci lower
bound on the closed ball of radius L > π/√K about p bounds every distance from
p by π/√K. Only unit vectors in that ball enter the hypothesis. -/
theorem riemannianEDist_le_of_ricci_on_marked_ball (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (p : M) (hn : 2 ≤ Module.finrank ℝ E)
    {L K : ℝ} (hK : 0 < K) (hL : Real.pi / √K < L)
    (hRic : ∀ y, riemannianEDistOf g p y ≤ ENNReal.ofReal L →
      ∀ v : TangentSpace I y, g.inner y v v = 1 →
        ((Module.finrank ℝ E : ℝ) - 1) * K ≤ ricciTensor g y v v) (y : M) :
    riemannianEDistOf g p y ≤ ENNReal.ofReal (Real.pi / √K) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hg.complete
  have hnorm : IsMetricNorm (I := I) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  exact radial_bound_with_metric g hnorm p hn hK hL hRic y
-- End of riemannianEDist_le_of_ricci_on_marked_ball

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
/-- Integrate a uniform bound for the metric norm of a smooth differential
along an actual minimizing geodesic of the complete metric. -/
theorem abs_sub_le_gradient_bound_mul_distance [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {G : ℝ} (hgrad : ∀ x, √(normSq0S g x 1 (differential1FormFun (I := I) f x)) ≤ G)
    (p y : M) : |f y - f p| ≤ G * (riemannianEDistOf g p y).toReal := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hg.complete
  have hnorm : IsMetricNorm (I := I) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  by_cases hpy : p = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg ((Real.sqrt_nonneg _).trans (hgrad p)) ENNReal.toReal_nonneg
  obtain ⟨γ, l, hl, h0, hend, hc, _, hu, _, hd⟩ :=
    Exponential.exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hnorm p y hpy
  let vel := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  let slope := fun t => differential1FormFun (I := I) f (γ t) (fun _ => vel t)
  have hdif (t : ℝ) : HasDerivAt (f ∘ γ) (slope t) t := by
    have h := mfderiv_comp t ((hf.mdifferentiable (by simp)) (γ t))
      ((hc.mdifferentiable (by simp)) t)
    rw [mfderiv_eq_fderiv] at h
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) h
    have he : deriv (f ∘ γ) t = slope t := by
      simpa only [slope, vel, differential1FormFun_apply_eq_mvfderiv, mvfderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
    rw [← he]
    exact ((contMDiff_iff_contDiff.mp (hf.comp hc)).differentiable (by simp) t).hasDerivAt
  have hbound (t : ℝ) : ‖slope t‖ ≤ G := by
    have h := abs_apply_le_norm0S g (γ t) 1 (differential1FormFun (I := I) f (γ t))
      (fun _ => vel t)
    have hs : g.inner (γ t) (vel t) (vel t) = 1 := hu t
    rw [Fin.prod_univ_one, hs, Real.sqrt_one, mul_one] at h
    exact h.trans (hgrad (γ t))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (b := l)
    (fun t _ => (hdif t).hasDerivWithinAt) (fun t _ => hbound t) l (right_mem_Icc.mpr hl.le)
  change |f y - f p| ≤ G * (Manifold.riemannianEDist I p y).toReal
  simpa only [Function.comp_apply, h0, hend, Real.norm_eq_abs, hd, ENNReal.toReal_ofReal hl.le,
    sub_zero] using! h
-- End of abs_sub_le_gradient_bound_mul_distance

end RicciFlow.Geometry.Comparison

end
end
