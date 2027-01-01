/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CalibratedCoray
import DifferentialGeometry.Geometry.Comparison.HopfRinow.MinimizingRay
import DifferentialGeometry.Geometry.Comparison.Soul.PositiveEuclidean
import DifferentialGeometry.Geometry.Comparison.Soul.SoulInterface
import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A ray from a compact soul and its index integral

The complete intrinsic metric supplies a unit geodesic minimizing distance to
any nonempty compact set. For a smooth soul, first variation makes this a
normal ray. The analytic lemmas compute the index costs in the book's proof
and its round and flat examples.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Topology
open scoped Topology NNReal ContDiff Manifold

namespace RicciFlow.PositiveSoulIndex

section Geometry

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- An intrinsic geodesic that minimizes distance from the whole compact set at every time. -/
theorem ray_minimizing_from_compact_set
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (S : Set M) (hne : S.Nonempty) (hcompact : IsCompact S) :
    ∃ p ∈ S, ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun s : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u s) ∧
      ∀ s : ℝ≥0, Metric.infDist (intrinsicGeodesic (I := I) g hEnorm p u s) S = s := by
  let base := hne.choose
  obtain ⟨c, hc, _hc0⟩ := exists_isometric_ray g hEnorm base
  have hb := lipschitzWith_busemann hc
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hne hb.continuous.continuousOn
  obtain ⟨u, hu, hiso, hcal⟩ := exists_calibrated_intrinsic_ray g hEnorm c hc p
  refine ⟨p, hp, u, hu, hiso, fun s => le_antisymm ?_ ?_⟩
  · have hd := hiso.dist_eq s 0
    simp only [NNReal.coe_zero, intrinsicGeodesic_zero, NNReal.dist_eq,
      sub_zero, abs_of_nonneg s.coe_nonneg] at hd
    exact (Metric.infDist_le_dist_of_mem hp).trans hd.le
  · apply (Metric.le_infDist hne).2
    intro y hy
    have hdiff := hb.dist_le_mul (intrinsicGeodesic (I := I) g hEnorm p u s) y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hcal s s.coe_nonneg] at hdiff
    have hymax : busemann c y ≤ busemann c p := hmax hy
    exact (by linarith : (s : ℝ) ≤ busemann c p + s - busemann c y) |>.trans
      ((le_abs_self _).trans hdiff)

variable [T2Space (TangentBundle I M)]

/-- The normal-bundle theorem and a distance-minimizing ray from that same soul. -/
theorem soul_normal_bundle_and_ray
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    ∃ (S : Set M) (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧ PathConnectedSpace S ∧
      (∃ p ∈ S, ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
        ∀ s : ℝ≥0, Metric.infDist (intrinsicGeodesic (I := I) g hEnorm p u s) S = s) ∧
      (∀ x ∈ S, ∀ v : TangentSpace I x, v ∈ sliceTangent I S x →
        ∀ t : ℝ, intrinsicGeodesic g hEnorm x v t ∈ S) ∧
      let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
      let _ := embeddedSliceChartedSpace hS
      let a := normalBundlePrebundle g hEnorm hconv hB
      let _ := a.totalSpaceTopology
      let _ := a.toFiberBundle
      let _ := a.toVectorBundle
      ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
          (normalBundleFiber g S) ≃ₘ⟮
            (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
              𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
        ∀ q : S, e ⟨q, 0⟩ = q.1 := by
  obtain ⟨base⟩ := (inferInstance : Nonempty M)
  obtain ⟨S, hconv, hB, hne, hcompact, hconnected, _hdim, hgeo, _hembed, hnormal⟩ :=
    exists_soul_normal_diffeomorph g hEnorm hsec base
  obtain ⟨p, hp, u, hu, _hiso, hdist⟩ := ray_minimizing_from_compact_set g hEnorm S hne hcompact
  exact ⟨S, hconv, hB, hne, hcompact, hconnected, ⟨p, hp, u, hu, hdist⟩, hgeo, hnormal⟩

/-- The positively curved three-manifold, its singleton soul and the same point at the origin. -/
theorem point_soul_three_space
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g)
    (hdim : Module.finrank ℝ E = 3) :
    ∃ (S : Set M) (p : M), S = {p} ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S = 0 ∧
      ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3), e p = 0 := by
  obtain ⟨base⟩ := (inferInstance : Nonempty M)
  obtain ⟨S, p, hS, _hne, hcompact, hconv, hboundary, hzero, e, he⟩ :=
    exists_point_soul_diffeomorph g hEnorm hsec base
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa only [finrank_euclideanSpace_fin] using hdim)
  refine ⟨S, p, hS, hcompact, hconv, hboundary, hzero, e.trans A.toDiffeomorph, ?_⟩
  change A (e p) = 0
  rw [he, map_zero]

end Geometry

section SecondVariation

open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual half-energy Hessian for a fixed far endpoint, including the free initial term. -/
theorem free_start_second_variation
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) {L : ℝ} (hL : 0 < L)
    (hf : IsSmoothVariation (I := I) f) (hcentral : IsGeodesicOn g (f 0) (Icc 0 L))
    (hfixed : ∀ r, f r L = f 0 L) :
    let energy := fun r : ℝ => (1 / 2 : ℝ) * curveEnergy (I := I) g (f r) 0 L
    let V := centralVariationField (I := I) f
    let J := indexForm (I := I) g (f 0) 0 L V V
    let boundary := g.inner (f 0 0) (centralVariationAcceleration g f 0) (centralVelocity f 0)
    HasDerivAt (deriv energy) (J - boundary) 0 ∧
      (HasGeodesicEquationAt (I := I) g (fun r => f r 0) 0 → HasDerivAt (deriv energy) J 0) := by
  let full := fun r : ℝ => curveEnergy (I := I) g (f r) 0 L
  have far := centralVariationAcceleration_eq_zero_of_fixed g f L hfixed
  have hboundary : secondVariationBoundary (I := I) g f L = 0 := by
    rw [secondVariationBoundary, far, ContinuousLinearMap.map_zero, zero_apply]
  have hfull := secondVariation_curveEnergy_eq_indexForm_add_boundary g f L hf hL hcentral
  rw [hboundary, add_zero] at hfull
  have hhalf := hfull.const_mul (1 / 2 : ℝ)
  have heq : deriv (fun r : ℝ => 1 / 2 * full r) = fun r => 1 / 2 * deriv full r := by
    funext r
    have h := curveEnergy_hasDerivAt (I := I) g f hf 0 L r
    exact (h.const_mul (1 / 2 : ℝ)).deriv.trans (congrArg ((1 / 2 : ℝ) * ·) h.deriv.symm)
  dsimp only
  rw [heq]
  let J := indexForm g (f 0) 0 L (centralVariationField f) (centralVariationField f)
  have hh : HasDerivAt (fun r => 1 / 2 * deriv full r) (J - secondVariationBoundary g f 0) 0 :=
    hhalf.congr_deriv (by dsimp [J]; ring)
  refine ⟨hh, fun hgeo => ?_⟩
  have hA := centralVariationAcceleration_eq_zero_of_geodesicEndpoint g f hf 0 hgeo
  simpa only [secondVariationBoundary, hA, ContinuousLinearMap.map_zero, zero_apply, sub_zero]
    using hh

end SecondVariation

/-- A short interval of strictly positive sectional curvature forces the index to be negative. -/
theorem linear_cutoff_index_negative
    (k : ℝ → ℝ) (hk : Continuous k) {L δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hL : 2 * δ ≤ L) (hlong : 4 / (κ * δ) < L)
    (hshort : ∀ s ∈ Icc 0 δ, κ ≤ k s) (hnonneg : ∀ s ∈ Icc 0 L, 0 ≤ k s) :
    (1 / L - ∫ s in 0..L, (1 - s / L) ^ 2 * k s) ≤ 1 / L - κ * δ / 4 ∧
      1 / L - κ * δ / 4 < 0 := by
  have hpos : 0 < L := by linarith
  have hδL : δ ≤ L := by linarith
  let f := fun s : ℝ => (1 - s / L) ^ 2 * k s
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hnear : (∫ s in 0..δ, κ / 4) ≤ ∫ s in 0..δ, f s := by
    apply intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const
      (hf.intervalIntegrable ..)
    intro s hs
    have hw : s / L ≤ 1 / 2 := (div_le_iff₀ hpos).2 (by linarith [hs.2])
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 - s / L) ^ 2 := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith
    have he := mul_le_mul hsq (hshort s hs) hκ.le (sq_nonneg _)
    dsimp [f]
    linarith
  have hfar : 0 ≤ ∫ s in δ..L, f s := by
    apply intervalIntegral.integral_nonneg hδL
    intro s hs
    exact mul_nonneg (sq_nonneg _) (hnonneg s ⟨hδ.le.trans hs.1, hs.2⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnear
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 δ) (hf.intervalIntegrable δ L)
  have htotal : κ * δ / 4 ≤ ∫ s in 0..L, f s := by linarith
  refine ⟨sub_le_sub_left htotal _, ?_⟩
  have hc := (div_lt_iff₀ (mul_pos hκ hδ)).1 hlong
  have hh : 1 / L < κ * δ / 4 := (div_lt_iff₀ hpos).2 (by nlinarith)
  linarith

/-- Euclidean angular derivatives of the normal fans on the round sphere and flat cylinder. -/
theorem normal_fan_angular_derivatives (s θ : ℝ) :
    let point := fun (r h t : ℝ) =>
      (WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t, h] : EuclideanSpace ℝ (Fin 3))
    let velocity := fun (r : ℝ) =>
      (WithLp.toLp 2 ![r * (-Real.sin θ), r * Real.cos θ, 0] : EuclideanSpace ℝ (Fin 3))
    HasDerivAt (point (Real.cos s) (Real.sin s)) (velocity (Real.cos s)) θ ∧
      HasDerivAt (point 1 s) (velocity 1) θ ∧
      ‖velocity (Real.cos s)‖ ^ 2 = Real.cos s ^ 2 ∧ ‖velocity 1‖ ^ 2 = 1 := by
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hd (r h : ℝ) : HasDerivAt
      (fun t => (![r * Real.cos t, r * Real.sin t, h] : Fin 3 → ℝ))
      ![r * (-Real.sin θ), r * Real.cos θ, 0] θ := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_cos θ).const_mul r
    · exact (Real.hasDerivAt_sin θ).const_mul r
    · exact hasDerivAt_const θ h
  have hnorm (r : ℝ) :
      ‖(WithLp.toLp 2 ![r * (-Real.sin θ), r * Real.cos θ, 0] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 = r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (r * -Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 + 0 ^ 2 = r ^ 2
    nlinarith [Real.sin_sq_add_cos_sq θ,
      congrArg (fun y : ℝ => r ^ 2 * y) (Real.sin_sq_add_cos_sq θ)]
  refine ⟨A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hd (Real.cos s) (Real.sin s)),
    A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hd 1 s), hnorm _, ?_⟩
  simpa using hnorm 1

/-- The integral for the cosine trial field on a segment of constant sectional curvature. -/
theorem cosine_trial_index (L K : ℝ) (hL : 0 < L) :
    let a := Real.pi / (2 * L)
    (∫ s in 0..L, a ^ 2 * Real.sin (s * a) ^ 2 - K * Real.cos (s * a) ^ 2) =
      Real.pi ^ 2 / (8 * L) - K * L / 2 := by
  let a := Real.pi / (2 * L)
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  have hLa : L * a = Real.pi / 2 := by dsimp [a]; field_simp
  have htrig (f : ℝ → ℝ) (hf : (∫ t in 0..Real.pi / 2, f t) = Real.pi / 4) :
      (∫ s in 0..L, f (s * a)) = L / 2 := by
    rw [intervalIntegral.integral_comp_mul_right f ha.ne', zero_mul, hLa, hf, smul_eq_mul]
    dsimp [a]
    field_simp
    norm_num
  have hsin := htrig (fun t => Real.sin t ^ 2) (by simp; ring)
  have hcos := htrig (fun t => Real.cos t ^ 2) (by simp; ring)
  change (∫ s in 0..L, a ^ 2 * Real.sin (s * a) ^ 2 - K * Real.cos (s * a) ^ 2) = _
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hsin, hcos]
  · dsimp [a]
    field_simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The three spherical costs and the corresponding flat-cylinder costs. -/
theorem normal_fan_thresholds :
    let cost := fun (L K : ℝ) => Real.pi ^ 2 / (8 * L) - K * L / 2
    cost (Real.pi / 3) 1 = 5 * Real.pi / 24 ∧
      cost (Real.pi / 2) 1 = 0 ∧ cost (2 * Real.pi / 3) 1 = -(7 * Real.pi / 48) ∧
      cost (Real.pi / 3) 0 = 3 * Real.pi / 8 ∧ cost (Real.pi / 2) 0 = Real.pi / 4 ∧
      cost (2 * Real.pi / 3) 0 = 3 * Real.pi / 16 := by
  dsimp
  repeat' apply And.intro
  all_goals
    field_simp [Real.pi_ne_zero]
    ring

end RicciFlow.PositiveSoulIndex
