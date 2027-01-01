/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredFlowChartCurvature
import RicciFlow.VolumeDichotomy.LocalSignCanonical
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth

/-! # Uniform bounds on the actual centered potentials near the basepoint -/

noncomputable section
open Filter Set Bundle TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.VolumeDichotomy

section Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

omit [T2Space M] in
/-- A precompact neighborhood suffices even on an incomplete limiting chart.
Uniform equivalence of metrics on its closure controls distances measured in
the approximating manifolds along paths staying inside the neighborhood. -/
theorem exists_neighborhood_uniform_image_distance
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : ℕ → N → M)
    (hψ : ∀ n, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ n))
    (g₀ gref : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (hc : MetricCInfConvergenceOnCompacts (fun n => localPullMetric (G n) (ψ n) (hψ n)) g₀ gref) :
    ∃ V : Set N, IsOpen V ∧ x ∈ V ∧ ∀ᶠ n in atTop, ∀ y ∈ V,
      riemannianEDistOf (G n) (ψ n x) (ψ n y) ≤ 2 := by
  let _ : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E N
  obtain ⟨K,hK,hx,_⟩ := exists_compact_subset isOpen_univ (mem_univ x)
  let W : Opens N := ⟨interior K, isOpen_interior⟩
  let p : W := ⟨x,hx⟩
  let B := riemannianBallOf (g₀.restrictOpen W) p 1
  have hB : IsOpen B := isOpen_lt (Riemannian.continuous_riemannianEDist _ _) continuous_const
  have hp : p ∈ B := by
    change riemannianEDistOf _ p p < ENNReal.ofReal 1
    simp [riemannianEDistOf_self]
  refine ⟨Subtype.val '' B, W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hB, ⟨p,hp,rfl⟩, ?_⟩
  filter_upwards [hc.eventually_quadratic_bounds hK (by norm_num : (0:ℝ) < 3)] with n hq
  rintro _ ⟨y,hy,rfl⟩
  let gₙ := localPullMetric (G n) (ψ n) (hψ n)
  have h₁ : riemannianEDistOf (G n) (ψ n x) (ψ n y.1) ≤ riemannianEDistOf gₙ x y.1 := by
    simpa using Metric.edistOf_le_of_quad_of_localDiffeomorph gₙ (G n) (ψ n) (hψ n)
      zero_lt_one (fun z v => by simp only [gₙ, localPullMetric_inner, one_mul, le_refl]) x y.1
  have h₂ := Metric.edistOf_le_of_quad_of_localDiffeomorph (g₀.restrictOpen W) gₙ
    (Subtype.val : W → N) (isLocalDiffeomorph_subtype_val W) (by norm_num : (0:ℝ) < 4)
    (fun z v => by
      rw [mfderiv_subtype_val_apply]
      change gₙ.inner z.1 v v ≤ 4 * g₀.inner z.1 v v
      norm_num [gₙ] at ⊢
      convert! (hq z.1 (interior_subset z.2) v).2 using 1
      norm_num) p y
  refine (h₁.trans h₂).trans ?_
  have hy' : riemannianEDistOf (g₀.restrictOpen W) p y < 1 := by
    change riemannianEDistOf _ p y < ENNReal.ofReal 1 at hy
    simpa using hy
  norm_num
  simpa using mul_le_mul_right hy'.le (2 : ℝ≥0∞)

end Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

omit [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- Symmetrization of the pinned shrinker potential growth estimate. -/
theorem abs_sqrt_potential_sub_le_half_distance (hn : normalizedGradientRicciSoliton g f)
    (x y : M) : |Real.sqrt (f y) - Real.sqrt (f x)| ≤ (riemannianEDistOf g x y).toReal / 2 := by
  have h (x y : M) : Real.sqrt (f y) ≤ (riemannianEDistOf g x y).toReal / 2 +
      Real.sqrt (f x) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [normalizedGradientRicciSoliton_potential_le_sq_distance hn x y]
  rw [abs_le]
  have hxy := h x y
  have hyx := h y x
  rw [riemannianEDistOf_comm] at hyx
  exact ⟨by linarith, by linarith⟩

/-- The centered function is uniformly bounded in a radius-two ball in the
scalar-rescaled metric as soon as the centering denominator is at least one. -/
theorem centered_value_bound_at_zero_of_scaled_distance (hn : normalizedGradientRicciSoliton g f)
    (x y : M) {Q : ℝ} (hQ : 0 < Q) (hden : 1 ≤ Real.sqrt (Q * f x))
    (hd : riemannianEDistOf (scaleMetric Q hQ g) x y ≤ 2) :
    |localSignCenteredPotential hn Q (f x) 0 y| ≤ 3 := by
  let A := Real.sqrt (Q * f x)
  let B := Real.sqrt (Q * f y)
  have hxy := abs_sqrt_potential_sub_le_half_distance hn x y
  have he : Real.sqrt Q * (riemannianEDistOf g x y).toReal ≤ 2 := by
    have ht := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hd
    simpa [edistOf_scale, ENNReal.toReal_mul, Real.sqrt_nonneg] using ht
  have hab : |B - A| ≤ 1 := by
    dsimp only [B,A]
    rw [Real.sqrt_mul hQ.le, Real.sqrt_mul hQ.le, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg Q)]
    linarith [mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg Q)]
  have hsx : A ^ 2 = Q * f x := Real.sq_sqrt
    (mul_nonneg hQ.le (normalizedGradientRicciSoliton_potential_nonneg hn x))
  have hsy : B ^ 2 = Q * f y := Real.sq_sqrt
    (mul_nonneg hQ.le (normalizedGradientRicciSoliton_potential_nonneg hn y))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hden
  have hplus : |B + A| ≤ 3 * A := by
    rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hA.le)]
    linarith [abs_le.mp hab |>.2, show 1 ≤ A from hden]
  have hval : localSignCenteredPotential hn Q (f x) 0 y = (B - A) * (B + A) / A := by
    rw [localSign_centered_value hn hQ]
    simp only [zero_div, scalarCanonicalPotential, sub_zero, one_mul,
      canonicalPotential_zero, mul_zero, zero_div, add_zero]
    rw [show (B - A) * (B + A) = B ^ 2 - A ^ 2 by ring, hsx, hsy]
  rw [hval, abs_div, abs_mul, abs_of_pos hA, div_le_iff₀ hA]
  exact (mul_le_mul hab hplus (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end RicciFlow.VolumeDichotomy
