/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussLevel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.EndJetAlgebra

/-! # Ambient curvature jets on normalized level vectors

An `H_s`-unit vector has ambient length `√(4s)` under the level immersion. The
rescaled ambient Ricci and scalar bounds therefore control all components of their
ambient derivatives after restriction to arbitrary unit slots on a high level.
-/

noncomputable section
open Set Filter Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
local notation "L∞" => comap (norm : V → ℝ) atTop
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

omit [T2Space M] in
private theorem restricted_components {k : ℕ} (A : ∀ p : M, Tensor0SSpace k I₄ p)
    (hA : ∃ B ≥ 0, ∀ᶠ x in L∞, normSq0S g (C.chart x) k (A (C.chart x)) ≤ B / ‖x‖^k) :
    ∃ K ≥ 0, ∀ᶠ s in atTop, ∀ (q : S) (v : Fin k → TangentSpace (𝓡 3) q),
      (∀ i, (C.normalizedLevelMetric s).inner q (v i) (v i) = 1) →
      |A (C.levelSphereMap s q) (fun i => mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q (v i))| ≤ K := by
  obtain ⟨B,hB,hA⟩ := hA
  refine ⟨√(B * 4^k), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [eventually_comap.mp hA, eventually_gt_atTop C.start] with s hA hs q v hv
  let p := C.levelSphereMap s q
  let D := mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q
  have hs₀ := C.start_pos.trans hs
  have hnorm : ‖s • (q : V)‖ = s := by simp [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hs₀]
  have hb := hA _ hnorm
  rw [hnorm] at hb
  change normSq0S g p k (A p) ≤ B / s^k at hb
  have hg (i : Fin k) : g.inner p (D (v i)) (D (v i)) = 4*s := by
    have he := C.inducedLevelMetric_inner ⟨s, hs⟩ q (v i) (v i)
    rw [inducedLevelMetric, scaleMetric_inner, hv, mul_one] at he
    exact he.symm
  obtain ⟨e, he⟩ := exists_orthonormal_basis g p
  have h := abs_apply_le_sqrt_normSq0S g p k e he (A p) (fun i => D (v i))
  simp only [hg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans ?_
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [mul_pow, Real.sq_sqrt (normSq0S_nonneg ..), ← pow_mul, mul_comm k 2, pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ 4*s), mul_pow, mul_comm (4^k) _, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hs₀ k)).mp hb) (by positivity)

omit [T2Space M] in
/-- If the starting decay exponent equals the covariant rank, restriction to
normalized level-unit vectors is uniformly bounded. -/
theorem EndScaleJets.restricted_components [T3Space M] {k : ℕ}
    {A : Tensor0SField (I := I₄) (M := M) ∞ k} (hA : EndScaleJets g f A k) :
    ∃ K ≥ 0, ∀ᶠ s in atTop, ∀ (q : S) (v : Fin k → TangentSpace (𝓡 3) q),
      (∀ i, (C.normalizedLevelMetric s).inner q (v i) (v i) = 1) →
      |A (C.levelSphereMap s q) (fun i => mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q (v i))| ≤ K := by
  apply NormalEndChart.restricted_components C
  obtain ⟨K,hK,h⟩ := hA 0
  refine ⟨K^2,sq_nonneg _,?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_comap.mp h),
    tendsto_comap.eventually_gt_atTop C.start] with v hv hsrc
  have he := C.potential_eq v ((C.source_iff v).mpr hsrc)
  have hb := hv (C.chart v) he 0 le_rfl
  change √(normSq0S g (C.chart v) k (A (C.chart v))) ≤ K * (√(f (C.chart v)))⁻¹ ^ k at hb
  rw [he] at hb
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rwa [Real.sq_sqrt (normSq0S_nonneg ..), mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
    inv_pow, Real.sq_sqrt (norm_nonneg _), inv_pow, ← div_eq_mul_inv] at hh

/-- The ambient `j`th Ricci derivative is uniformly bounded on images of
`2+j` unit vectors from the same normalized level metric. -/
theorem ScaledCurvatureEstimates.restricted_ricci_components [T3Space M]
    (hc : C.ScaledCurvatureEstimates) (j : ℕ) :
    ∃ K ≥ 0, ∀ᶠ s in atTop, ∀ (q : S) (v : Fin (2+j) → TangentSpace (𝓡 3) q),
      (∀ i, (C.normalizedLevelMetric s).inner q (v i) (v i) = 1) →
      |iterCov g 2 (metricRicci g) j (C.levelSphereMap s q)
        (fun i => mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q (v i))| ≤ K :=
  C.restricted_components _ (hc.ricci_covariant_decay C j)

end BryantBlueprint.NormalEndChart
