/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Compact-sublevel weak maximum principle with a strict barrier

The potential used for the compact sublevels and the weight in the drift Laplacian are
distinct arguments. In the Bryant convention the exhaustion is the outward potential
and the library's drift weight is its negative.
-/

noncomputable section
open Bundle Manifold Filter Set Topology
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The weighted Laplacian at a smooth local minimum is nonnegative. -/
theorem weightedLaplacian_nonneg_of_localMin (g : SmoothRiemannianMetric I M)
    (p v : C^∞⟮I, M; ℝ⟯) {x : M} (hv : IsLocalMin (v : M → ℝ) x) :
    0 ≤ weightedLaplacian g p v x := by
  have hd (y : M) : MDiffAt (v : M → ℝ) y := (v.contMDiff y).mdifferentiableAt (by simp)
  have hgrad := gradientFun_eq_zero_at_spatial_min g hv (hd x)
  have hΔ := laplacian_nonneg_at_spatial_min_of_metricCompatible
    (LeviCivita g) g (LeviCivita_isMetricCompatible g) hv (hd x) (.of_forall hd)
    ((gradientFun_contMDiffAt g (v.contMDiff x)).mdifferentiableAt (by simp))
  rw [weightedLaplacian_apply, ← gradient_eq_gradFun g v x, hgrad, map_zero, sub_zero]
  exact hΔ.trans_eq (laplacian_levi_eq g v.contMDiff x)

/-- The weighted Laplacian at a smooth local maximum is nonpositive. -/
theorem weightedLaplacian_nonpos_of_localMax (g : SmoothRiemannianMetric I M)
    (p v : C^∞⟮I, M; ℝ⟯) {x : M} (hv : IsLocalMax (v : M → ℝ) x) :
    weightedLaplacian g p v x ≤ 0 := by
  have hn : IsLocalMin ((-1 : ℝ) • v : M → ℝ) x := by
    filter_upwards [hv] with y hy
    change -1 * v x ≤ -1 * v y
    linarith
  have h := weightedLaplacian_nonneg_of_localMin g p ((-1 : ℝ) • v) hn
  rw [weightedLaplacian_const_smul] at h
  linarith

/-- A subharmonic function on a compact potential sublevel is bounded by its boundary
bound when the exhaustion is strictly drift-subharmonic in the interior. -/
theorem le_of_weightedLaplacian_nonneg_on_sublevel (g : SmoothRiemannianMetric I M)
    (p f v : C^∞⟮I, M; ℝ⟯) {a K : ℝ} (hc : IsCompact {x : M | f x ≤ a})
    (hf : ∀ x, f x < a → 0 < weightedLaplacian g p f x)
    (hv : ∀ x, f x < a → 0 ≤ weightedLaplacian g p v x)
    (hb : ∀ x, f x = a → v x ≤ K) (x : M) (hx : f x ≤ a) : v x ≤ K := by
  have hε (ε : ℝ) (hε : 0 < ε) : v x + ε * f x ≤ K + ε * a := by
    let G := v + ε • f
    let S := {y : M | f y ≤ a}
    obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn (show S.Nonempty from ⟨x, hx⟩)
      G.contMDiff.continuous.continuousOn
    have hfy : f y = a := by
      by_contra hne
      have hlt := lt_of_le_of_ne (show f y ≤ a from hy) hne
      have hnb : S ∈ 𝓝 y :=
        ((f.contMDiff y).continuousAt.eventually_lt_const hlt).mono (fun z hz => hz.le)
      have hle := weightedLaplacian_nonpos_of_localMax g p G (hmax.isLocalMax hnb)
      dsimp only [G] at hle
      rw [weightedLaplacian_add, weightedLaplacian_const_smul] at hle
      exact (add_pos_of_nonneg_of_pos (hv y hlt) (mul_pos hε (hf y hlt))).not_ge hle
    have hxy : G x ≤ G y := hmax hx
    change v x + ε * f x ≤ v y + ε * f y at hxy
    rw [hfy] at hxy
    exact hxy.trans (add_le_add_left (hb y hfy) _)
  by_contra! h
  let ε := (v x - K) / (a - f x + 1)
  have hd : 0 < a - f x + 1 := by linarith
  have hεpos : 0 < ε := div_pos (sub_pos.mpr h) hd
  have he := hε ε hεpos
  have hid : ε * (a - f x + 1) = v x - K := div_mul_cancel₀ _ hd.ne'
  linarith

end BryantBlueprint
