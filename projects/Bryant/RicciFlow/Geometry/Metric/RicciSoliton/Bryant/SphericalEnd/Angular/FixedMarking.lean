/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.PullbackJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RadialPullback

/-! # Angular jets from smooth convergence of one marked family of metrics

The hypothesis is the intrinsic `C^k` convergence on the fixed compact sphere
in Law's Lemma 2.8. The proof uses the fixed radial map and tests the actual
pullback tensors. No bound is assumed on any derivative in the exterior chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem metric_convergence_along {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (h : C.IntrinsicRoundLimit) : MetricCInfConvergenceOnCompacts
      (fun n => C.normalizedLevelMetric (s n)) (roundMetric (n := 3)) (roundMetric (n := 3)) := by
  intro K _ k ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually (h k (ε / 2) (half_pos hε)))
  refine ⟨N, fun n hn => (metricDerivNormSupOn_le_of_forall K k _ _ _
    (ε / 2) (half_pos hε).le ?_).trans_lt (half_lt_self hε)⟩
  intro j hj y _
  exact (derivNorm_le_sup isCompact_univ hj _ _ _ (mem_univ y)).trans (hN n hn).le

/-- Intrinsic smooth convergence of the marked metrics controls all the fixed-height
Fréchet derivatives of their radially extended angular components. -/
theorem IntrinsicRoundLimit.boundedAngularMetricJets (h : C.IntrinsicRoundLimit) :
    C.BoundedAngularMetricJets := by
  intro v w k
  let U : Set V := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  let R := roundMetric (n := 3) (E := V)
  let T := fun (B : SmoothRiemannianMetric (𝓡 3) S) y =>
    ‖y‖ ^ 2 * pullbackMetricCoefficients B sphereDirection y v w
  have htest (B : SmoothRiemannianMetric (𝓡 3) S) :
      ContDiffOn ℝ ∞ (fun y => pullbackMetricCoefficients B sphereDirection y v w) U :=
    ((contDiffOn_pullback_metric_coefficients B hU sphereDirection_smooth).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  have hT (B : SmoothRiemannianMetric (𝓡 3) S) : ContDiffOn ℝ ∞ (T B) U :=
    (contDiff_norm_sq ℝ).contDiffOn.mul (htest B)
  have hSU : (sphere (0 : V) 1) ⊆ U := fun y hy =>
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hy).trans_ne one_ne_zero)
  have hc : ContinuousOn (fun y => iteratedFDeriv ℝ k (T R) y) (sphere (0 : V) 1) :=
    fun y hy => ((hT R).contDiffAt (hU.mem_nhds (hSU hy))).continuousAt_iteratedFDeriv
      (by simp) |>.continuousWithinAt
  obtain ⟨D, hD⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn hc
  let K := max 0 D + 1
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  by_contra bad
  have hf := not_eventually.mp bad
  choose s hs hbad using fun n : ℕ => frequently_atTop.mp hf (max (n : ℝ) (C.start + 1))
  have hlim : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun n => (le_max_left (n : ℝ) _).trans (hs n)) tendsto_natCast_atTop_atTop
  have hconv := (C.metric_convergence_along hlim h).pullback_eval hU sphereDirection_smooth v w
  have hconv' := mapCInfConvergence_mul hU (mapCInfConvergence_const (fun y : V => ‖y‖ ^ 2))
    hconv (fun _ => (contDiff_norm_sq ℝ).contDiffOn) (contDiff_norm_sq ℝ).contDiffOn
    (fun n => htest (C.normalizedLevelMetric (s n))) (htest R)
  change MapCInfConvergenceOnCompacts U (fun n => T (C.normalizedLevelMetric (s n))) (T R) at hconv'
  obtain ⟨N, hN⟩ := hconv' _ (isCompact_sphere (0 : V) 1) hSU k 1 zero_lt_one
  apply hbad N
  intro θ hθ
  have hmem : θ ∈ sphere (0 : V) 1 := mem_sphere_zero_iff_norm.mpr hθ
  have hθU := hU.mem_nhds (hSU hmem)
  have hfar : C.start < s N :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans (hs N))
  have he : (fun y => s N / 4 * C.polarGram v w (s N, y)) =ᶠ[𝓝 θ]
      T (C.normalizedLevelMetric (s N)) := by
    filter_upwards [hθU] with y hy
    exact C.polarGram_eq_sphereDirection_pullback hfar hy v w
  have hd := hN N le_rfl k le_rfl θ hmem
  have hsj (B : SmoothRiemannianMetric (𝓡 3) S) :
      ContDiffAt ℝ (k : ℕ∞ω) (T B) θ := ((hT B).contDiffAt hθU).of_le (by simp)
  change ‖iteratedFDeriv ℝ k (T _ - T R) θ‖ ≤ 1 at hd
  rw [iteratedFDeriv_sub_apply (hsj _) (hsj _)] at hd
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (norm_le_norm_sub_add _ (iteratedFDeriv ℝ k (T R) θ)).trans (by
    change _ ≤ max 0 D + 1
    linarith only [hd, hD θ hmem, le_max_right 0 D])

end BryantBlueprint.NormalEndChart
