/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionDavies
import RicciFlow.Geometry.Metric.SharpLipschitzApproximation
import DifferentialGeometry.Geometry.Metric.Distance.Approximation

/-!
# Sharp Davies–Gaffney decay

Approximate bounded intrinsic Lipschitz weights by smooth weights and let the
differential error tend to zero. The truncated distance to the first support gives
`exp (-r² / (4t))` decay. This is an L2 estimate, without a pointwise Gaussian claim.
-/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- The sharp weighted pairing estimate for bounded intrinsic 1-Lipschitz weights. -/
theorem regularExhaustionHeat_lipschitz_davies_pairing (ψ : M → ℝ) {B a b ℓ t : ℝ}
    (hψ : ∀ x y, edist (ψ x) (ψ y) ≤ riemannianEDistOf g x y)
    (hB : ∀ x, |ψ x| ≤ B) (hℓ : 0 ≤ ℓ) (ht : 0 < t) (F G : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≠ 0 → ψ x ≤ a)
    (hG : ∀ᵐ x ∂riemannianVolumeMeasure I M g, G x ≠ 0 → b ≤ ψ x) :
    |⟪regularExhaustionHeat I g t ht F, G⟫_ℝ| ≤
      Real.exp (ℓ ^ 2 * t + ℓ * (a - b)) * ‖F‖ * ‖G‖ := by
  have hb (ε : ℝ) (hε : 0 < ε) :
      |⟪regularExhaustionHeat I g t ht F, G⟫_ℝ| ≤
        Real.exp (ℓ ^ 2 * (1 + ε) ^ 2 * t + ℓ * ((a + ε) - (b - ε))) * ‖F‖ * ‖G‖ := by
    obtain ⟨q, hq, hqd⟩ :=
      Geometry.Metric.exists_contMDiff_approx_of_riemannian_lipschitz_sharp g hψ hε hε
    have hqb (x : M) : |q x| ≤ B + ε := by
      have hh := abs_add_le (q x - ψ x) (ψ x)
      rw [sub_add_cancel] at hh
      exact hh.trans (by linarith [hq x, hB x])
    have hqg (x : M) : normGradSqFun g q x ≤ (1 + ε) ^ 2 := by
      have h := grad_norm_le_of_mvfderiv_bound g (show 0 ≤ 1 + ε by linarith) (hqd x)
      have hp := normGradSqFun_nonneg g q x
      have hs := Real.sq_sqrt hp
      change Real.sqrt (normGradSqFun g q x) ≤ 1 + ε at h
      nlinarith [Real.sqrt_nonneg (normGradSqFun g q x)]
    apply regularExhaustionHeat_davies_pairing I g q hqb hqg hℓ ht F G
    · filter_upwards [hF] with x hx hFx
      have hh := (abs_le.mp (hq x)).2
      have hx' := hx hFx
      linarith
    · filter_upwards [hG] with x hx hGx
      have hh := (abs_le.mp (hq x)).1
      have hx' := hx hGx
      linarith
  let Q : ℝ → ℝ := fun ε =>
    Real.exp (ℓ ^ 2 * (1 + ε) ^ 2 * t + ℓ * ((a + ε) - (b - ε))) * ‖F‖ * ‖G‖
  have hQ : Continuous Q := by fun_prop
  have hlim : Tendsto (fun n : ℕ => Q (1 / ((n : ℝ) + 1))) atTop (𝓝 (Q 0)) :=
    hQ.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have H := ge_of_tendsto hlim
    (Eventually.of_forall fun n => hb (1 / ((n : ℝ) + 1)) (by positivity))
  simpa only [Q, add_zero, sub_zero, one_pow, mul_one] using H
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Sharp Davies–Gaffney decay for actual heat evolution of separated L2 data.
The sets need not be measurable; the support conditions are almost everywhere. -/
theorem regularExhaustionHeat_davies_gaffney [ConnectedSpace M]
    (S T : Set M) {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 < τ)
    (hsep : ∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal r ≤ riemannianEDistOf g x y)
    (F G : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≠ 0 → x ∈ S)
    (hG : ∀ᵐ x ∂riemannianVolumeMeasure I M g, G x ≠ 0 → x ∈ T) :
    |⟪regularExhaustionHeat I g τ hτ F, G⟫_ℝ| ≤
      Real.exp (-(r ^ 2) / (4 * τ)) * ‖F‖ * ‖G‖ := by
  by_cases hs : S.Nonempty
  swap
  · have hzero : F = 0 := by
      apply Lp.ext
      filter_upwards [hF, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
      rw [hz]
      by_contra hx0
      exact hs ⟨x, hx hx0⟩
    simp only [hzero, map_zero, inner_zero_left, abs_zero, norm_zero, mul_zero, zero_mul, le_refl]
  let : NeZero (Module.finrank ℝ (MorseModel (m + 1))) :=
    ⟨by simp only [MorseModel, Module.finrank_pi, Fintype.card_fin]; omega⟩
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (MorseModel (m + 1)) (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := Geometry.Riemannian.HopfRinow.riemMetricSpace (I := I) (M := M)
  have he (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  let ψ : M → ℝ := fun x => min (Metric.infDist x S) r
  have hψ : ∀ x y, edist (ψ x) (ψ y) ≤ riemannianEDistOf g x y := by
    intro x y
    have H := ((Metric.lipschitz_infDist_pt S).min_const r) x y
    simpa only [ENNReal.coe_one, one_mul, he] using H
  have hB (x : M) : |ψ x| ≤ r := by
    rw [abs_of_nonneg (le_min (Metric.infDist_nonneg) hr)]
    exact min_le_right _ _
  have hFψ : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≠ 0 → ψ x ≤ 0 := by
    filter_upwards [hF] with x hx hFx
    change min (Metric.infDist x S) r ≤ 0
    rw [Metric.infDist_zero_of_mem (hx hFx), min_eq_left hr]
  have hGψ : ∀ᵐ x ∂riemannianVolumeMeasure I M g, G x ≠ 0 → r ≤ ψ x := by
    filter_upwards [hG] with x hx hGx
    apply le_min _ le_rfl
    apply (Metric.le_infDist hs).mpr
    intro y hy
    have hh := hsep y hy x (hx hGx)
    rw [← he, edist_dist] at hh
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hh |>.trans_eq (dist_comm y x)
  have hℓ : 0 ≤ r / (2 * τ) := div_nonneg hr (by positivity)
  have hb := regularExhaustionHeat_lipschitz_davies_pairing I g ψ hψ hB hℓ hτ F G hFψ hGψ
  have hopt : (r / (2 * τ)) ^ 2 * τ + (r / (2 * τ)) * (0 - r) =
      -(r ^ 2) / (4 * τ) := by
    field_simp [hτ.ne']
    ring
  simpa only [hopt] using hb

end DifferentialGeometry.Analysis.Parabolic.Dirichlet



end
