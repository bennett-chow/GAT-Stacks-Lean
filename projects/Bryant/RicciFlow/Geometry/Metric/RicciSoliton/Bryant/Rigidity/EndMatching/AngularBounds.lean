/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.MetricEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Shear
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TailAlgebra

/-! # Uniform estimates on Cartesian tangent test vectors in the angular evolution -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Euclidean unit angular direction of an exterior point. -/
def radialDirection (x : Euc 4) : Euc 4 := ‖x‖⁻¹ • x

theorem norm_radialDirection {x : Euc 4} (hx : 0 < ‖x‖) : ‖radialDirection x‖ = 1 := by
  simp [radialDirection, norm_smul, hx.ne']

theorem norm_smul_radialDirection {x : Euc 4} (hx : 0 < ‖x‖) : ‖x‖ • radialDirection x = x := by
  simp [radialDirection, smul_smul, hx.ne']

theorem radialDirection_ray {s : ℝ} (hs : 0 < s) {θ : Euc 4} (hθ : ‖θ‖ = 1) :
    radialDirection (s • θ) = θ := by
  simp [radialDirection, norm_smul, hθ, abs_of_pos hs, smul_smul, hs.ne']

theorem norm_angularPart_le (θ v : Euc 4) (hθ : ‖θ‖ = 1) : ‖angularPart θ v‖ ≤ 2 * ‖v‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul, hθ, mul_one]
  have hi := abs_real_inner_le_norm θ v
  rw [hθ, one_mul] at hi
  change ‖v‖ + |⟪θ, v⟫_ℝ| ≤ _
  linarith

/-- The actual level-tangent vector obtained by pushing forward the Cartesian projection. -/
def tangentVector (x v : Euc 4) : TangentSpace I₄ (C.chart x) :=
  mfderiv I₄ I₄ C.chart x (angularPart (radialDirection x) v)

theorem tangentVector_level {x : Euc 4} (hx : x ∈ C.chart.source) (v : Euc 4) :
    g.inner _ (gradFun g f (C.chart x)) (C.tangentVector x v) = 0 :=
  (C.gradient_chart hx _).trans (inner_angularPart _ _ (norm_radialDirection
    (C.start_pos.trans ((C.source_iff x).mp hx))))

/-- The operator norms of the zeroth and first metric jets are bounded by the same
power of the height on a sufficiently remote exterior. -/
theorem gramNorm_bounds (hg : PolynomialJetGrowth C.gram) :
    ∃ m : ℕ, ∀ᶠ x in ∞₄, ‖C.gram x‖ ≤ ‖x‖ ^ m ∧ C.gramDerivativeNorm x ≤ ‖x‖ ^ m := by
  obtain ⟨m, hm⟩ := hg 1
  refine ⟨m, hm.mono (fun x hx => ⟨?_, ?_⟩)⟩
  · simpa only [norm_iteratedFDeriv_zero] using hx 0 (by decide)
  · simpa only [gramDerivativeNorm, norm_iteratedFDeriv_one] using hx 1 le_rfl

/-- Polynomial bounds for the metric and its inverse in the fixed transported chart
imply the contraction assumptions of the scalar equation. -/
theorem polynomialMetricBounds_of_gram [T2Space M] (hg : PolynomialJetGrowth C.gram)
    (hinv : ∃ k : ℕ, ∀ᶠ x in ∞₄, ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ ^ k * C.gram x v v) :
    C.PolynomialMetricBounds := by
  obtain ⟨k, hk⟩ := hinv
  obtain ⟨m, hm⟩ := C.gramNorm_bounds hg
  have he : ∀ᶠ x in ∞₄, C.gramDerivativeNorm x ≤ ‖x‖ ^ (max k m) ∧
      ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ ^ (max k m) * C.gram x v v := by
    filter_upwards [hk, hm, tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))]
      with x hkx hmx hx
    refine ⟨hmx.2.trans (pow_le_pow_right₀ hx (le_max_right ..)), fun v => (hkx v).trans ?_⟩
    apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (le_max_left ..))
    exact metric_inner_self_nonneg g _ _
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp he)
  exact ⟨max k m, S, fun x hx => hS ‖x‖ hx.le x rfl⟩

theorem tangent_paired_bound {x : Euc 4} (hx : 0 < ‖x‖) {J : ℝ}
    (hJ : ‖C.gram x‖ ≤ J) (v w : Euc 4) :
    |g.inner _ (C.tangentVector x v) (C.tangentVector x w)| ≤ J * (2 * ‖v‖) * (2 * ‖w‖) := by
  let θ := radialDirection x
  apply ((C.gram x).le_opNorm₂ (angularPart θ v) (angularPart θ w)).trans
  have hp := (norm_nonneg _).trans hJ
  gcongr <;> exact norm_angularPart_le _ _ (norm_radialDirection hx)

/-- Intrinsic trace-free angular Ricci bounds retain exponential decay after testing
on Cartesian angular vectors. Their soliton lengths may have polynomial growth. -/
theorem tangentShear_value [T2Space M] (hg : PolynomialJetGrowth C.gram)
    (hS : C.TangentialRicciSmall) (v w : Euc 4) :
    TailExp norm (fun x => C.tangentialShear x (C.tangentVector x v) (C.tangentVector x w)) := by
  obtain ⟨K, hK, a, ha, T, hT⟩ := hS
  obtain ⟨m, hm⟩ := C.gramNorm_bounds hg
  let e := fun s : ℝ => K * Real.exp (-a * s)
  have he (s : ℝ) : 0 < e s := mul_pos hK (Real.exp_pos _)
  have he' : ExpSmall e := ⟨K, hK, a, ha, .of_forall (fun s => (abs_of_pos (he s)).le)⟩
  let L := 1 + (2 * ‖v‖) * (2 * ‖w‖)
  have hL : 0 < L := by dsimp [L]; positivity
  apply ((he'.pow_mul (m * 2)).comp_height norm).of_norm_le_mul hL
  filter_upwards [hm, tendsto_comap.eventually (eventually_gt_atTop C.start),
    tendsto_comap.eventually (eventually_gt_atTop T),
    tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))] with x hmx hx hTx hx₁
  have hp := C.start_pos.trans hx
  have hmember := (C.source_iff x).mpr hx
  have hh := hT x hTx (C.tangentVector x v) (C.tangentVector x w)
    (C.tangentVector_level hmember v) (C.tangentVector_level hmember w)
  let J := ‖x‖ ^ m
  have hJ : 1 ≤ J := one_le_pow₀ hx₁
  have hJ₀ : 0 ≤ J := le_trans zero_le_one hJ
  have hlen (z : Euc 4) : √(g.inner _ (C.tangentVector x z) (C.tangentVector x z)) ≤
      J * (2 * ‖z‖) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    apply (le_abs_self _).trans ((C.tangent_paired_bound hp hmx.1 z z).trans ?_)
    change J * (2 * ‖z‖) * (2 * ‖z‖) ≤ _
    nlinarith only [mul_nonneg (sq_nonneg (2 * ‖z‖))
      (mul_nonneg hJ₀ (sub_nonneg.mpr hJ))]
  change |C.tangentialShear x _ _| ≤ L * |‖x‖ ^ (m * 2) * e ‖x‖|
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hp.le _) (he _).le), pow_mul]
  apply hh.trans
  calc
    _ ≤ e ‖x‖ * (J * (2 * ‖v‖)) * (J * (2 * ‖w‖)) := by
      gcongr <;> exact hlen _
    _ ≤ L * (J ^ 2 * e ‖x‖) := by
      dsimp only [L]
      linarith only [mul_nonneg (sq_nonneg J) (he ‖x‖).le]

end BryantBlueprint.NormalEndChart
