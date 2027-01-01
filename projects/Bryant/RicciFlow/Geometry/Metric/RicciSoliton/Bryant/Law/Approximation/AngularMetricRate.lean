/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularInterpolation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularStrain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.LevelRate

/-! # Derivative rates for the normalized level metric

The radial extension of each angular coefficient is constant on positive rays.
Thus the hypotheses on the unit sphere give uniform interior estimates on a
fixed shell, to which the power interpolation theorem applies.
-/

noncomputable section
open Filter Set Metric Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The difference with the limiting round metric in fixed Cartesian slots, extended
constantly on the positive rays of the angular variable. -/
def angularMetricError (s : ℝ) (v w θ : E₄) : ℝ :=
  C.normalizedAngularPair s v w θ - ⟪polarTangent θ v, polarTangent θ w⟫_ℝ

private theorem radialDirection_pos_smul (y : E₄) {a : ℝ} (ha : 0 < a) :
    radialDirection (a • y) = radialDirection y := by
  simp [radialDirection, norm_smul, abs_of_pos ha, smul_smul, ha.ne']

theorem normalizedAngularPair_smooth {s : ℝ} (hs : C.start < s) (v w : E₄) {y : E₄}
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (C.normalizedAngularPair s v w) y := by
  exact contDiffAt_const.mul ((C.polarGram_smoothAt v w (p := (s,y)) hs hy).comp y
    (contDiffAt_const.prodMk contDiffAt_id))

private theorem angularMetricError_smooth {s : ℝ} (hs : C.start < s) (v w : E₄) {y : E₄}
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (C.angularMetricError s v w) y :=
  (C.normalizedAngularPair_smooth hs v w hy).sub
    ((polarTangent_smoothAt v hy).inner ℝ (polarTangent_smoothAt w hy))

private theorem shell_ne_zero {y : E₄} (hy : |‖y‖ - 1| < 1 / 2) : y ≠ 0 := by
  apply norm_pos_iff.mp
  linarith only [(abs_lt.mp hy).1]

omit [T3Space M] in
private theorem angularMetricError_pos_smul (s : ℝ) (v w y : E₄) {a : ℝ} (ha : 0 < a) :
    C.angularMetricError s v w (a • y) = C.angularMetricError s v w y := by
  simp only [angularMetricError, normalizedAngularPair, polarGram, polarPoint, polarTangent,
    radialDirection_pos_smul y ha]

/-- A homogeneous degree-zero field has uniform derivative bounds on a fixed annulus
whenever its derivatives are bounded on the central sphere. -/
theorem norm_iteratedFDeriv_shell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E₄ → F) (j : ℕ) (hU : ∀ (a : ℝ), 0 < a → ∀ x, U (a • x) = U x)
    (hs : ∀ x : E₄, x ≠ 0 → ContDiffAt ℝ ∞ U x)
    {x : E₄} (hx : |‖x‖ - 1| < 1/2) :
    ‖iteratedFDeriv ℝ j U x‖ ≤ ‖iteratedFDeriv ℝ j U (radialDirection x)‖ * 2 ^ j := by
  let a := ‖x‖⁻¹
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr (shell_ne_zero hx)
  have ha : 0 < a := inv_pos.mpr hx₀
  let L : E₄ →L[ℝ] E₄ := a • ContinuousLinearMap.id ℝ E₄
  let S := {z : E₄ | z ≠ 0}
  have hS : IsOpen S := isOpen_ne
  have hpre := hS.preimage L.continuous
  have hx' : L x ∈ S := smul_ne_zero ha.ne' (shell_ne_zero hx)
  have he := L.iteratedFDerivWithin_comp_right (n := ∞)
    (fun z hz => (hs z hz).contDiffWithinAt) hS.uniqueDiffOn hpre.uniqueDiffOn hx' (i := j)
    (by simp)
  change iteratedFDerivWithin ℝ j (U ∘ L) (L ⁻¹' S) x =
    (iteratedFDerivWithin ℝ j U S (L x)).compContinuousLinearMap (fun _ => L) at he
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := U ∘ L) j hpre hx',
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := U) j hS hx'] at he
  have hL : U ∘ L = U := funext (hU a ha)
  rw [hL] at he
  have hnorm := (iteratedFDeriv ℝ j U (L x)).norm_compContinuousLinearMap_le (fun _ => L)
  rw [← he] at hnorm
  apply hnorm.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply pow_le_pow_left₀ (norm_nonneg L)
  calc
    ‖L‖ ≤ ‖a‖ * 1 := by
      change ‖a • ContinuousLinearMap.id ℝ E₄‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E₄))
        (norm_nonneg _)
    _ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos ha, mul_one]
      change ‖x‖⁻¹ ≤ 2
      apply (inv_le_iff_one_le_mul₀ hx₀).mpr
      linarith only [(abs_lt.mp hx).1]

/-- Bounded angular jets from the spherical-end theorem also bound every jet
of the difference with the given limiting metric. -/
theorem BoundedAngularMetricJets.angularMetricError {C : NormalEndChart g f}
    (hj : C.BoundedAngularMetricJets) (v w : E₄) :
    AngularBoundedJets (fun s => C.angularMetricError s v w) := by
  intro j
  let B (x : E₄) := ⟪polarTangent x v, polarTangent x w⟫_ℝ
  have hB (x : E₄) (hx : x ≠ 0) : ContDiffAt ℝ ∞ B x :=
    (polarTangent_smoothAt v hx).inner ℝ (polarTangent_smoothAt w hx)
  let S := sphere (0 : E₄) 1
  have hunit (x : E₄) (hx : x ∈ S) : ‖x‖ = 1 := by simpa [S, mem_sphere] using hx
  have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j B x‖) S := by
    intro x hx
    have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit x hx]; norm_num)
    exact ((hB x hn).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : E₄) 1).bddAbove_image hcont
  obtain ⟨J, hJ, hjs⟩ := hj v w j
  refine ⟨1/2, by norm_num, (J + |K|) * 2 ^ j, by positivity, ?_⟩
  filter_upwards [hjs, eventually_gt_atTop C.start] with s hjs hs
  intro x hx
  let θ := radialDirection x
  have hθ : ‖θ‖ = 1 := norm_radialDirection (norm_pos_iff.mpr (shell_ne_zero hx))
  have hθ' : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  have hθS : θ ∈ S := by simpa [S, mem_sphere] using hθ
  have hKθ : ‖iteratedFDeriv ℝ j B θ‖ ≤ |K| := (hK ⟨θ, hθS, rfl⟩).trans (le_abs_self _)
  have h₀ : ‖iteratedFDeriv ℝ j (C.angularMetricError s v w) θ‖ ≤ J + |K| := by
    change ‖iteratedFDeriv ℝ j (C.normalizedAngularPair s v w - B) θ‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((C.normalizedAngularPair_smooth hs v w hθ').of_le (by simp))
      ((hB θ hθ').of_le (by simp))]
    exact (norm_sub_le ..).trans (add_le_add (hjs θ hθ) hKθ)
  simpa only [neg_zero, Real.rpow_zero, mul_one] using
    (norm_iteratedFDeriv_shell _ j (fun a ha => fun x => C.angularMetricError_pos_smul s v w x ha)
      (fun y hy => C.angularMetricError_smooth hs v w hy) hx).trans
      (mul_le_mul_of_nonneg_right h₀ (by positivity))

/-- Every fixed angular derivative converges uniformly with any rate below the
power obtained from the tangential Ricci defect in the normal-flow evolution. -/
theorem angularMetricError_jet_rate (hs : PositiveSolitonChart g f) (hr : C.RoundLimit)
    (hj : C.BoundedAngularMetricJets) (v w : E₄) (j : ℕ) {q q' : ℝ} (hq : 0 < q) (hqq : q' < q)
    (hR : ∀ᶠ s : ℝ in atTop, ∀ θ : E₄, ‖θ‖ = 1 → metricScalarAt g (C.chart (s • θ)) < 1)
    (hD : ∃ D ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ θ : E₄, ‖θ‖ = 1 →
      |C.angularEvolutionDefect s θ v w| ≤ D * s ^ (-q)) :
    AngularPowerBound (fun s => iteratedFDeriv ℝ j (C.angularMetricError s v w)) q' := by
  apply AngularPowerBound.iteratedFDeriv_of_boundedJets j hq hqq _ _ (hj.angularMetricError v w)
  · obtain ⟨D, hD, hd⟩ := hD
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hd.and hR)
    refine ⟨1/2, by norm_num, D / 4 / q, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop S, eventually_gt_atTop C.start] with s h₁ h₂
    intro x hx
    let θ := radialDirection x
    have hθ : ‖θ‖ = 1 := norm_radialDirection (norm_pos_iff.mpr (shell_ne_zero hx))
    have hb := C.angularForm_rate_of_Ricci_defect hs hr hq h₂ hθ v w
      (fun t ht => (hS t (h₁.trans ht)).2 θ hθ) (fun t ht => (hS t (h₁.trans ht)).1 θ hθ)
    change |(s / 4) * C.polarGram v w (s, x) - ⟪angularPart θ v, angularPart θ w⟫_ℝ| ≤ _
    rwa [C.normalizedPolarGram_eq_level v w (C.start_pos.trans h₂)]
  · refine ⟨1/2, by norm_num, ?_⟩
    filter_upwards [eventually_gt_atTop C.start] with s hs
    exact fun y hy => C.angularMetricError_smooth hs v w (shell_ne_zero hy)

end BryantBlueprint.NormalEndChart
