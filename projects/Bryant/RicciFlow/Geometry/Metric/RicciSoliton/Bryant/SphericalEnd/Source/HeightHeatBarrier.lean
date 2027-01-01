/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.PotentialCutoff
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftMaximum
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatHeightComparison

/-! # Spatial upper supports for heat comparison in steady coordinates -/

noncomputable section
open Set Filter Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)

/-- The generator in the geometric presentation is the weighted Laplacian
with weight equal to the negative of the outward steady potential. -/
theorem steadyHeatOperator_eq_weighted (u : C^∞⟮I₄, M; ℝ⟯) (x : M) :
    laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x) =
      weightedLaplacian g (-f) u x := by
  have he : (-1 : ℝ) • (f : M → ℝ) = ⇑(-f) := by funext y; simp
  have hn : gradFun g (⇑(-f)) x = (-1 : ℝ) • gradFun g f x := by
    rw [← he]
    exact Operator.gradFun_const_smul g (-1) (f.contMDiff.mdifferentiable (by simp) x)
  rw [weightedLaplacian_apply, laplacian_levi_eq g u.contMDiff]
  change _ = _ - g.inner x (gradFun g (⇑(-f)) x) (gradFun g u x)
  rw [hn]
  simp only [map_smul, smul_apply, smul_eq_mul,neg_one_mul,sub_neg_eq_add]
  rfl

/-- The exponential of minus one half the normalized potential is a positive
supersolution with decay rate one quarter. -/
theorem weightedLaplacian_exp_neg_half {E : ℝ} {x : M}
    (hL : weightedLaplacian g (-f) f x = E) (hgrad : normGradSqFun g f x ≤ E) :
    let φ : ℝ → ℝ := fun r => Real.exp (-(1/2 : ℝ) * r)
    let H : C^∞⟮I₄, M; ℝ⟯ := ⟨φ ∘ f, (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contMDiff.comp f.contMDiff⟩
    weightedLaplacian g (-f) H x ≤ -(E/4) * H x := by
  let φ : ℝ → ℝ := fun r => Real.exp (-(1/2 : ℝ) * r)
  have hsm : ContDiff ℝ ∞ φ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hd (r : ℝ) : HasDerivAt φ (-(1/2 : ℝ) * φ r) r := by
    convert (((hasDerivAt_id r).const_mul (-(1/2 : ℝ))).exp) using 1 <;>
      simp [φ,mul_comm]
  have he : deriv φ = fun r => -(1/2 : ℝ) * φ r := funext fun r => (hd r).deriv
  have hdd (r : ℝ) : deriv (deriv φ) r = (1/4 : ℝ) * φ r := by
    rw [he, ((hd r).const_mul (-(1/2 : ℝ))).deriv]
    ring
  change weightedLaplacian g (-f) ⟨φ ∘ f, _⟩ x ≤ -(E/4) * φ (f x)
  rw [weightedLaplacian_scalar_comp g (-f) f hsm x, hdd, (hd _).deriv,hL]
  have hp := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ φ (f x) from (Real.exp_pos _).le)
  linarith only [hp]

/-- An upper support of distance can be turned into one for a flattened
quadratic exhaustion, including on the interface where distance equals R. -/
theorem exists_flat_distance_support {d : M → ℝ} (hd : Continuous d) {R : ℝ}
    (hR : 1 ≤ R) {B : ℝ} (hB : 0 ≤ B) (x : M)
    (hs : R ≤ d x → ∃ ρ : C^∞⟮I₄, M; ℝ⟯, ρ x = d x ∧
      (∀ᶠ y in 𝓝 x, d y ≤ ρ y) ∧ normGradSqFun g ρ x = 1 ∧
      weightedLaplacian g (-f) ρ x ≤ 6 / d x + B) :
    let χ := fun y => 1 + (max (d y - R) 0)^2
    ∃ β : C^∞⟮I₄, M; ℝ⟯, β x = χ x ∧ (∀ᶠ y in 𝓝 x, χ y ≤ β y) ∧
      weightedLaplacian g (-f) β x ≤ (8 + B) * χ x := by
  by_cases h : R ≤ d x
  · obtain ⟨ρ,he,hup,hgrad,hL⟩ := hs h
    let ψ := fun r : ℝ => 1 + (r - R)^2
    have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add ((contDiff_id.sub contDiff_const).pow _)
    let β : C^∞⟮I₄, M; ℝ⟯ := ⟨ψ ∘ ρ, hψ.contMDiff.comp ρ.contMDiff⟩
    refine ⟨β,?_,?_,?_⟩
    · change 1 + (ρ x - R)^2 = 1 + (max (d x-R) 0)^2
      rw [he,max_eq_left (sub_nonneg.mpr h)]
    · filter_upwards [hup] with y hy
      change 1 + (max (d y - R) 0)^2 ≤ 1 + (ρ y - R)^2
      by_cases hy' : R ≤ d y
      · rw [max_eq_left (sub_nonneg.mpr hy')]
        exact add_le_add_right (pow_le_pow_left₀ (sub_nonneg.mpr hy') (by linarith) 2) 1
      · rw [max_eq_right (by linarith : d y - R ≤ 0)]
        nlinarith [sq_nonneg (ρ y - R)]
    · have h₁ : deriv ψ = fun r : ℝ => 2 * (r-R) := by
        funext r
        convert ((((hasDerivAt_id r).sub_const R).pow 2).const_add 1).deriv using 1 <;> simp [ψ]
      have h₂ (r : ℝ) : deriv (deriv ψ) r = 2 := by
        rw [h₁]
        convert (((hasDerivAt_id r).sub_const R).const_mul 2).deriv using 1 <;> simp
      change weightedLaplacian g (-f) ⟨ψ ∘ ρ,_⟩ x ≤ (8+B) * (1+(max (d x-R) 0)^2)
      rw [weightedLaplacian_scalar_comp g (-f) ρ hψ x, h₂,h₁,hgrad,he,
        max_eq_left (sub_nonneg.mpr h)]
      have hd0 : 0 < d x := by linarith
      have h6 : 6 / d x ≤ 6 := (div_le_iff₀ hd0).2 (by linarith)
      have hh := mul_le_mul_of_nonneg_left (hL.trans (by linarith : 6 / d x + B ≤ 6+B))
        (show 0 ≤ 2 * (d x-R) by linarith)
      have hp := mul_nonneg (show 0 ≤ 6+B by linarith) (sq_nonneg (d x-R-1))
      nlinarith only [hh,hp,sq_nonneg (d x-R)]
  · let β : C^∞⟮I₄, M; ℝ⟯ := ContMDiffMap.const (1 : ℝ)
    refine ⟨β,?_,?_,?_⟩
    · change (1:ℝ) = 1 + (max (d x-R) 0)^2
      rw [max_eq_right (by linarith : d x-R ≤ 0)]; norm_num
    · filter_upwards [hd.continuousAt.eventually_lt_const (lt_of_not_ge h)] with y hy
      change 1 + (max (d y-R) 0)^2 ≤ 1
      rw [max_eq_right (by linarith : d y-R ≤ 0)]; norm_num
    · rw [show weightedLaplacian g (-f) β x = 0 from weightedLaplacian_const g (-f) 1 x]
      positivity

/-- Contact with a possibly nonsmooth exhaustion can be tested by a
separately chosen supporting smooth germ. The two smooth terms can in
particular be a heat solution and a positive supersolution. -/
theorem weighted_contact_sub {u v β : C^∞⟮I₄, M; ℝ⟯} {χ : M → ℝ}
    {x : M} {c : ℝ} (hc : 0 ≤ c) (he : β x = χ x)
    (hup : ∀ᶠ y in 𝓝 x, χ y ≤ β y)
    (hm : IsLocalMax (fun y => u y - v y - c * χ y) x) :
    weightedLaplacian g (-f) u x - weightedLaplacian g (-f) v x ≤
      c * weightedLaplacian g (-f) β x := by
  let W := u + (-1 : ℝ) • v + (-c) • β
  have hw : IsLocalMax (W : M → ℝ) x := by
    filter_upwards [hm,hup] with y hy hb
    change u y - v y - c * χ y ≤ u x - v x - c * χ x at hy
    change u y + -1 * v y + -c * β y ≤ u x + -1 * v x + -c * β x
    rw [he]
    linarith only [hy,mul_le_mul_of_nonneg_left hb hc]
  have ht := weightedLaplacian_nonpos_of_localMax g (-f) W hw
  dsimp only [W] at ht
  rw [weightedLaplacian_add,weightedLaplacian_add,weightedLaplacian_const_smul,
    weightedLaplacian_const_smul] at ht
  linarith

end BryantBlueprint.SphericalEnd
