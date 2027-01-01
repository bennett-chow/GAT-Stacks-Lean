/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.StrainReplacement

/-! # Estimates for a harmonic exterior field obtained from a bounded correction -/

noncomputable section
open Bundle Set Filter Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem BryantLaw
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

private theorem derivative_and_strain_of_germ (U V : Vec) {x : M}
    (he : ∀ᶠ y in 𝓝 x, U y = V y) :
    metricNabla0S g (metricDualOneForm g U) x = metricNabla0S g (metricDualOneForm g V) x ∧
    vectorStrainField g U x = vectorStrainField g V x := by
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq U.mdifferentiableAt
    V.mdifferentiableAt Filter.univ_mem he
  have hd : metricNabla0S g (metricDualOneForm g U) x =
      metricNabla0S g (metricDualOneForm g V) x := by
    apply tensor0SSpace_ext 2 x
    intro v
    have hv : v = vec2 (I := I₄) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    rw [hv, metricNabla_metricDualOneForm, metricNabla_metricDualOneForm, hc]
  refine ⟨hd, ?_⟩
  apply tensor0SSpace_ext 2 x
  intro v
  have hv : v = vec2 (I := I₄) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  rw [hv, vectorStrainField_realizes, vectorStrainField_realizes,
    lieDerivMetric_eq_symm_metricNabla, lieDerivMetric_eq_symm_metricNabla, hd]

/-- The exterior needs no compact interior: it suffices that the correcting
field is bounded there, solves the cutoff equation, and that the cutoff agrees
with the designated normal-chart rotation sufficiently far out. -/
theorem NormalEndChart.exterior_rotation_estimates (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (K : Euc 4 →L[ℝ] Euc 4) (U Ug S W : Vec) (hU : ∀ᶠ x in L∞, C.chartField U x = K x)
    {u A : ℝ} (hA : 0 ≤ A) (hS : ∀ x, √(g.inner x (S x) (S x)) ≤ A)
    (hUg : ∀ x, u ≤ f x → Ug x = U x) (hW : W = Ug + (-1 : ℝ) • S)
    (hL : ∀ x, weightedVectorLaplacian g (-f) S x = weightedVectorLaplacian g (-f) Ug x)
    {t e B D J : ℝ} (he : 0 < e) (hB : 0 ≤ B) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hq : ∀ x, t ≤ f x → let q := weightedVectorLaplacian g (-f) U x
      √(g.inner x q q) ≤ B * (f x) ^ (-e - 1))
    (hd : ∀ x, t ≤ f x → let Q := weightedVectorLaplacianSection g (-f) U
      √(tensorSquare g (metricNabla0S g (metricDualOneForm g Q)) x) ≤ D / (f x * √(f x)))
    (hj : ∀ x, t ≤ f x → tensorSquare g (vectorStrainField g U) x ≤ J / f x) :
    (∀ᶠ x in L∞, C.gram x (C.chartField W x - K x) (C.chartField W x - K x) ≤ A ^ 2) ∧
    ∃ L t' : ℝ, 0 ≤ L ∧ ∀ x, t' ≤ f x → tensorSquare g (vectorStrainField g W) x ≤ L / f x := by
  have hg (x : M) (hx : u < f x) : ∀ᶠ y in 𝓝 x, Ug y = U y :=
    (f.contMDiff.continuous.continuousAt.eventually (Ioi_mem_nhds hx)).mono
      fun y hy => hUg y (le_of_lt hy)
  constructor
  · filter_upwards [hU, C.eventually_source,
      (tendsto_comap (f := (norm : Euc 4 → ℝ)) (x := atTop)).eventually (eventually_ge_atTop u)]
      with z hz hzc hzu
    let y := C.chart z
    have hpush : mfderiv I₄ I₄ C.chart z (C.chartField W z - K z) = -S y := by
      have hh := (mfderiv I₄ I₄ C.chart z).map_sub (C.chartField W z) (K z)
      refine hh.trans ?_
      rw [← hz, C.chartField_push W hzc, C.chartField_push U hzc, hW]
      change Ug y + (-1 : ℝ) • S y - U y = -S y
      rw [hUg y (by change u ≤ f (C.chart z); rw [C.potential_eq z hzc]; exact hzu)]
      simp
    change g.inner y (mfderiv I₄ I₄ C.chart z _) (mfderiv I₄ I₄ C.chart z _) ≤ A ^ 2
    rw [hpush]
    simp only [map_neg, neg_apply, neg_neg]
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg g y _)] using
      (sq_le_sq₀ (Real.sqrt_nonneg _) hA).mpr (hS y)
  let s := max (max t (u + 1)) 1
  have ht (x : M) (hx : s ≤ f x) : t ≤ f x := (le_max_left ..).trans ((le_max_left ..).trans hx)
  have hu (x : M) (hx : s ≤ f x) : u < f x :=
    (lt_add_one u).trans_le ((le_max_right ..).trans ((le_max_left ..).trans hx))
  let Q := weightedVectorLaplacianSection g (-f) Ug
  let P := weightedVectorLaplacianSection g (-f) U
  have hQP (x : M) (hx : u < f x) : Q x = P x :=
    (weightedVectorLaplacianSection_apply ..).trans
      ((weightedVectorLaplacian_congr_locally (-f) Ug U (hg x hx)).trans
        (weightedVectorLaplacianSection_apply ..).symm)
  have hb (x : M) (hx : s ≤ f x) : √(g.inner x (Q x) (Q x)) ≤ B / f x := by
    rw [hQP x (hu x hx), show P x = _ from weightedVectorLaplacianSection_apply g (-f) U x]
    apply (hq x (ht x hx)).trans
    have hone := (le_max_right (max t (u + 1)) 1).trans hx
    have hp := zero_lt_one.trans_le hone
    rw [show -e - 1 = -e + (-1) by ring, Real.rpow_add hp, Real.rpow_neg_one, ← mul_assoc,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB
      (Real.rpow_le_one_of_one_le_of_nonpos hone (neg_nonpos.mpr he.le))) (inv_nonneg.mpr hp.le)
  have hd' (x : M) (hx : s ≤ f x) :
      √(tensorSquare g (metricNabla0S g (metricDualOneForm g Q)) x) ≤ D / (f x * √(f x)) := by
    have heq := (f.contMDiff.continuous.continuousAt.eventually (Ioi_mem_nhds (hu x hx))).mono
      (fun y hy => hQP y hy)
    change √(normSq0S g x 2 (metricNabla0S g (metricDualOneForm g Q) x)) ≤ _
    rw [(derivative_and_strain_of_germ (g := g) Q P heq).1]
    exact hd x (ht x hx)
  obtain ⟨k, hk, v, hv⟩ := C.correcting_field_gradient_decay hs hc S Q
    (fun x => (hL x).trans (weightedVectorLaplacianSection_apply ..).symm) hA hB hD
    (fun x _ => hS x) hb hd'
  refine ⟨2 * J + 8 * k, max s v, by positivity, fun x hx => ?_⟩
  have hsx := (le_max_left s v).trans hx
  have h1 := hj x (ht x hsx)
  have h2 := (vectorStrainField_norm_le S x).trans (mul_le_mul_of_nonneg_left
    (hv x ((le_max_right s v).trans hx)) (by norm_num))
  have hadd := normSq0S_sub_le g x 2 (vectorStrainField g Ug x) (vectorStrainField g S x)
  rw [hW]
  change normSq0S g x 2 (vectorStrainField g (Ug + (-1 : ℝ) • S) x) ≤ _
  rw [vectorStrainField_subtraction]
  rw [(derivative_and_strain_of_germ (g := g) Ug U (hg x (hu x hsx))).2] at *
  change normSq0S g x 2 (vectorStrainField g U x) ≤ J / f x at h1
  change normSq0S g x 2 (vectorStrainField g S x) ≤ 4 * (k / f x) at h2
  rw [add_div]
  linarith only [hadd, h1, h2, show 2 * J / f x = 2 * (J / f x) by ring,
    show 8 * k / f x = 8 * (k / f x) by ring]

end BryantBlueprint
