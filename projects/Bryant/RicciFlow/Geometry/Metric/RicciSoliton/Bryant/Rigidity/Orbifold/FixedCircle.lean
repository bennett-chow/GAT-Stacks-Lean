/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RotationBasis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.NormalChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Coordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Vanishing of radial constants for the six correcting rotations

The rotation in the coordinate plane spanned by the ith and jth axes fixes the
complementary great circle pointwise. For its angular metric coefficient in a fixed
unit tangent direction, linear growth excludes a radial derivative tending to zero.
This argument takes place entirely in the common smooth exterior chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace BryantOrbifold

/-- A linearly growing coefficient and a decaying product of its derivative with a
convergent radial component force that component's limit to vanish. -/
theorem radial_constant_eq_zero_of_linear_growth (F v : ℝ → ℝ) {c L : ℝ} (hL : 0 < L)
    (hF : ∀ᶠ s in atTop, DifferentiableAt ℝ F s)
    (hgrowth : Tendsto (fun s => F s / s) atTop (𝓝 L))
    (hv : Tendsto v atTop (𝓝 c))
    (hsmall : Tendsto (fun s => v s * deriv F s) atTop (𝓝 0)) : c = 0 := by
  by_contra hc
  have hdiv := hsmall.div hv hc
  have hnz : ∀ᶠ s in atTop, v s ≠ 0 := hv.eventually_ne hc
  have hder : Tendsto (deriv F) atTop (𝓝 0) := by
    rw [zero_div] at hdiv
    apply hdiv.congr'
    filter_upwards [hnz] with s hs
    exact mul_div_cancel_left₀ _ hs
  obtain ⟨a, ha⟩ := eventually_atTop.mp <| hF.and <|
    (hgrowth.eventually (lt_mem_nhds (show 3 * L / 4 < L by linarith))).and <|
    (hgrowth.eventually (gt_mem_nhds (show L < 5 * L / 4 by linarith))).and <|
    hder.eventually (gt_mem_nhds (show 0 < L / 4 by positivity))
  let b := max a 1
  have hab : a ≤ b := le_max_left _ _
  have hb : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  have hbb : b < 2 * b := by linarith
  have h2 := ha (2 * b) (hab.trans hbb.le)
  have h1 := ha b hab
  have hdiff (x : ℝ) (hx : b ≤ x) := (ha x (hab.trans hx)).1
  obtain ⟨x, hx, hdx⟩ := exists_deriv_eq_slope F hbb
    (fun y hy => (hdiff y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => (hdiff y hy.1.le).differentiableWithinAt)
  have hlow := (lt_div_iff₀ (show 0 < 2 * b by positivity)).mp h2.2.1
  have hupp := (div_lt_iff₀ hb).mp h1.2.2.1
  have hd := (ha x (hab.trans hx.1.le)).2.2.2
  rw [hdx] at hd
  have hslope := (div_lt_iff₀ (sub_pos.mpr hbb)).mp hd
  linarith only [hlow, hupp, hslope]

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The ordinary Lie derivative in the fixed angular coordinates, using the
degree-zero angular projection already present in the common chart's metric. -/
def angularLie (C : NormalEndChart g f) (A : Euc 4 →L[ℝ] Euc 4)
    (s : ℝ) (θ t w : Euc 4) : ℝ :=
  fderiv ℝ (fun y => C.angularForm s y t w) θ (A θ) +
    C.angularForm s θ (A t) w + C.angularForm s θ t (A w)

/-- At a fixed point and a fixed tangent, the angular contribution vanishes for
every slice metric, including a nonround metric. -/
theorem angularLie_eq_zero_of_fixed (C : NormalEndChart g f) (A : Euc 4 →L[ℝ] Euc 4)
    {θ t : Euc 4} (hθ : A θ = 0) (ht : A t = 0) (s : ℝ) : angularLie C A s θ t t = 0 := by
  have hz := fun (y : Euc 4) =>
    (mfderiv I₄ I₄ C.chart y).map_zero
  simp only [angularLie, hθ, ht, map_zero, zero_add, NormalEndChart.angularForm,
    NormalEndChart.angularPart, inner_zero_right, zero_smul, sub_zero, chartForm]
  erw [hz (s • θ)]
  simp

/-- Complementary coordinate axes furnish a fixed point and a fixed tangent for
each of the six coordinate plane generators in the corrected-field basis. -/
theorem coordinate_rotation_fixed_frame (i j : Fin 4) (hij : i < j) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let A := planeGenerator (e i) (e j)
    ∃ θ t : Euc 4, ‖θ‖ = 1 ∧ ‖t‖ = 1 ∧ inner ℝ θ t = 0 ∧ A θ = 0 ∧ A t = 0 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hcom : ∀ a b : Fin 4, a < b → ∃ k l : Fin 4,
      k ≠ l ∧ a ≠ k ∧ a ≠ l ∧ b ≠ k ∧ b ≠ l := by decide
  obtain ⟨k, l, hkl, hik, hil, hjk, hjl⟩ := hcom i j hij
  refine ⟨e k, e l, e.orthonormal.norm_eq_one _, e.orthonormal.norm_eq_one _,
    e.orthonormal.inner_eq_zero hkl, ?_, ?_⟩
  · change planeGenerator (e i) (e j) (e k) = 0
    rw [planeGenerator_apply, e.orthonormal.inner_eq_zero hik, e.orthonormal.inner_eq_zero hjk]
    simp
  · change planeGenerator (e i) (e j) (e l) = 0
    rw [planeGenerator_apply, e.orthonormal.inner_eq_zero hil, e.orthonormal.inner_eq_zero hjl]
    simp

/-- The angular metric coefficient is smooth on each normal-flow ray on the exterior. -/
theorem angularForm_differentiableAt (C : NormalEndChart g f) {s : ℝ} (hs : C.start < s)
    {θ : Euc 4} (hθ : ‖θ‖ = 1) (t : Euc 4) :
    DifferentiableAt ℝ (fun r => C.angularForm r θ t t) s := by
  let z := NormalEndChart.angularPart θ t
  have h := (contDiffOn_chartForm (g := g) C.chart z z).contDiffAt
    (C.chart.open_source.mem_nhds (C.ray_mem hs hθ))
  exact ((differentiableAt_id.pow 2).mul ((h.differentiableAt (by simp)).comp s
    (differentiableAt_id.smul_const θ)))

/-- If the tangential strain after replacing its angular velocity by the coordinate
rotation decays, the radial constant vanishes. The tested ray and tangent belong to
the very same normal-flow chart used by the round limit. -/
theorem radial_constant_eq_zero_for_rotation (C : NormalEndChart g f) (hround : C.RoundLimit)
    (i j : Fin 4) (hij : i < j) (v : ℝ → Euc 4 → ℝ) {c : ℝ}
    (hv : ∀ θ : Euc 4, ‖θ‖ = 1 → Tendsto (fun s => v s θ) atTop (𝓝 c))
    (hstrain : let e := EuclideanSpace.basisFun (Fin 4) ℝ
      let A := planeGenerator (e i) (e j)
      ∀ θ t : Euc 4, ‖θ‖ = 1 → ‖t‖ = 1 → inner ℝ θ t = 0 →
        ExpSmall (fun s => v s θ * deriv (fun r => C.angularForm r θ t t) s +
          angularLie C A s θ t t)) : c = 0 := by
  obtain ⟨θ, t, hθ, ht, hperp, hfixed, htfix⟩ := coordinate_rotation_fixed_frame i j hij
  let F s := C.angularForm s θ t t
  have hsmall := (hstrain θ t hθ ht hperp).tendsto_zero
  simp only [angularLie_eq_zero_of_fixed C _ hfixed htfix, add_zero] at hsmall
  have hgrowth := hround θ hθ t t
  have htproj : NormalEndChart.angularPart θ t = t := by simp [NormalEndChart.angularPart, hperp]
  rw [htproj, real_inner_self_eq_norm_sq, ht] at hgrowth
  have hg := hgrowth.const_mul 4
  apply radial_constant_eq_zero_of_linear_growth F (fun s => v s θ) (L := 4) (by norm_num)
    ((eventually_gt_atTop C.start).mono fun _ hs => angularForm_differentiableAt C hs hθ t)
    _ (hv θ hθ) hsmall
  convert hg using 1
  · funext s
    dsimp [F]
    ring
  · norm_num

end BryantOrbifold
