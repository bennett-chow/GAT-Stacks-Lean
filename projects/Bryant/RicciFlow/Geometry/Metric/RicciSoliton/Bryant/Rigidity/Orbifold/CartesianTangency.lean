/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.FixedCircle
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CartesianMixed
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TailAlgebra

/-! # The radial constant from a strain estimate in fixed Cartesian slots

On a ray fixed by a coordinate rotation, a complementary unit tangent is fixed as
well. Evaluation of the genuine Cartesian Lie derivative in these two tangent
slots, multiplied by the square of the potential radius, gives the radial constant
times the derivative of the same angular metric coefficient as in the round limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace BryantOrbifold

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The exact identity at a fixed point and tangent of a linear rotation. -/
theorem fixed_cartesian_strain (C : NormalEndChart g f) (A : Euc 4 →L[ℝ] Euc 4) (c : ℝ)
    {s : ℝ} (hs : C.start < s) {θ t : Euc 4} (hθ : ‖θ‖ = 1) (horth : inner ℝ θ t = 0)
    (hAθ : A θ = 0) (hAt : A t = 0) :
    s ^ 2 * cartesianStrain C.gram (fun y => A y + c • radialDirection y) (s • θ) t t =
      c * deriv (fun r => C.angularForm r θ t t) s := by
  let x := s • θ
  let F := fun y => C.gram y t t
  have hpos := C.start_pos.trans hs
  have hn : ‖x‖ = s := by simp [x, norm_smul, hθ, abs_of_pos hpos]
  have hr : radialDirection x = θ := by
    change ‖x‖⁻¹ • x = θ
    rw [hn]
    simp [x, smul_smul, hpos.ne']
  have hx : 0 < ‖x‖ := hn ▸ hpos
  have hdF : DifferentiableAt ℝ F x := by
    have hd := (contDiffOn_chartForm (g := g) C.chart t t).contDiffAt
      (C.chart.open_source.mem_nhds (C.ray_mem hs hθ))
    exact hd.differentiableAt (by simp)
  have hproj : NormalEndChart.angularPart θ t = t := by simp [NormalEndChart.angularPart, horth]
  have he : (fun r => C.angularForm r θ t t) = fun r => r ^ 2 * F (r • θ) := by
    ext r
    simp only [NormalEndChart.angularForm, hproj]
    rfl
  have ht : HasDerivAt (fun r : ℝ => r • θ) θ s := by simpa using (hasDerivAt_id s).smul_const θ
  have hder := ((hasDerivAt_pow 2 s).mul (hdF.hasFDerivAt.comp_hasDerivAt s ht)).deriv
  change deriv (fun r => r ^ 2 * F (r • θ)) s = _ at hder
  rw [he, hder]
  have hval : A x + c • radialDirection x = c • θ := by simp [x, map_smul, hAθ, hr]
  have hdW : fderiv ℝ (fun y => A y + c • radialDirection y) x t = (c * s⁻¹) • t := by
    change fderiv ℝ ((A : Euc 4 → Euc 4) + c • radialDirection) x t = _
    rw [(A.hasFDerivAt.add ((differentiableAt_radialDirection hx).hasFDerivAt.const_smul c)).fderiv]
    simp only [add_apply, smul_apply, hAt, zero_add, fderiv_radialDirection_apply hx, hr, horth,
      zero_smul, sub_zero, hn, smul_smul]
  change s ^ 2 * (fderiv ℝ F x (A x + c • radialDirection x) +
    C.gram x (fderiv ℝ (fun y => A y + c • radialDirection y) x t) t +
    C.gram x t (fderiv ℝ (fun y => A y + c • radialDirection y) x t)) = _
  rw [hval, hdW]
  simp only [map_smul, smul_apply, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    Function.comp_apply]
  change _ = c * (2 * s * F x + s ^ 2 * fderiv ℝ F x θ)
  change s ^ 2 * (c * fderiv ℝ F x θ + c * s⁻¹ * F x + c * s⁻¹ * F x) = _
  field_simp
  ring

/-- The six constants vanish from order-zero Cartesian strain bounds and a round limit. -/
theorem c_eq_zero_of_fixed_cartesian_strain (C : NormalEndChart g f) (hround : C.RoundLimit)
    (i j : Fin 4) (hij : i < j) (c : ℝ)
    (h : ∀ u v : Euc 4, ShellJetDecay (fun x => cartesianStrain C.gram
      (fun y => planeGenerator (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) y +
        c • radialDirection y) x u v)) : c = 0 := by
  obtain ⟨θ, t, hθ, ht, hperp, hfixed, htfix⟩ := coordinate_rotation_fixed_frame i j hij
  simp only [EuclideanSpace.basisFun_apply] at hfixed htfix
  let A := planeGenerator (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  let Z := fun x => cartesianStrain C.gram (fun y => A y + c • radialDirection y) x t t
  obtain ⟨L, hL, b, hb, R, hR⟩ := (h t t).value
  have hz : ExpSmall (fun s => Z (s • θ)) := by
    refine ⟨L, hL, b, hb, ?_⟩
    filter_upwards [eventually_gt_atTop R, eventually_gt_atTop (0 : ℝ)] with s hs hp
    have hn : ‖s • θ‖ = s := by simp [norm_smul, hθ, abs_of_pos hp]
    simpa only [Z, A, hn, Real.norm_eq_abs] using hR (s • θ) (hn.symm ▸ hs : R < ‖s • θ‖)
  have htail := (hz.pow_mul 2).tendsto_zero
  have hsmall : Tendsto (fun s => c * deriv (fun r => C.angularForm r θ t t) s) atTop (𝓝 0) :=
    htail.congr' ((eventually_gt_atTop C.start).mono (fun s hs =>
      fixed_cartesian_strain C A c hs hθ hperp hfixed htfix))
  have hgrowth := (hround θ hθ t t).const_mul 4
  have htproj : NormalEndChart.angularPart θ t = t := by simp [NormalEndChart.angularPart, hperp]
  rw [htproj, real_inner_self_eq_norm_sq, ht] at hgrowth
  apply radial_constant_eq_zero_of_linear_growth (fun s => C.angularForm s θ t t) (fun _ => c)
    (L := 4) (by norm_num)
    ((eventually_gt_atTop C.start).mono fun _ hs => angularForm_differentiableAt C hs hθ t)
    _ tendsto_const_nhds hsmall
  convert hgrowth using 1
  · ext s
    ring
  · norm_num

end BryantOrbifold
