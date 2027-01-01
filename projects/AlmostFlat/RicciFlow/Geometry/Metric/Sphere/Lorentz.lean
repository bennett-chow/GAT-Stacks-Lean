/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.LorentzBoost
import RicciFlow.BamlerKleinerSmale.Normalization.Factor
import RicciFlow.Geometry.Metric.SmoothMetricConformalTopology
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Lorentz diffeomorphisms of the round three-sphere

Projectivizing the future null cone gives an actual smooth sphere diffeomorphism,
including at zero parameter. Its derivative and metric identities use the actual
sphere inclusion and the pinned round metric.
-/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere

namespace SphereLorentz

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- The actual positive smooth denominator on the round sphere. -/
def denominator (c : Ambient) : PositiveSmoothFunctions (EuclideanSpace ℝ (Fin 3)) Carrier :=
  SphericalNormalization.factor c
    (SphericalNormalization.sphereCoordinates (ContMDiffMap.id (I := 𝓡 3) (M := Carrier)))

/-- The positive denominator is precisely the time coordinate of the boost. -/
theorem denominator_apply (c : Ambient) (x : Carrier) :
    (denominator c).val x = LorentzBoost.radius c - ⟪c, x.val⟫_ℝ := by
  rw [denominator, SphericalNormalization.factor_apply,
    SphericalNormalization.toEuclidean_sphereCoordinates]
  rfl

/-- The ambient formula; no division by the parameter norm is used. -/
def ambientMap (c x : Ambient) : Ambient :=
  (LorentzBoost.radius c - ⟪c, x⟫_ℝ)⁻¹ •
    (x + (⟪c, x⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c)

private theorem denominator_pos (c : Ambient) (x : Carrier) :
    0 < LorentzBoost.radius c - ⟪c, x.val⟫_ℝ := by
  rw [← denominator_apply]
  exact (denominator c).property x

private theorem ambientMap_norm (c : Ambient) (x : Carrier) :
    ‖ambientMap c x.val‖ = 1 := by
  have h := LorentzBoost.bilinear_boost c (1, x.val) (1, x.val)
  simp only [LorentzBoost.boostCLM_apply, LorentzBoost.bilinear, mul_one,
    real_inner_self_eq_norm_sq] at h
  have hx : ‖x.val‖ = 1 := norm_inclusion x
  rw [hx] at h
  have hp := denominator_pos c x
  have hn : ‖x.val + (⟪c, x.val⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c‖ =
      LorentzBoost.radius c - ⟪c, x.val⟫_ℝ := by
    nlinarith [norm_nonneg
      (x.val + (⟪c, x.val⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c)]
  rw [ambientMap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), hn]
  exact inv_mul_cancel₀ hp.ne'

private theorem projective_pair (c : Ambient) (x : Carrier) :
    (1, ambientMap c x.val) =
      (LorentzBoost.radius c - ⟪c, x.val⟫_ℝ)⁻¹ •
        LorentzBoost.boostCLM c (1, x.val) := by
  rw [LorentzBoost.boostCLM_apply]
  apply Prod.ext
  · simp only [Prod.smul_fst, smul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ (denominator_pos c x).ne').symm
  · rfl

private theorem ambientMap_inverse (c : Ambient) (x : Carrier) :
    ambientMap (-c) (ambientMap c x.val) = x.val := by
  have h := congrArg (LorentzBoost.boostCLM (-c)) (projective_pair c x)
  rw [map_smul, LorentzBoost.boostCLM_neg_apply] at h
  rw [LorentzBoost.boostCLM_apply] at h
  have ht := congrArg Prod.fst h
  have hx := congrArg Prod.snd h
  simp only [mul_one, Prod.smul_fst, smul_eq_mul] at ht
  simp only [Prod.smul_snd] at hx
  rw [ambientMap, ht, hx, inv_inv, smul_smul,
    mul_inv_cancel₀ (denominator_pos c x).ne', one_smul]

private theorem contMDiff_ambientMap (c : Ambient) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Ambient) ∞ (fun x : Carrier => ambientMap c x.val) := by
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, Ambient) ∞ (Subtype.val : Carrier → Ambient) :=
    contMDiff_coe_sphere
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : Carrier => ⟪c, x.val⟫_ℝ) :=
    (innerSL ℝ c).contMDiff.comp hi
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun x : Carrier => (LorentzBoost.radius c - ⟪c, x.val⟫_ℝ)⁻¹) := by
    convert (PositiveSmoothFunctions.inv (denominator c)).val.contMDiff using 1
    funext x
    simp only [PositiveSmoothFunctions.inv_apply, denominator_apply]
  convert hd.smul
    (hi.add (((hp.mul (contMDiff_const (c := (LorentzBoost.radius c + 1)⁻¹))).sub
      (contMDiff_const (c := (1 : ℝ)))).smul (contMDiff_const (c := c)))) using 1
  funext x
  simp only [ambientMap, div_eq_mul_inv, Pi.mul_apply]
  rfl

/-- The Lorentz sphere diffeomorphism, with inverse obtained by negating the parameter. -/
def diffeomorph (c : Ambient) : Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Carrier where
  toFun x := ⟨ambientMap c x.val, by
    simpa only [mem_sphere_zero_iff_norm] using ambientMap_norm c x⟩
  invFun x := ⟨ambientMap (-c) x.val, by
    simpa only [mem_sphere_zero_iff_norm] using ambientMap_norm (-c) x⟩
  left_inv x := Subtype.ext (ambientMap_inverse c x)
  right_inv x := Subtype.ext (by simpa using ambientMap_inverse (-c) x)
  contMDiff_toFun := (contMDiff_ambientMap c).codRestrict_sphere _
  contMDiff_invFun := (contMDiff_ambientMap (-c)).codRestrict_sphere _

/-- Literal point values of the actual diffeomorphism. -/
theorem diffeomorph_apply (c : Ambient) (x : Carrier) :
    (diffeomorph c x).val = (LorentzBoost.radius c - ⟪c, x.val⟫_ℝ)⁻¹ •
      (x.val + (⟪c, x.val⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c) := rfl

/-- The inverse is the same formula at the negative parameter. -/
@[simp]
theorem diffeomorph_symm (c : Ambient) : (diffeomorph c).symm = diffeomorph (-c) := by
  ext x
  rfl

/-- The nonsingular formula gives the identity at zero. -/
@[simp]
theorem diffeomorph_zero : diffeomorph 0 = Diffeomorph.refl (𝓡 3) Carrier ∞ := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  simp [diffeomorph_apply]

/-- The ambient derivative of the rational formula, bundled linearly in its input vector. -/
def ambientDerivative (c x : Ambient) : Ambient →L[ℝ] Ambient :=
  (LorentzBoost.radius c - ⟪c, x⟫_ℝ)⁻¹ •
      (ContinuousLinearMap.id ℝ Ambient +
        (((LorentzBoost.radius c + 1)⁻¹) • innerSL ℝ c).smulRight c) +
    (((LorentzBoost.radius c - ⟪c, x⟫_ℝ) ^ 2)⁻¹ • innerSL ℝ c).smulRight
      (x + (⟪c, x⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c)

/-- The actual derivative has the expected two terms. -/
theorem ambientDerivative_apply (c x v : Ambient) :
    ambientDerivative c x v =
      (LorentzBoost.radius c - ⟪c, x⟫_ℝ)⁻¹ •
        (v + (⟪c, v⟫_ℝ / (LorentzBoost.radius c + 1)) • c) +
      (⟪c, v⟫_ℝ / (LorentzBoost.radius c - ⟪c, x⟫_ℝ) ^ 2) •
        (x + (⟪c, x⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c) := by
  simp [ambientDerivative, div_eq_mul_inv, mul_comm]

/-- The ambient formula has this Fréchet derivative at every sphere point. -/
theorem hasFDerivAt_ambientMap (c : Ambient) (x : Carrier) :
    HasFDerivAt (ambientMap c) (ambientDerivative c x.val) x.val := by
  have hL : HasFDerivAt (fun y : Ambient => LorentzBoost.radius c - ⟪c, y⟫_ℝ)
      (-(innerSL ℝ c)) x.val := by
    convert (hasFDerivAt_const (LorentzBoost.radius c) x.val).sub
      (innerSL ℝ c).hasFDerivAt using 1 <;> first | rfl | exact (zero_sub _).symm
  have hInv := (hasDerivAt_inv (denominator_pos c x).ne').comp_hasFDerivAt x.val hL
  have hN : HasFDerivAt
      (fun y : Ambient => y + (⟪c, y⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c)
      (ContinuousLinearMap.id ℝ Ambient +
        (((LorentzBoost.radius c + 1)⁻¹) • innerSL ℝ c).smulRight c) x.val := by
    convert (hasFDerivAt_id x.val).add
      ((((innerSL ℝ c).hasFDerivAt.const_smul
        (LorentzBoost.radius c + 1)⁻¹).sub_const 1).smul_const c) using 1
    funext y
    change y + (⟪c, y⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c =
      y + ((LorentzBoost.radius c + 1)⁻¹ * ⟪c, y⟫_ℝ - 1) • c
    rw [div_eq_mul_inv, mul_comm]
  convert hInv.smul hN using 1
  · rfl
  · ext v
    simp [ambientDerivative]

private theorem tangent_derivative_bridge
    (T : Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Carrier)
    (F : Ambient → Ambient) (hF : ∀ x : Carrier, F x.val = (T x).val)
    (x : Carrier) (D : Ambient →L[ℝ] Ambient) (hD : HasFDerivAt F D x.val)
    (v : TangentSpace (𝓡 3) x) :
    dIncl (n := 3) (T x) (mfderiv (𝓡 3) (𝓡 3) T x v) = D (dIncl (n := 3) x v) := by
  have hcoe (y : Carrier) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Ambient)
      (Subtype.val : Carrier → Ambient) y :=
    (contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp)
  have hleft := mvfderiv_comp x (hcoe (T x))
    (T.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
  have hright := mvfderiv_comp x hD.differentiableAt.mdifferentiableAt (hcoe x)
  have he : (Subtype.val : Carrier → Ambient) ∘ T = F ∘ Subtype.val :=
    funext fun y => (hF y).symm
  rw [he] at hleft
  rw [mvfderiv_eq_fderiv, hD.fderiv] at hright
  have hc := hleft.symm.trans hright
  exact congrArg (fun A => A v) hc

/-- The sphere derivative is the actual ambient derivative through both inclusion derivatives. -/
theorem dIncl_mfderiv (c : Ambient) (x : Carrier) (v : TangentSpace (𝓡 3) x) :
    dIncl (n := 3) (diffeomorph c x) (mfderiv (𝓡 3) (𝓡 3) (diffeomorph c) x v) =
      ambientDerivative c x.val (dIncl (n := 3) x v) :=
  tangent_derivative_bridge (diffeomorph c) (ambientMap c) (fun _ => rfl)
    x (ambientDerivative c x.val) (hasFDerivAt_ambientMap c x) v

private theorem ambientDerivative_inner (c : Ambient) (x : Carrier) (v w : Ambient)
    (hv : ⟪x.val, v⟫_ℝ = 0) (hw : ⟪x.val, w⟫_ℝ = 0) :
    ⟪ambientDerivative c x.val v, ambientDerivative c x.val w⟫_ℝ =
      ((LorentzBoost.radius c - ⟪c, x.val⟫_ℝ)⁻¹) ^ 2 * ⟪v, w⟫_ℝ := by
  let L := LorentzBoost.radius c - ⟪c, x.val⟫_ℝ
  let N := x.val + (⟪c, x.val⟫_ℝ / (LorentzBoost.radius c + 1) - 1) • c
  let A (u : Ambient) := u + (⟪c, u⟫_ℝ / (LorentzBoost.radius c + 1)) • c
  have hN : ⟪N, N⟫_ℝ = L ^ 2 := by
    have h := LorentzBoost.bilinear_boost c (1, x.val) (1, x.val)
    have hx : ‖x.val‖ = 1 := norm_inclusion x
    simp only [LorentzBoost.boostCLM_apply, LorentzBoost.bilinear, mul_one] at h
    have hxx : ⟪x.val, x.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hx]
      norm_num
    rw [hxx] at h
    dsimp [L, N]
    nlinarith only [h]
  have hNA (u : Ambient) (hu : ⟪x.val, u⟫_ℝ = 0) :
      ⟪N, A u⟫_ℝ = -L * ⟪c, u⟫_ℝ := by
    have h := LorentzBoost.bilinear_boost c (1, x.val) (0, u)
    simp only [LorentzBoost.boostCLM_apply, LorentzBoost.bilinear, mul_one,
      mul_zero, zero_sub, sub_zero, hu] at h
    dsimp [L, N, A]
    linarith only [h]
  have hAA : ⟪A v, A w⟫_ℝ = ⟪v, w⟫_ℝ + ⟪c, v⟫_ℝ * ⟪c, w⟫_ℝ := by
    have h := LorentzBoost.bilinear_boost c (0, v) (0, w)
    simp only [LorentzBoost.boostCLM_apply, LorentzBoost.bilinear,
      mul_zero, zero_sub, sub_zero] at h
    dsimp [A]
    nlinarith only [h]
  have hAN : ⟪A v, N⟫_ℝ = -L * ⟪c, v⟫_ℝ := by
    rw [real_inner_comm]
    exact hNA v hv
  have hL : L ≠ 0 := (denominator_pos c x).ne'
  rw [ambientDerivative_apply, ambientDerivative_apply]
  change ⟪L⁻¹ • A v + (⟪c, v⟫_ℝ / L ^ 2) • N,
      L⁻¹ • A w + (⟪c, w⟫_ℝ / L ^ 2) • N⟫_ℝ = L⁻¹ ^ 2 * ⟪v, w⟫_ℝ
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hAA, hAN, hNA w hw, hN]
  field_simp
  ring

/-- The actual round pullback has precisely the inverse-square conformal multiplier. -/
theorem pullback_roundMetric_inner (c : Ambient) (x : Carrier)
    (v w : TangentSpace (𝓡 3) x) :
    (Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (diffeomorph c)).inner x v w =
      ((denominator c).val x)⁻¹ ^ 2 * (roundMetric (n := 3)).inner x v w := by
  rw [Diffeomorph.pullbackMetricCross_inner, roundMetric_inner,
    dIncl_mfderiv, dIncl_mfderiv, roundMetric_inner, denominator_apply]
  apply ambientDerivative_inner
  all_goals
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    rw [← range_mvfderiv_subtypeVal (n := 3) x]
    exact ⟨_, rfl⟩

/-- The headline equality is between the existing metric producers. -/
theorem pullback_roundMetric (c : Ambient) :
    Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (diffeomorph c) =
      conformalMetric (roundMetric (n := 3)) (-PositiveSmoothFunctions.log (denominator c)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullback_roundMetric_inner, conformalMetric_inner]
  congr 1
  change ((denominator c).val x)⁻¹ ^ 2 =
    Real.exp (2 * -Real.log ((denominator c).val x))
  rw [show 2 * -Real.log ((denominator c).val x) =
    -Real.log ((denominator c).val x) + -Real.log ((denominator c).val x) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log ((denominator c).property x)]
  ring

/-- The positive denominator varies continuously in the full smooth topology. -/
theorem continuous_denominator : Continuous denominator :=
  (SphericalNormalization.continuous_factor (E := EuclideanSpace ℝ (Fin 3))
    (M := Carrier)).comp
      (f := fun c : Ambient => (c, SphericalNormalization.sphereCoordinates
        (ContMDiffMap.id (I := 𝓡 3) (M := Carrier))))
      (continuous_id.prodMk continuous_const)

/-- The four actual smooth coordinate functions vary continuously, with their unit witness. -/
theorem continuous_coordinates : Continuous (fun c : Ambient =>
    SphericalNormalization.sphereCoordinates (diffeomorph c).toContMDiffMap) := by
  let ψ := SphericalNormalization.sphereCoordinates
    (ContMDiffMap.id (I := 𝓡 3) (M := Carrier))
  have hcoords : Continuous (fun c : Ambient =>
      (SphericalNormalization.sphereCoordinates (diffeomorph c).toContMDiffMap).val) := by
    refine continuous_pi fun i => ?_
    have hc : Continuous (fun c : Ambient => c i) :=
      (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous
    have hr : Continuous (fun c : Ambient => (LorentzBoost.radius c + 1)⁻¹) := by
      apply (((continuous_const.add (continuous_norm.pow 2)).sqrt).add continuous_const).inv₀
      intro c
      have := LorentzBoost.norm_lt_radius c
      change LorentzBoost.radius c + 1 ≠ 0
      linarith [norm_nonneg c]
    have hp : Continuous (fun c : Ambient => SmoothMapTopology.pairing c ψ.val) :=
      SmoothMapTopology.continuous_pairing.comp (continuous_id.prodMk continuous_const)
    have hi : Continuous (fun c : Ambient => (PositiveSmoothFunctions.inv (denominator c)).val) :=
      continuous_subtype_val.comp
      (PositiveSmoothFunctions.continuous_inv.comp continuous_denominator)
    have h : Continuous (fun c : Ambient =>
        (PositiveSmoothFunctions.inv (denominator c)).val *
          (ψ.val i + c i • ((LorentzBoost.radius c + 1)⁻¹ •
            SmoothMapTopology.pairing c ψ.val - 1))) :=
      hi.mul (continuous_const.add (hc.smul ((hr.smul hp).sub continuous_const)))
    convert h using 1
    funext c
    apply DFunLike.ext
    intro x
    change (SphericalNormalization.sphereCoordinates (diffeomorph c).toContMDiffMap).val i x =
      ((PositiveSmoothFunctions.inv (denominator c)).val *
        (ψ.val i + c i • ((LorentzBoost.radius c + 1)⁻¹ •
          SmoothMapTopology.pairing c ψ.val - 1))) x
    rw [SphericalNormalization.sphereCoordinates_apply]
    change (diffeomorph c x).val i = _
    rw [diffeomorph_apply]
    change _ = (PositiveSmoothFunctions.inv (denominator c)).val x *
      (ψ.val i x + c i * ((LorentzBoost.radius c + 1)⁻¹ *
        SmoothMapTopology.pairing c ψ.val x - 1))
    simp only [PositiveSmoothFunctions.inv_apply, denominator_apply,
      SmoothMapTopology.pairing_apply, ψ,
      SphericalNormalization.toEuclidean_sphereCoordinates,
      SphericalNormalization.sphereCoordinates_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, div_eq_mul_inv]
    change _ = (LorentzBoost.radius c - ⟪c, x.val⟫_ℝ)⁻¹ *
      (x.val i + c i * ((LorentzBoost.radius c + 1)⁻¹ * ⟪c, x.val⟫_ℝ - 1))
    ring
  exact hcoords.subtype_mk _

/-- Continuous parameters yield continuous actual sphere coordinates in all smooth jets. -/
theorem continuous_coordinates_of_continuous {P : Type*} [TopologicalSpace P]
    {c : P → Ambient} (hc : Continuous c) :
    Continuous (fun p => SphericalNormalization.sphereCoordinates
      (diffeomorph (c p)).toContMDiffMap) := continuous_coordinates.comp hc

/-- Convergent parameters yield convergence of the actual smooth-coordinate family. -/
theorem tendsto_coordinates {P : Type*} {l : Filter P} {c : P → Ambient} {b : Ambient}
    (hc : Filter.Tendsto c l (nhds b)) :
    Filter.Tendsto (fun p => SphericalNormalization.sphereCoordinates
      (diffeomorph (c p)).toContMDiffMap) l
      (nhds (SphericalNormalization.sphereCoordinates (diffeomorph b).toContMDiffMap)) :=
  continuous_coordinates.continuousAt.tendsto.comp hc

/-- The actual round pullback metrics form a continuous family in the smooth metric topology. -/
theorem continuous_pullback_roundMetric : Continuous (fun c : Ambient =>
    Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (diffeomorph c)) := by
  simp_rw [pullback_roundMetric]
  exact SmoothRiemannianMetric.continuous_conformalMetric_of_continuous
    (PositiveSmoothFunctions.continuous_log.comp continuous_denominator).neg continuous_const

/-- Continuous parameters give continuous actual round pullback metrics. -/
theorem continuous_pullback_roundMetric_of_continuous {P : Type*} [TopologicalSpace P]
    {c : P → Ambient} (hc : Continuous c) :
    Continuous (fun p =>
      Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (diffeomorph (c p))) :=
  continuous_pullback_roundMetric.comp hc

/-- Arbitrary-filter parameter convergence gives actual smooth metric convergence. -/
theorem tendsto_pullback_roundMetric {P : Type*} {l : Filter P} {c : P → Ambient} {b : Ambient}
    (hc : Filter.Tendsto c l (nhds b)) :
    Filter.Tendsto (fun p =>
      Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (diffeomorph (c p))) l
      (nhds (Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (diffeomorph b))) :=
  continuous_pullback_roundMetric.continuousAt.tendsto.comp hc

end SphereLorentz
