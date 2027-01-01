/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ImproveCoordinateSquare
import RicciFlow.Bamler.Structure.ImproveCoordinateBudget
import RicciFlow.Bamler.Structure.ImproveCoordinateWeight
import RicciFlow.Bamler.Structure.AlmostLinearGaussianTail
import RicciFlow.Geometry.Operator.Gradient.TruncationError
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! # The claim in the proof of `Lem_improve_coordinate`

Bamler III, Claim 12.14, in the consequence form `Claim1214Statement`. The tail
weight is `tailWeight Z κ` with `κ = min (Z/8) (T/(2Z))`, and Lemma 12.4 is applied
at the single rescaled threshold `Z₀ = (Z/2 - 2κ)/√T`, which is below the rescaled
threshold at every time of the band. This gives `e^{-Z₀²/4} ≤ e^{1/4} e^{-Z²/(16 T)}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

universe uE uH uM

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- The exponent comparison for the single rescaled threshold. -/
theorem improveCoordinate_exponent {T Z : ℝ} (hT : 0 < T) (hZ : 0 < Z) :
    let κ := min (Z / 8) (T / (2 * Z))
    let Z₀ := (Z / 2 - 2 * κ) / Real.sqrt T
    0 < κ ∧ 0 ≤ Z₀ ∧ Z₀ * Real.sqrt T = Z / 2 - 2 * κ ∧
      Real.exp (-Z₀ ^ 2 / 4) ≤ Real.exp (1 / 4) * Real.exp (-Z ^ 2 / (16 * T)) := by
  intro κ Z₀
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ Z / 8 := min_le_left _ _
  have hκ2 : κ ≤ T / (2 * Z) := min_le_right _ _
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hnum : 0 ≤ Z / 2 - 2 * κ := by linarith
  refine ⟨hκ, div_nonneg hnum hsT.le, div_mul_cancel₀ _ hsT.ne', ?_⟩
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hZ0 : Z₀ ^ 2 = (Z / 2 - 2 * κ) ^ 2 / T := by
    simp only [Z₀, div_pow, Real.sq_sqrt hT.le]
  have hZκ : Z * κ ≤ T / 2 := by
    have := mul_le_mul_of_nonneg_left hκ2 hZ.le
    have he : Z * (T / (2 * Z)) = T / 2 := by field_simp
    linarith only [this, he]
  have hsq : Z ^ 2 / 4 - T ≤ (Z / 2 - 2 * κ) ^ 2 := by nlinarith only [hZκ, sq_nonneg κ]
  rw [hZ0]
  have h1 : (Z ^ 2 / 4 - T) / T ≤ (Z / 2 - 2 * κ) ^ 2 / T :=
    div_le_div_of_nonneg_right hsq hT.le
  have h2 : (Z ^ 2 / 4 - T) / T = Z ^ 2 / (4 * T) - 1 := by field_simp
  have h3 : -Z ^ 2 / (16 * T) = -(Z ^ 2 / (4 * T)) / 4 := by field_simp; ring
  rw [h3]
  linarith only [h1, h2]

/-- **Bamler III, Claim 12.14** in the proof of `Lem_improve_coordinate`, in the
consequence form `Claim1214Statement`. -/
theorem claim1214 : Claim1214Statement.{uE, uH, uM} := by
  intro n T hT C₂ hC₂
  obtain ⟨C₁, hC₁, hL124⟩ := lem124.{uE, uH, uM} n
  have hT0 : 0 < T := by linarith
  obtain ⟨α, hα_def⟩ : ∃ α, α = T * (C₁ + 1) * Real.exp (1 / 4) := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hα_def]; positivity
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀, B₀ = 2 * T * (T + 1) + T := ⟨_, rfl⟩
  have hB₀ : 0 < B₀ := by rw [hB₀_def]; positivity
  refine ⟨α + 2 * T * α + 3 * T * (B₀ * α + C₂ ^ 2 * α ^ 2), by positivity, ?_⟩
  intro θ hθ hθ2 Z hZ ε hε
  have hZ0 : 0 < Z := by linarith
  have hx := improveCoordinate_exponent hT0 hZ0
  dsimp only at hx
  generalize hκ_def : min (Z / 8) (T / (2 * Z)) = κ at hx
  generalize hZ₀_def : (Z / 2 - 2 * κ) / Real.sqrt T = Z₀ at hx
  obtain ⟨hκ, hZ₀, hZ₀κ, hexp⟩ := hx
  obtain ⟨e, he_def⟩ : ∃ e, e = Real.exp (-Z ^ 2 / (16 * T)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he_def]; positivity
  have he1 : e ≤ 1 := by
    rw [he_def, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Z]) (by positivity)
  have hαe : 0 < α * e := mul_pos hα he0
  have hbal := improveCoordinate_balance hB₀ hαe
  dsimp only at hbal
  generalize hl_def : Real.sqrt (B₀ / (α * e)) = l at hbal
  generalize hr_def : Real.sqrt (B₀ * (α * e)) = r at hbal
  obtain ⟨hl, hlr, hBr, hr2⟩ := hbal
  obtain ⟨Kc, hKc_def⟩ : ∃ Kc, Kc = 4 * T + 3 * T * (l / 2 + 1 + 2 * C₂) ^ 2 + 2 +
      (1 + 2 * C₂) := ⟨_, rfl⟩
  have hKc : 0 < Kc := by rw [hKc_def]; positivity
  obtain ⟨η₀, hη₀_def⟩ : ∃ η₀, η₀ = min 1 (ε / Kc) := ⟨_, rfl⟩
  have hη₀ : 0 < η₀ := by rw [hη₀_def]; exact lt_min one_pos (div_pos hε hKc)
  have hη₀1 : η₀ ≤ 1 := by rw [hη₀_def]; exact min_le_left _ _
  have hη₀ε : Kc * η₀ ≤ ε := by
    have h := min_le_right 1 (ε / Kc)
    rw [← hη₀_def, le_div_iff₀ hKc] at h
    linarith
  obtain ⟨ε'', hε''_def⟩ : ∃ ε'', ε'' = η₀ / (2 * T) := ⟨_, rfl⟩
  have hε'' : 0 < ε'' := by rw [hε''_def]; positivity
  have hTε'' : T * ε'' = η₀ / 2 := by rw [hε''_def]; field_simp
  obtain ⟨δ₁, hδ₁, hL⟩ := hL124 Z₀ hZ₀ ε'' hε''
  obtain ⟨δb, hδb_def⟩ : ∃ δb, δb = min (min ((η₀ / 2) ^ 2) κ) (min (δ₁ ^ 2) 1) := ⟨_, rfl⟩
  have hδb0 : 0 < δb := by rw [hδb_def]; positivity
  refine ⟨δb, hδb0, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hn J S K a b δ x u φ hS hK hg hflow haT hu herr hδ hmean
    hφ hφid hφd hφ2 hφ2i
  -- Parameters.
  have hδb1 : δb ≤ 1 := by rw [hδb_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hδbκ : δb ≤ κ := by rw [hδb_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδbη : δb ≤ (η₀ / 2) ^ 2 := by
    rw [hδb_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδbδ₁ : δb ≤ δ₁ ^ 2 := by
    rw [hδb_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hsqδ : Real.sqrt δb ≤ η₀ / 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ η₀ / 2)]; exact Real.sqrt_le_sqrt hδbη
  have hsqδ₁ : Real.sqrt δb ≤ δ₁ := by
    rw [← Real.sqrt_sq hδ₁.le]; exact Real.sqrt_le_sqrt hδbδ₁
  have hsq1 : Real.sqrt δb ≤ 1 := Real.sqrt_le_one.mpr hδb1
  have hδsq : δb ≤ Real.sqrt δb := by
    have h := Real.mul_self_sqrt hδb0.le
    nlinarith only [h, hsq1, Real.sqrt_nonneg δb]
  obtain ⟨η, hη_def⟩ : ∃ η, η = Real.sqrt δb + T * ε'' := ⟨_, rfl⟩
  have hηη₀ : η ≤ η₀ := by rw [hη_def, hTε'']; linarith
  have hη0 : 0 ≤ η := by rw [hη_def]; positivity
  have hη1 : η ≤ 1 := hηη₀.trans hη₀1
  have hδη : δb ≤ η := by rw [hη_def]; nlinarith only [hδsq, hε'', hT0]
  have hcZ : 0 ≤ C₂ / Z := div_nonneg hC₂ hZ0.le
  have hcZ' : C₂ / Z ≤ C₂ := div_le_self hC₂ hZ
  -- Times and regularity.
  have hsd : b - T < b - θ := by linarith
  have hdb : b - θ < b := by linarith
  have hmid : b - 1 ∈ Icc (b - T) (b - θ) := ⟨by linarith, by linarith⟩
  have htime : Icc (b - T) (b - θ) ⊆ Icc a b := fun t ht => ⟨haT.trans ht.1, ht.2.trans hdb.le⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hslice (t : ℝ) (ht : t ∈ Icc (b - T) (b - θ)) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hGc := gradient_norm_sq_continuousOn_family _ hmetric u hu
  have hDc : ContinuousOn (Function.uncurry fun t z =>
      |normGradSqFun (S.base.metric t) (u t) z - 1|) (Icc (b - T) (b - θ) ×ˢ univ) :=
    (hGc.sub continuousOn_const).abs
  have hRc : ContinuousOn (Function.uncurry fun t z =>
      |derivWithin (fun q => u q z) (Icc (b - T) (b - θ)) t -
        laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) z|)
      (Icc (b - T) (b - θ) ×ˢ univ) :=
    (contMDiffOn_heat_residual_within _ (uniqueDiffOn_Icc hsd) hmetric hu).continuousOn.abs
  -- The real error budget.
  have hFint : (∫ t in (b - T)..(b - θ), ∫ z,
      (|derivWithin (fun q => u q z) (Icc (b - T) (b - θ)) t -
          laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) z| +
        |normGradSqFun (S.base.metric t) (u t) z - 1|)
      ∂conjugateKernelMeasure S.base.metric K b x t) ≤ δb := by
    have h2 : improveCoordinateError S.base.metric K b x (b - T) (b - θ) u =
        ENNReal.ofReal (∫ t in (b - T)..(b - θ), ∫ z,
          (|derivWithin (fun q => u q z) (Icc (b - T) (b - θ)) t -
              laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) z| +
            |normGradSqFun (S.base.metric t) (u t) z - 1|)
          ∂conjugateKernelMeasure S.base.metric K b x t) :=
      lintegral_moving_eq_ofReal hK hg haT hsd.le hdb x _ (hRc.add hDc)
        (fun t _ z => add_nonneg (abs_nonneg _) (abs_nonneg _))
    have h3 := herr.trans (ENNReal.ofReal_le_ofReal (hδ.trans le_rfl))
    rw [h2] at h3
    exact (ENNReal.ofReal_le_ofReal_iff hδb0.le).mp h3
  have hzero : ContinuousOn (Function.uncurry fun (_ : ℝ) (_ : M) => (0 : ℝ))
      (Icc (b - T) (b - θ) ×ˢ univ) := continuousOn_const
  have hres := moving_integral_le_const_mul_add hK hg haT hsd.le hdb le_rfl x
    (fun t z => |derivWithin (fun q => u q z) (Icc (b - T) (b - θ)) t -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) z|)
    (fun t z => |derivWithin (fun q => u q z) (Icc (b - T) (b - θ)) t -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) z| +
      |normGradSqFun (S.base.metric t) (u t) z - 1|)
    (fun _ _ => 0) hRc (hRc.add hDc) hzero 1 (fun t _ z => by
      simp only [add_zero, one_mul]; exact le_add_of_nonneg_right (abs_nonneg _))
  have hdef := moving_integral_le_const_mul_add hK hg haT hsd.le hdb le_rfl x
    (fun t z => |normGradSqFun (S.base.metric t) (u t) z - 1|)
    (fun t z => |derivWithin (fun q => u q z) (Icc (b - T) (b - θ)) t -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) z| +
      |normGradSqFun (S.base.metric t) (u t) z - 1|)
    (fun _ _ => 0) hDc (hRc.add hDc) hzero 1 (fun t _ z => by
      simp only [add_zero, one_mul]; exact le_add_of_nonneg_left (abs_nonneg _))
  simp only [integral_zero, intervalIntegral.integral_zero, add_zero, one_mul] at hres hdef
  replace hres := hres.trans hFint
  replace hdef := hdef.trans hFint
  -- The super-Ricci inequality.
  have hSR : ∀ q ∈ Ioo (b - T) b, ∀ (w : M) (V : TangentSpace I w),
      -2 * ricciTensor (S.base.metric q) w V V ≤
        deriv (fun r => (S.base.metric r).inner w V V) q := by
    intro q hq w V
    have hh := metricDerivAt S hS ⟨q, hflow ⟨haT.trans_lt hq.1, hq.2⟩⟩ w V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric q) w (vec2 V V)) q at hh
    simpa only [SolutionOn.family_metric,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  -- Lemma 12.4 at every time, at the single threshold `Z₀`.
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀, c₀ = C₁ * Real.exp (-Z₀ ^ 2 / 4) + ε'' := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c₀ := by rw [hc₀_def]; positivity
  have hL' : ∀ (t δ' : ℝ) (w : M → ℝ), a ≤ t → t < b → ContMDiff I 𝓘(ℝ) ∞ w →
      (∫⁻ z, ENNReal.ofReal |normGradSqFun (S.base.metric t) w z - 1|
        ∂conjugateKernelMeasure S.base.metric K b x t) ≤ ENNReal.ofReal δ' →
      δ' ≤ δ₁ → (∫ z, w z ∂conjugateKernelMeasure S.base.metric K b x t) = 0 →
      conjugateKernelMeasure S.base.metric K b x t {z | Z₀ * Real.sqrt (b - t) ≤ |w z|} ≤
        ENNReal.ofReal c₀ := by
    intro t δ' w hat htb hw hlin hδ' hwm
    have hpos : 0 < b - t := by linarith
    have ht' : b - Real.sqrt (b - t) ^ 2 = t := by rw [Real.sq_sqrt hpos.le]; ring
    have h1 := hL E H M I hn J S K a b (Real.sqrt (b - t)) δ' x w hS hK hg hflow
      (Real.sqrt_pos.mpr hpos)
    rw [ht', ← hc₀_def] at h1
    exact h1 hat hw hlin hδ' hwm
  have htail := improveCoordinate_tail_le hK hg haT hsd.le hdb (by linarith : b - (b - T) ≤ T)
    x u hu hres hdef hmid hmean hδb0 hδbκ hsqδ₁ hc₀ hZ₀ hZ₀κ.le hL'
    (continuous_tailWeight Z κ) (tailWeight_le_one Z κ) (fun r h => tailWeight_support hκ h)
  generalize hA_def : Real.sqrt δb + (b - θ - (b - T)) * c₀ = A at htail
  have hA : A ≤ α * e + η := by
    have hlen : b - θ - (b - T) = T - θ := by ring
    rw [← hA_def, hlen, hη_def]
    have hc : c₀ ≤ (C₁ + 1) * Real.exp (1 / 4) * e + ε'' := by
      rw [hc₀_def, he_def]
      have h1 := mul_le_mul_of_nonneg_left hexp hC₁
      have h2 : C₁ * (Real.exp (1 / 4) * Real.exp (-Z ^ 2 / (16 * T))) ≤
          (C₁ + 1) * Real.exp (1 / 4) * Real.exp (-Z ^ 2 / (16 * T)) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith only [h1, h2]
    have h3 : (T - θ) * c₀ ≤ T * c₀ := mul_le_mul_of_nonneg_right (by linarith) hc₀
    have h4 := mul_le_mul_of_nonneg_left hc hT0.le
    rw [hα_def]
    nlinarith only [h3, h4]
  have hA0 : 0 ≤ A := by
    rw [← hA_def]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith) hc₀)
  -- The weighted gradient energy.
  have hψc := continuous_tailWeight Z κ
  have hψuc : ContinuousOn (Function.uncurry fun t z => tailWeight Z κ (u t z))
      (Icc (b - T) (b - θ) ×ˢ univ) := hψc.comp_continuousOn hu.continuousOn
  have hψGc : ContinuousOn (Function.uncurry fun t z =>
      tailWeight Z κ (u t z) * normGradSqFun (S.base.metric t) (u t) z)
      (Icc (b - T) (b - θ) ×ˢ univ) := hψuc.mul hGc
  have hP1 : (∫ t in (b - T)..(b - θ), ∫ z,
      tailWeight Z κ (u t z) * normGradSqFun (S.base.metric t) (u t) z
      ∂conjugateKernelMeasure S.base.metric K b x t) ≤ δb + A := by
    have hh := moving_integral_le_const_mul_add hK hg haT hsd.le hdb le_rfl x
      (fun t z => tailWeight Z κ (u t z) * normGradSqFun (S.base.metric t) (u t) z)
      (fun t z => |normGradSqFun (S.base.metric t) (u t) z - 1|)
      (fun t z => tailWeight Z κ (u t z)) hψGc hDc hψuc 1 (fun t _ z => by
        have h0 := tailWeight_nonneg Z κ (u t z)
        have h1 := tailWeight_le_one Z κ (u t z)
        have hG := normGradSqFun_nonneg (S.base.metric t) (u t) z
        have hab := le_abs_self (normGradSqFun (S.base.metric t) (u t) z - 1)
        have hab0 := abs_nonneg (normGradSqFun (S.base.metric t) (u t) z - 1)
        rw [one_mul]
        nlinarith only [h0, h1, hG, hab, hab0])
    rw [one_mul] at hh
    linarith only [hh, hdef, htail]
  -- The heat residuals of `φ ∘ u` and `u - φ ∘ u`.
  have hφd1 : ∀ r, |deriv φ r| ≤ 1 := fun r =>
    abs_le.mpr ⟨by linarith [(hφd r).1], (hφd r).2⟩
  have hRφ := integral_heat_residual_comp_le_weight hK hg haT hsd hdb x u hu hφ hψc hcZ hφd1
    (abs_second_le_tailWeight hκ hcZ hφ2 hφ2i) hres hP1
  have hρ : ContDiff ℝ ∞ (fun y : ℝ => y - φ y) := contDiff_id.sub hφ
  have hRw := integral_heat_residual_comp_le_weight hK hg haT hsd hdb x u hu hρ hψc hcZ
    (abs_deriv_sub_self_le hφ hφd) (abs_second_sub_self_le hκ hφ hcZ hφ2 hφ2i) hres hP1
  -- The gradient energy of `u - φ ∘ u`.
  have hwc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry fun t z => u t z - φ (u t z)) (Icc (b - T) (b - θ) ×ˢ univ) :=
    hu.sub (hφ.contMDiff.comp_contMDiffOn hu)
  have hGwc := gradient_norm_sq_continuousOn_family _ hmetric
    (fun t z => u t z - φ (u t z)) hwc
  have hGw : (∫ t in (b - T)..(b - θ), ∫ z,
      normGradSqFun (S.base.metric t) (fun w => u t w - φ (u t w)) z
      ∂conjugateKernelMeasure S.base.metric K b x t) ≤ δb + A := by
    have hh := moving_integral_le_const_mul_add hK hg haT hsd.le hdb le_rfl x
      (fun t z => normGradSqFun (S.base.metric t) (fun w => u t w - φ (u t w)) z)
      (fun t z => tailWeight Z κ (u t z) * normGradSqFun (S.base.metric t) (u t) z)
      (fun _ _ => 0) hGwc hψGc hzero 1 (fun t ht z => by
        rw [add_zero, one_mul,
          normGradSqFun_sub_comp_eq _ ((hφ.differentiable (by simp)) _)
            ((hslice t ht).mdifferentiableAt (by simp))]
        exact mul_le_mul_of_nonneg_right (one_sub_deriv_sq_le_tailWeight hκ hφid hφd _)
          (normGradSqFun_nonneg _ _ _))
    simp only [integral_zero, intervalIntegral.integral_zero, add_zero, one_mul] at hh
    exact hh.trans hP1
  -- The square error of `u - φ ∘ u`.
  have hsq := integral_truncation_sq_le hK hg haT hsd hdb x hSR u hu hmid hmean hres hdef hφ
    hψc (tailWeight_nonneg Z κ) (tailWeight_le_one Z κ)
    (abs_sub_le_tailWeight_mul hκ hφ hφid hφd hZ0.le) htail hRw hGw hl
  have h1 : b - (b - T) = T := by ring
  have h2 : b - θ - (b - T) = T - θ := by ring
  rw [h1, h2] at hsq
  have hCT : α ≤ α + 2 * T * α + 3 * T * (B₀ * α + C₂ ^ 2 * α ^ 2) := by
    have : 0 ≤ 2 * T * α + 3 * T * (B₀ * α + C₂ ^ 2 * α ^ 2) := by positivity
    linarith
  have hδA : δb + A ≤ α * e + 2 * η := by linarith
  have hδA0 : 0 ≤ δb + A := by linarith
  refine ⟨?_, ?_⟩
  · -- (a)
    refine hRφ.trans ?_
    have hm1 := mul_le_mul_of_nonneg_left hδA hcZ
    have hm2 : C₂ / Z * (α * e) ≤ C₂ / Z * ((α + 2 * T * α + 3 * T * (B₀ * α +
        C₂ ^ 2 * α ^ 2)) * e) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCT he0.le) hcZ
    have hm3 : C₂ / Z * (2 * η) ≤ C₂ * (2 * η) :=
      mul_le_mul_of_nonneg_right hcZ' (by positivity)
    have hKη : (1 + 2 * C₂) * η ≤ Kc * η := by
      apply mul_le_mul_of_nonneg_right _ hη0
      rw [hKc_def]
      nlinarith only [sq_nonneg (l / 2 + 1 + 2 * C₂), hT0]
    have hKη₀ : Kc * η ≤ Kc * η₀ := mul_le_mul_of_nonneg_left hηη₀ hKc.le
    have he' : (α + 2 * T * α + 3 * T * (B₀ * α + C₂ ^ 2 * α ^ 2)) * e =
        (α + 2 * T * α + 3 * T * (B₀ * α + C₂ ^ 2 * α ^ 2)) * Real.exp (-Z ^ 2 / (16 * T)) := by
      rw [he_def]
    rw [← he']
    nlinarith only [hm1, hm2, hm3, hKη, hKη₀, hη₀ε, hδη]
  · -- (b)
    have hsqc : ContinuousOn (Function.uncurry fun t z => (u t z - φ (u t z)) ^ 2)
        (Icc (b - T) (b - θ) ×ˢ univ) := hwc.continuousOn.pow 2
    have hsumc : ContinuousOn (Function.uncurry fun t z => (u t z - φ (u t z)) ^ 2 +
        normGradSqFun (S.base.metric t) (fun w => u t w - φ (u t w)) z)
        (Icc (b - T) (b - θ) ×ˢ univ) := hsqc.add hGwc
    have hsplit := moving_integral_le_const_mul_add hK hg haT hsd.le hdb le_rfl x
      (fun t z => (u t z - φ (u t z)) ^ 2 +
        normGradSqFun (S.base.metric t) (fun w => u t w - φ (u t w)) z)
      (fun t z => (u t z - φ (u t z)) ^ 2)
      (fun t z => normGradSqFun (S.base.metric t) (fun w => u t w - φ (u t w)) z)
      hsumc hsqc hGwc 1 (fun t _ z => (one_mul _).symm.le)
    rw [one_mul] at hsplit
    have hB : 2 * T * (T - θ + δb) + (T - θ) * δb ^ 2 ≤ B₀ := by
      rw [hB₀_def]
      have hδ2 : δb ^ 2 ≤ 1 := by nlinarith only [hδb0, hδb1]
      have hk1 : 2 * T * (T - θ + δb) ≤ 2 * T * (T + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hk2 : (T - θ) * δb ^ 2 ≤ T * 1 :=
        mul_le_mul (by linarith) hδ2 (sq_nonneg _) hT0.le
      linarith only [hk1, hk2]
    have hX : l * A + (2 * T * (T - θ + δb) + (T - θ) * δb ^ 2) / l ≤ 2 * r + l * η := by
      have hlA := mul_le_mul_of_nonneg_left hA hl.le
      have hBl : (2 * T * (T - θ + δb) + (T - θ) * δb ^ 2) / l ≤ B₀ / l :=
        div_le_div_of_nonneg_right hB hl.le
      rw [hBr] at hBl
      nlinarith only [hlA, hBl, hlr]
    have hX0 : 0 ≤ l * A + (2 * T * (T - θ + δb) + (T - θ) * δb ^ 2) / l := by
      have : 0 ≤ 2 * T * (T - θ + δb) + (T - θ) * δb ^ 2 := by
        have : 0 ≤ T - θ := by linarith
        positivity
      positivity
    have hRw' : δb + C₂ / Z * (δb + A) ≤ C₂ * (α * e) + (1 + 2 * C₂) * η := by
      have hm := mul_le_mul_of_nonneg_left hδA hcZ
      have hm' : C₂ / Z * (α * e + 2 * η) ≤ C₂ * (α * e + 2 * η) :=
        mul_le_mul_of_nonneg_right hcZ' (by positivity)
      nlinarith only [hm, hm', hδη]
    have hbud := improveCoordinate_square_budget hT hθ hθ2 hC₂ hα.le he0.le he1 hη0 hη1 hδη hA
      hX0 hX hr2 hl.le (by positivity) hRw'
    have hK1 : (4 * T + 3 * T * (l / 2 + 1 + 2 * C₂) ^ 2 + 2) * η ≤ Kc * η := by
      apply mul_le_mul_of_nonneg_right _ hη0
      rw [hKc_def]; linarith
    have hKη₀ : Kc * η ≤ Kc * η₀ := mul_le_mul_of_nonneg_left hηη₀ hKc.le
    rw [← he_def]
    linarith only [hsplit, hsq, hGw, hbud, hK1, hKη₀, hη₀ε]

end RicciFlow.Bamler.Structure
