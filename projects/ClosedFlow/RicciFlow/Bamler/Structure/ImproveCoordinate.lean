/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ImproveCoordinateCore
import RicciFlow.Analysis.Heat.Evolving.HeatTestVariance
import RicciFlow.Analysis.Calculus.SmoothTruncation
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! # Improving an approximate coordinate

Bamler III, arXiv:2009.03243v2, `Lem_improve_coordinate`, from the claim in its
proof. After centering `y` at time `b - 1` and truncating with the smooth odd
truncation `φ` at scale `Z`, the new coordinate is the heat evolution of `φ ∘ u`
from the initial time `b - T`, translated back. The source's choice of an
initial time `t*₁ ∈ [-T, -T + 1/2]` is not needed for these conclusions.
The gradient bound is the reverse Poincaré inequality for bounded heat tests,
with constant `1`, since at least one unit of time has passed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

universe uE uH uM

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- The scalar budget of `Lem_improve_coordinate`. -/
theorem improveCoordinate_budget {T θ Z C₂ CA R Q e₁ e₂ ε ε' : ℝ}
    (hT : 2 ≤ T) (hθ : 0 < θ) (hZ : 0 < Z) (hC₂ : 0 ≤ C₂) (hCA : 0 ≤ CA)
    (hR0 : 0 ≤ R) (hR : R ≤ C₂ / Z * (CA * e₁) + ε') (hQ : Q ≤ CA * e₁ + ε')
    (he : e₁ ≤ e₂) (hε' : ε' = ε / ((8 * T + 4) * Z + 2)) :
    2 * ((T - θ) * (4 * Z * R) + 2 * Z * R + Q) ≤ ((8 * T + 4) * C₂ + 2) * CA * e₂ + ε := by
  have hden : 0 < (8 * T + 4) * Z + 2 := by positivity
  have hZR : Z * R ≤ C₂ * CA * e₁ + Z * ε' := by
    have hh := mul_le_mul_of_nonneg_left hR hZ.le
    have hc : Z * (C₂ / Z * (CA * e₁) + ε') = C₂ * CA * e₁ + Z * ε' := by
      field_simp
    linarith only [hh, hc]
  have hZR0 : 0 ≤ Z * R := mul_nonneg hZ.le hR0
  have hstep : 2 * ((T - θ) * (4 * Z * R) + 2 * Z * R + Q) ≤
      (8 * T + 4) * (Z * R) + 2 * Q := by
    nlinarith only [hZR0, hθ]
  have hε'ε : ((8 * T + 4) * Z + 2) * ε' = ε := by
    rw [hε']; field_simp
  have hmul := mul_le_mul_of_nonneg_left hZR (by positivity : (0 : ℝ) ≤ 8 * T + 4)
  have hCe : ((8 * T + 4) * C₂ + 2) * CA * e₁ ≤ ((8 * T + 4) * C₂ + 2) * CA * e₂ :=
    mul_le_mul_of_nonneg_left he (by positivity)
  nlinarith only [hstep, hmul, hQ, hε'ε, hCe]

/-- **Bamler III, `Lem_improve_coordinate`**, with the spacetime closeness, over
the claim in its proof. -/
theorem lem128_of_claim1214 (hclaim : Claim1214Statement.{uE, uH, uM}) :
    Lem128Statement.{uE, uH, uM} := by
  intro n
  refine ⟨1, zero_le_one, ?_⟩
  intro T hT
  obtain ⟨C₂, hC₂, hη⟩ := Real.exists_smooth_truncation
  obtain ⟨CA, hCA, hA⟩ := hclaim n T hT C₂ hC₂.le
  refine ⟨((8 * T + 4) * C₂ + 2) * CA, by positivity, ?_⟩
  intro θ hθ hθ2 Z hZ ε hε
  have hZ0 : 0 < Z := by linarith
  obtain ⟨ε', hε'_def⟩ : ∃ ε', ε' = ε / ((8 * T + 4) * Z + 2) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'_def]; positivity
  obtain ⟨δbar, hδbar, hB⟩ := hA θ hθ hθ2 Z hZ ε' hε'
  refine ⟨δbar, hδbar, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hn J S K a b δ x y hS hK hg hflow haT hy herr hδ
  obtain ⟨φ, hφ, -, hφZ, hφid, hφd, -, -, hφ2, hφ2i⟩ := hη Z hZ0
  -- The times.
  have hsd : b - T ≤ b - θ := by linarith
  have hdb : b - θ < b := by linarith
  have hss' : b - T ≤ b - T + 1 := by linarith
  have hs'd : b - T + 1 ≤ b - θ := by linarith
  have hsb : b - T < b := by linarith
  have hmid : b - 1 ∈ Icc (b - T) (b - θ) := ⟨by linarith, by linarith⟩
  have hslice (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)
        (Icc (b - T) (b - θ) ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc (b - T) (b - θ)) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  -- Centering at time `b - 1`.
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ z, y (b - 1) z
      ∂conjugateKernelMeasure S.base.metric K b x (b - 1) := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ → M → ℝ, u = fun t z => y t z - m := ⟨_, rfl⟩
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (b - T) (b - θ) ×ˢ univ) := by
    rw [hu_def]; exact hy.sub contMDiffOn_const
  have herr_u : improveCoordinateError S.base.metric K b x (b - T) (b - θ) u ≤
      ENNReal.ofReal δ := by
    rw [hu_def, improveCoordinateError_sub_const _ _ _ _ _ _ y m hy]; exact herr
  have hmean : (∫ z, u (b - 1) z ∂conjugateKernelMeasure S.base.metric K b x (b - 1)) = 0 := by
    have hprob := hK.isProbabilityMeasure_conjugate (show a ≤ b - 1 by linarith)
      (show b - 1 ≤ b by linarith) le_rfl x
    have hyc : Continuous (y (b - 1)) := (hslice y hy (b - 1) hmid).continuous
    rw [hu_def]
    change (∫ z, (y (b - 1) z - m) ∂conjugateKernelMeasure S.base.metric K b x (b - 1)) = 0
    rw [integral_sub (hyc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const m), integral_const, ← hm]
    simp
  obtain ⟨hRa, hQb⟩ := hB E H M I hn J S K a b δ x u φ hS hK hg hflow haT hu herr_u hδ hmean
    hφ hφid hφd hφ2 hφ2i
  -- The heat evolution of the truncation.
  have hq₀ : ContMDiff I 𝓘(ℝ) ∞ (fun z => φ (u (b - T) z)) :=
    hφ.contMDiff.comp (hslice u hu (b - T) ⟨le_rfl, hsd⟩)
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ → M → ℝ,
      v = kernelEvolution S.base.metric K (b - T) (fun z => φ (u (b - T) z)) := ⟨_, rfl⟩
  have hvs : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v)
      (Icc (b - T) (b - θ) ×ˢ univ) := by
    rw [hv_def]
    exact (hK.smoothInitial (b - T) ⟨haT, hsb⟩ _ hq₀).mono
      (prod_mono (Icc_subset_Icc le_rfl hdb.le) Subset.rfl)
  have hvbound (t : ℝ) (ht : t ∈ Icc (b - T) (b - θ)) (z : M) : |v t z| ≤ Z := by
    rw [hv_def]
    exact kernelEvolution_abs_le hK haT ht.1 (ht.2.trans hdb.le) hq₀.continuous
      (fun _ => hφZ _) z
  have hband : Icc (b - T + 1) (b - θ) ⊆ Icc (b - T) (b - θ) := Icc_subset_Icc hss' le_rfl
  refine ⟨fun t z => v t z + m, ?_, ?_, ?_, ?_, ?_⟩
  · -- Smoothness.
    exact (hvs.mono (prod_mono hband Subset.rfl)).add contMDiffOn_const
  · -- The heat equation.
    intro t ht z
    have hvt := hslice v hvs t (hband ht)
    have he := (hK.solvesContinuousData (b - T) ⟨haT, hsb⟩ _ hq₀.continuous).equation t
      ⟨by linarith [ht.1], ht.2.trans_lt hdb⟩ z
    rw [← hv_def] at he
    have hfun : (fun w => v t w + m) = fun w => v t w - (-m) := by funext w; ring
    have hlap : sliceLaplacian S.base.metric t (fun w => v t w + m) z =
        sliceLaplacian S.base.metric t (v t) z := by
      rw [hfun]
      exact laplacian_sub_const (LeviCivita (S.base.metric t)) (S.base.metric t) (-m)
        (fun w => hvt.mdifferentiableAt (x := w) (by simp)) z
    rw [hlap]
    exact (he.add_const m).hasDerivWithinAt
  · -- The spacetime closeness.
    have hcore := improveCoordinate_closeness_le hK hg haT hss' hs'd hdb x u hu hφ hφZ
    dsimp only at hcore
    rw [← hv_def] at hcore
    have hlen : b - θ - (b - T) = T - θ := by ring
    rw [hlen] at hcore
    simp only [sliceLaplacian] at hRa
    have hR0 : 0 ≤ ∫ t in (b - T)..(b - θ), ∫ z,
        |derivWithin (fun r => φ (u r z)) (Icc (b - T) (b - θ)) t -
          laplacian (LeviCivita (S.base.metric t)) (S.base.metric t)
            (fun w => φ (u t w)) z| ∂conjugateKernelMeasure S.base.metric K b x t :=
      intervalIntegral.integral_nonneg hsd (fun t _ => integral_nonneg (fun z => abs_nonneg _))
    have he : Real.exp (-Z ^ 2 / (16 * T)) ≤ Real.exp (-Z ^ 2 / (32 * T)) := by
      apply Real.exp_le_exp.mpr
      have hT0 : 0 < T := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg Z]
    have hbudget := hcore.trans (improveCoordinate_budget hT hθ hZ0 hC₂.le hCA hR0 hRa hQb
      he hε'_def)
    have hvu (t : ℝ) : (fun w => v t w + m - y t w) = fun w => v t w - u t w := by
      funext w; rw [hu_def]; ring
    have hF : ContinuousOn (Function.uncurry fun t z =>
        (v t z - u t z) ^ 2 + normGradSqFun (S.base.metric t) (fun w => v t w - u t w) z)
        (Icc (b - T + 1) (b - θ) ×ˢ univ) := by
      have htime : Icc (b - T + 1) (b - θ) ⊆ Icc a b :=
        fun t ht => ⟨haT.trans (hss'.trans ht.1), ht.2.trans hdb.le⟩
      have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
      have hvu' := (hvs.sub hu).mono (prod_mono hband Subset.rfl)
      exact (hvu'.continuousOn.pow 2).add
        (gradient_norm_sq_continuousOn_family _ hmetric (fun t z => v t z - u t z) hvu')
    unfold improveCoordinateCloseness
    calc _ = ∫⁻ t in Icc (b - T + 1) (b - θ), ∫⁻ z, ENNReal.ofReal
          ((v t z - u t z) ^ 2 + normGradSqFun (S.base.metric t) (fun w => v t w - u t w) z)
          ∂conjugateKernelMeasure S.base.metric K b x t := by
          apply setLIntegral_congr_fun measurableSet_Icc
          intro t _
          apply lintegral_congr
          intro z
          rw [hvu t]
          congr 3
          rw [hu_def]; ring
      _ = _ := lintegral_moving_eq_ofReal hK hg (haT.trans hss') hs'd hdb x _ hF
          (fun t _ z => add_nonneg (sq_nonneg _) (normGradSqFun_nonneg _ _ _))
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbudget
  · -- The oscillation.
    intro t ht t' ht' z z'
    have h1 := hvbound t (hband ht) z
    have h2 := hvbound t' (hband ht') z'
    have hsame : v t z + m - (v t' z' + m) = v t z - v t' z' := by ring
    rw [hsame]
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  · -- The gradient bound.
    intro t ht z
    have hvt := hslice v hvs t (hband ht)
    have hfun : (fun w => v t w + m) = fun w => v t w - (-m) := by funext w; ring
    have hgrad : normGradSqFun (S.base.metric t) (fun w => v t w + m) z =
        normGradSqFun (S.base.metric t) (v t) z := by
      rw [hfun]
      exact normGradSqFun_sub_const (S.base.metric t) (hvt.mdifferentiableAt (by simp)) (-m)
    have hSR : ∀ q ∈ Ioo (b - T) t, ∀ (w : M) (V : TangentSpace I w),
        -2 * ricciTensor (S.base.metric q) w V V ≤
          deriv (fun r => (S.base.metric r).inner w V V) q := by
      intro q hq w V
      have hh := metricDerivAt S hS ⟨q, hflow ⟨haT.trans_lt hq.1, hq.2.trans_le
        (ht.2.trans hdb.le)⟩⟩ w V V
      change HasDerivAt _ (-2 * metricRicciAt (S.base.metric q) w (vec2 V V)) q at hh
      simpa only [SolutionOn.family_metric,
        DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
    have hts : b - T < t := by linarith [ht.1]
    have hn2 := kernelEvolution_normGradSq_le_of_abs_le hK hg haT hts (ht.2.trans hdb.le)
      hq₀.continuous (fun _ => hφZ _) hSR z
    rw [← hv_def] at hn2
    change Real.sqrt (normGradSqFun (S.base.metric t) (fun w => v t w + m) z) ≤ 1 * Z
    rw [hgrad, one_mul]
    have hle : normGradSqFun (S.base.metric t) (v t) z ≤ Z ^ 2 := by
      refine hn2.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg Z, ht.1]
    calc Real.sqrt _ ≤ Real.sqrt (Z ^ 2) := Real.sqrt_le_sqrt hle
      _ = Z := Real.sqrt_sq hZ0.le

end RicciFlow.Bamler.Structure
