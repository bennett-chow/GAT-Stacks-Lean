/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenLocalOsc
import RicciFlow.Bamler.Entropy.KernelWeightedMeasure

/-! # The chart energy localization, over the chart coarea inequality

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6942–6975.

This file proves the frozen `SplitFiberChartEnergyStatementGen E n`
(`Prop173FloorSelectionGenLocalOsc`) from one named child
(`splitFiberChartEnergyGen_of_coarea`):

* `SplitFiberChartCoareaStatementGen` (the chart coarea inequality): for a continuous weight
  `w ≥ 0` and a plane chart `Φ` of `Σ ∩ U` with injective differential,
  `∫_{B(0,R)} w ∘ Φ · J_Φ` is at most the lower density at `a` of `∫_{U ∩ y⁻¹(cube)} w |ω_k|`
  against the Riemannian volume, where `J_Φ = √det(⟨∂_iΦ, ∂_jΦ⟩)` is the area density.

Proved here: the conjugate kernel measure at time `t ∈ [-2,-1]` is the Perelman weighted
measure `(4π|t|)^{-n/2} e^{-f} dg` (`conjugateKernelMeasure_eq_perelmanWeightedMeasure`), and
`(8π)^{n/2} (4π|t|)^{-n/2} ≥ 1`; the metric lower bound `‖e‖² ≤ Q |dΦ e|²` gives
`Q J_Φ ≥ 1` (`one_le_mul_sqrt_of_quadratic_floor`). The child is applied with the weight
`w = |∇f|⁴ (4π|t|)^{-n/2} e^{-f}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child -/

/-- **Child: the chart coarea inequality.** Bamler III, proof of `Prop_Slicing`, lines
6942–6975 (the coarea formula and the area formula). On a normalized source, at a time `t`
where the coordinates `y(t, ·)` are smooth and `a` is a regular value (`k = n - 2`), for a
continuous weight `w ≥ 0`, an open `U` and a map `Φ` from the plane that is smooth on
`B(0, R)`, injective there with injective differential, and maps `B(0, R)` into `Σ ∩ U`
(`Σ = y(t, ·)⁻¹(a)`):
`∫_{B(0,R)} w(Φ v) J_Φ(v) dv ≤ liminf_{ρ → 0+} (2ρ)^{-k} ∫_{U ∩ {|y - a|_∞ < ρ}} w |ω_k| dg`,
with `J_Φ = √det(⟨∂_iΦ, ∂_jΦ⟩_{g(t)})` and `|ω_k| = splitPrefixJacobianGen`.

Why true: by the area formula for the injective immersion `Φ`, the left side is
`∫_{Φ(B(0,R))} w dH² ≤ ∫_{Σ ∩ U} w dH²`. Near the compact regular fiber `Σ`, `y(t, ·)` is a
submersion (the regular set is open and `{|y - a|_∞ ≤ ρ}` shrinks to `Σ` by compactness), so
the coarea formula with Jacobian `|ω_k|` gives, for small `ρ`,
`∫_{U ∩ {|y - a|_∞ < ρ}} w |ω_k| dg = ∫_{|b - a|_∞ < ρ} ∫_{Σ_b ∩ U} w dH² db`. In graph charts
with the level as a parameter (`exists_local_inverse_gen`) the fibers `Σ_b` converge smoothly
to `Σ`; since `U` is open and `w ≥ 0` is continuous, Fatou gives
`liminf_{b → a} ∫_{Σ_b ∩ U} w dH² ≥ ∫_{Σ ∩ U} w dH²`, and the cube average of a function with
this lower limit at `a` has lower limit at least `∫_{Σ ∩ U} w dH²`. A direct route avoids
Hausdorff measure: extend `Φ` on a closed sub-ball to `Ψ(v, b)` with `y(Ψ(v, b)) = b`,
injective for `|b - a|` small; change variables, and use `|ω_k| · Jac Ψ = J_{Ψ(·, b)}` and
the continuity of `J_{Ψ(·, b)}` in `b`; then exhaust `B(0, R)` by closed sub-balls.

Size: 800–1300 lines (the local `k`-scalar coarea inequality in graph charts with a level
parameter, the finite patch cover, and the closed-sub-ball exhaustion). -/
def SplitFiberChartCoareaStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ClosedUnitRicciSource.{u} E) (y : Fin (n - 2) → ℝ → X.data.M → ℝ) (t : ℝ)
    (a : Fin (n - 2) → ℝ),
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t)) →
    RegularSplitFiber X y t a →
    ∀ w : X.data.M → ℝ, Continuous w → (∀ x, 0 ≤ w x) →
    ∀ U : Set X.data.M, IsOpen U →
    ∀ (Φ : EuclideanSpace ℝ (Fin 2) → X.data.M) (R : ℝ),
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ (Metric.ball 0 R) →
      InjOn Φ (Metric.ball 0 R) → MapsTo Φ (Metric.ball 0 R) (splitFiber y t a ∩ U) →
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v)) →
      ∫⁻ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ENNReal.ofReal
        (w (Φ v) * Real.sqrt (Matrix.of fun i j : Fin 2 => (X.data.S.base.metric t).inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v
            (EuclideanSpace.single j 1))).det) ≤
        Filter.liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ (n - 2))⁻¹) *
          ∫⁻ x in U ∩ {x | ∀ j, |y j t x - a j| < ρ},
            ENNReal.ofReal (w x * splitPrefixJacobianGen X y (Fin.last (n - 2)) t x)
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric t))
          (𝓝[>] 0)

/-! ## Elementary bounds -/

/-- A quadratic form on `ℝ²` bounded below by the identity has determinant at least one. -/
private theorem one_le_det_of_quadratic_floor {A B C : ℝ}
    (h : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ x ^ 2 * A + 2 * x * y * B + y ^ 2 * C) :
    1 ≤ A * C - B ^ 2 := by
  have hA : 1 ≤ A := by have h1 := h 1 0; norm_num at h1; linarith
  have hC : 1 ≤ C := by have h1 := h 0 1; norm_num at h1; linarith
  rcases hA.lt_or_eq with hA' | hA'
  · have h1 := h (-B) (A - 1)
    have key : 0 ≤ (A - 1) * ((C - 1) * (A - 1) - B ^ 2) := by linarith
    have hB : 0 ≤ (C - 1) * (A - 1) - B ^ 2 :=
      (mul_nonneg_iff_of_pos_left (sub_pos.2 hA')).1 key
    linarith
  · have hB : B = 0 := by
      by_contra hB
      have h2 := h (-C / (2 * B)) 1
      have hx : 2 * (-C / (2 * B)) * 1 * B = -C := by field_simp
      rw [← hA'] at h2
      linarith
    rw [hB, ← hA']
    linarith

/-- If `x² + y² ≤ Q (x² a + 2xy b + y² c)` for all `x, y`, then `Q √(ac - b²) ≥ 1`. -/
private theorem one_le_mul_sqrt_of_quadratic_floor {Q a b c : ℝ} (hQ : 0 < Q)
    (h : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ Q * (x ^ 2 * a + 2 * x * y * b + y ^ 2 * c)) :
    1 ≤ Q * Real.sqrt (a * c - b * b) := by
  have hdet : 1 ≤ (Q * a) * (Q * c) - (Q * b) ^ 2 :=
    one_le_det_of_quadratic_floor fun x y => by
      have := h x y
      linarith
  have h1 : 1 ≤ Q ^ 2 * (a * c - b * b) := by linarith
  have hQ2 : (Q⁻¹) ^ 2 ≤ a * c - b * b :=
    calc (Q⁻¹) ^ 2 = (Q⁻¹) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (Q⁻¹) ^ 2 * (Q ^ 2 * (a * c - b * b)) := by gcongr
      _ = a * c - b * b := by field_simp
  calc (1 : ℝ) = Q * Q⁻¹ := (mul_inv_cancel₀ hQ.ne').symm
    _ ≤ Q * Real.sqrt (a * c - b * b) := by
      gcongr
      calc Q⁻¹ = Real.sqrt ((Q⁻¹) ^ 2) := (Real.sqrt_sq (inv_nonneg.2 hQ.le)).symm
        _ ≤ Real.sqrt (a * c - b * b) := Real.sqrt_le_sqrt hQ2

/-! ## Assembly -/

/-- **The chart energy localization over the chart coarea inequality.** -/
theorem splitFiberChartEnergyGen_of_coarea {n : ℕ}
    (hC : SplitFiberChartCoareaStatementGen.{u} E n) :
    SplitFiberChartEnergyStatementGen.{u} E n := by
  intro hdim hn X δ y htime hδ hks _ hsplit t ht a hreg U hU Φ R Q hQ hΦ hinj hmaps hlow
  have hC' := hC hdim hn
  subst hdim
  set g := X.data.S.base.metric with hgdef
  set f : X.data.M → ℝ := kernelPotential g X.kernel t 0 X.data.basepoint with hfdef
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hks4 : X.kernelStart ≤ -4 := by
    have hh' := hks
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh'
    linarith only [hh', hinv]
  have hKer : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    have hh' := X.isKernel
    rwa [htime] at hh'
  have hst : X.kernelStart ≤ t := by linarith only [hks4, ht.1]
  have ht0 : t < 0 := by linarith only [ht.2]
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f :=
    kernelPotential_contMDiff hKer hst ht0 (le_refl (0 : ℝ)) X.data.basepoint
  have hν := conjugateKernelMeasure_eq_perelmanWeightedMeasure hKer hst ht0
    (le_refl (0 : ℝ)) X.data.basepoint
  -- the coordinates are smooth at time `t`
  have hy : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t) := by
    intro j
    refine splitting_component_contMDiff (hsplit.smooth j) ⟨?_, ?_⟩
    · simp only [splittingStart, one_pow, mul_one, zero_sub]
      linarith only [hinv, ht.1]
    · simp only [splittingEnd, one_pow, mul_one, zero_sub]
      linarith only [hδ.2, ht.2]
  -- the weight
  set c : ℝ := perelmanDensityPrefactor (Module.finrank ℝ E) (0 - t) with hcdef
  have hτ : 0 < 4 * Real.pi * (0 - t) := by nlinarith [Real.pi_pos]
  have hc0 : 0 ≤ c := Real.rpow_nonneg hτ.le _
  set w : X.data.M → ℝ := fun x => normGradSqFun (g t) f x ^ 2 * (c * Real.exp (-f x))
    with hwdef
  have hw : Continuous w := ((normGradSqFun_continuous (g t) hf).pow 2).mul
    (continuous_const.mul (Real.continuous_exp.comp hf.continuous.neg))
  have hw0 : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg (sq_nonneg _) (mul_nonneg hc0 (Real.exp_pos _).le)
  -- the differential is injective
  have himm : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v) := by
    intro v hv
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    have h1 := hlow v hv e
    simp only [he, map_zero, mul_zero] at h1
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _)))
  have hmain := hC' X y t a hy hreg w hw hw0 U hU Φ R hΦ hinj hmaps himm
  -- the energy against the conjugate kernel measure is the weighted volume integral
  have hE : splitFiberEnergyOnGen X y t a U =
      Filter.liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ (Module.finrank ℝ E - 2))⁻¹) *
        ∫⁻ x in U ∩ {x | ∀ j, |y j t x - a j| < ρ}, ENNReal.ofReal
          (w x * splitPrefixJacobianGen X y (Fin.last (Module.finrank ℝ E - 2)) t x)
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t)) (𝓝[>] 0) := by
    unfold splitFiberEnergyOnGen
    rw [hν]
    congr 1
    funext ρ
    congr 1
    have hS : MeasurableSet (U ∩ {x | ∀ j, |y j t x - a j| < ρ}) := by
      refine (hU.inter ?_).measurableSet
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_abs.comp ((hy j).continuous.sub continuous_const))
          continuous_const
    have hd : Measurable fun x =>
        ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) (0 - t) f x) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_exp.comp hf.continuous.neg))).measurable
    unfold perelmanWeightedMeasure
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hd _ hS
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, perelmanDensity, hwdef]
    rw [← ENNReal.ofReal_mul (mul_nonneg hc0 (Real.exp_pos _).le)]
    congr 1
    ring
  rw [hE]
  -- the constants
  have hK8 : 0 ≤ Q * (8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    mul_nonneg hQ.le (Real.rpow_nonneg (by positivity) _)
  have hc8 : 1 ≤ (8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * c := by
    have hP : 0 < (4 * Real.pi * (0 - t)) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
      Real.rpow_pos_of_pos hτ _
    have hc' : c = ((4 * Real.pi * (0 - t)) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ := by
      rw [hcdef, perelmanDensityPrefactor, Real.rpow_eq_pow, neg_div, Real.rpow_neg hτ.le]
    rw [hc', le_mul_inv_iff₀ hP, one_mul]
    exact Real.rpow_le_rpow hτ.le (by nlinarith [Real.pi_pos, ht.1]) (by positivity)
  set Jd : EuclideanSpace ℝ (Fin 2) → ℝ := fun v =>
    Real.sqrt (Matrix.of fun i j : Fin 2 => (g t).inner (Φ v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v
        (EuclideanSpace.single j 1))).det with hJd
  -- the pointwise bound
  have hpt : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ENNReal.ofReal (normGradSqFun (g t) f (Φ v) ^ 2 * Real.exp (-f (Φ v))) ≤
        ENNReal.ofReal (Q * (8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          ENNReal.ofReal (w (Φ v) * Jd v) := by
    intro v hv
    have hJ1 : 1 ≤ Q * Jd v := by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v
      let B : E →L[ℝ] E →L[ℝ] ℝ := (g t).inner (Φ v)
      have hlv : ∀ e, ‖e‖ ^ 2 ≤ Q * B (L e) (L e) := hlow v hv
      have hB : ∀ p q, B p q = B q p := (g t).symm (Φ v)
      simp only [hJd]
      change 1 ≤ Q * Real.sqrt (Matrix.of fun i j : Fin 2 =>
        B (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))).det
      simp only [Matrix.det_fin_two, Matrix.of_apply]
      rw [hB (L (EuclideanSpace.single 1 1)) (L (EuclideanSpace.single 0 1))]
      refine one_le_mul_sqrt_of_quadratic_floor hQ fun x y => ?_
      have h1 := hlv (x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1)
      have hn2 : ‖x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [hn2] at h1
      simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul] at h1
      rw [hB (L (EuclideanSpace.single 1 1)) (L (EuclideanSpace.single 0 1))] at h1
      linarith
    rw [← ENNReal.ofReal_mul hK8]
    apply ENNReal.ofReal_le_ofReal
    have hN : 0 ≤ normGradSqFun (g t) f (Φ v) ^ 2 * Real.exp (-f (Φ v)) := by positivity
    simp only [hwdef]
    calc normGradSqFun (g t) f (Φ v) ^ 2 * Real.exp (-f (Φ v))
        = normGradSqFun (g t) f (Φ v) ^ 2 * Real.exp (-f (Φ v)) * 1 * 1 := by ring
      _ ≤ normGradSqFun (g t) f (Φ v) ^ 2 * Real.exp (-f (Φ v)) *
            ((8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * c) * (Q * Jd v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc8 hN) hJ1 zero_le_one
            (mul_nonneg hN (by linarith))
      _ = Q * (8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (normGradSqFun (g t) f (Φ v) ^ 2 * (c * Real.exp (-f (Φ v))) * Jd v) := by ring
  calc _ ≤ ∫⁻ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ENNReal.ofReal (Q * (8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          ENNReal.ofReal (w (Φ v) * Jd v) := setLIntegral_mono' measurableSet_ball hpt
    _ = ENNReal.ofReal (Q * (8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          ENNReal.ofReal (w (Φ v) * Jd v) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr

end RicciFlow.Bamler.Structure
