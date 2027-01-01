/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalStrictStoppingStartup
import RicciFlow.Bamler.Structure.ShiftedStrongSplitting
import RicciFlow.Bamler.Structure.StrongSplittingPrefixDenominators
import RicciFlow.Bamler.Structure.SplittingStaticRadiusRestriction
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.OrderedJacobianAffineAction
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # Strict startup of both scale-normalized original stopping tests

The same original strong coordinates are inherited at every retained pole.
Their two actual half-age denominator floors and the original common charge
produce both strict stopping tests uniformly on a fixed positive radius range.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The original unit tests produce positive actual prefix denominators
and strict passage of BOTH normalized stopping tests. All constants are
chosen before the source/model and every retained pole/radius. -/
theorem exists_original_row_strict_stopping_startup_threshold
    (A F : ℝ) {σ rmin : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2))
    (hrmin : rmin ∈ Ioc (0 : ℝ) (1 / 10)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 512 ∧
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
    ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    -A ≤ X.entropy → X.almostStatic δ →
    ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) →
    ∀ r ∈ Icc rmin (1 / 10 : ℝ),
    let M1 := ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedGradientLength X.data.S.base.metric (y 0) 0 v x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v
    let M2 := ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian X.data.S.base.metric y 0 v x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v
    r ^ 2 / 4 ≤ M1 ∧ r ^ 2 / 4 ≤ M2 ∧
      twoCoordinateStoppingCost X.data.S.base.metric X.kernel y t q
        (t - r ^ 2) (t - σ * r ^ 2) < (σ / r ^ 2) * min M1 M2 := by
  let κ : ℝ := 1 / 48
  let γ := min (1 / 10 : ℝ) (κ * rmin ^ 2)
  have hγ : γ ∈ Ioc (0 : ℝ) (1 / 10) :=
    ⟨lt_min (by norm_num) (mul_pos (by norm_num [κ]) (sq_pos_of_pos hrmin.1)),
      min_le_left _ _⟩
  have hσ1 : σ < 1 := by linarith only [hσ.2]
  obtain ⟨δc, hδc, hδcmax, hcost⟩ :=
    exists_original_row_strict_stopping_cost_threshold.{u, uE} A F ⟨hσ.1, hσ1⟩ hrmin.1
  obtain ⟨δs, hδs, _hδsmax, hsplit⟩ :=
    exists_original_row_shifted_strong_splitting_threshold.{u, uE} A F hγ
  let δ₀ := min δc δs
  refine ⟨δ₀, lt_min hδc hδs, (min_le_left _ _).trans hδcmax, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq r hrange
  have hδcost : δ ∈ Ioc (0 : ℝ) δc := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδsplit : δ ∈ Ioc (0 : ℝ) δs := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hδ512 : δ ≤ 1 / 512 := hδcost.2.trans hδcmax
  let g := X.data.S.base.metric
  let z := fun i v x => y i v x - y i t q
  have hz := hsplit E hdim X htime δ hδsplit ha hJ hN hstatic 2 y hy t ht q hq
  have hr : 0 < r := hrmin.1.trans_le hrange.1
  have hr1 : r ≤ 1 := by linarith only [hrange.2]
  have hr2 : r ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
    (sq_le_sq₀ hr.le (by norm_num)).2 hrange.2
  have hsqmin : rmin ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hrmin.1.le hr.le).2 hrange.1
  have hbudget : γ * 1 ^ 2 ≤ κ * r ^ 2 := by
    simp only [one_pow, mul_one]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hsqmin (by norm_num [κ]))
  have hzκ := hz.restrict_radius hγ.1 hr hr1 hbudget
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ512]
  have ha8 : X.kernelStart ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have haκ : X.kernelStart ≤ splittingStart t κ r := by
    norm_num only [κ, splittingStart, inv_div, one_div_one]
    nlinarith only [ha8, ht.1, hr2]
  have hd := hzκ.half_age_prefix_jacobian_integrals_ge hK hg haκ
    (by linarith only [ht.2] : t ≤ 0) (by norm_num [κ]) hr
  have hD : Icc (-3 : ℝ) (-1) ⊆
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hv.1, hv.2, hinv, hδ512]
  have hdiff (j : Fin 2) (v : ℝ) (hv : v ∈ Icc (t - r ^ 2) (t - r ^ 2 / 2))
      (x : X.data.M) : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) (y j v) x := by
    have hvD : v ∈ Icc (-3 : ℝ) (-1) := by
      constructor <;> nlinarith only [ht.1, ht.2, hv.1, hv.2, hr2, sq_nonneg r]
    have hs := (hy.smooth j).comp_contMDiff
      (f := fun x : X.data.M => (v, x)) (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hD hvD, mem_univ x⟩)
    exact hs.mdifferentiableAt (by simp)
  have h1 (v : ℝ) (hv : v ∈ Icc (t - r ^ 2) (t - r ^ 2 / 2)) (x : X.data.M) :
      regularizedGradientLength g (z 0) 0 v x = regularizedGradientLength g (y 0) 0 v x := by
    dsimp only [regularizedGradientLength, z]
    rw [DifferentialGeometry.Geometry.Operator.normGradSqFun_sub_const (g v)
      (hdiff 0 v hv x)]
  have h2 (v : ℝ) (hv : v ∈ Icc (t - r ^ 2) (t - r ^ 2 / 2)) (x : X.data.M) :
      regularizedOrderedTwoJacobian g z 0 v x = regularizedOrderedTwoJacobian g y 0 v x := by
    have hId : (fun i r x => ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
        (y j r x - y j t q)) = z := by
      funext i r x
      change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun j => y j r x - y j t q)) i =
        y i r x - y i t q
      simp only [Matrix.one_mulVec]
    have hh := regularizedOrderedTwoJacobian_zero_centered_lowerTriangular g y
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.blockTriangular_one (fun j => y j t q) v x
      (fun j => hdiff j v hv x)
    simpa only [hId, Matrix.det_one, abs_one, one_mul] using hh
  have hvw : t - r ^ 2 ≤ t - r ^ 2 / 2 := by nlinarith only [sq_nonneg r]
  have heq (U V : ℝ → X.data.M → ℝ)
      (hh : ∀ v ∈ Icc (t - r ^ 2) (t - r ^ 2 / 2), ∀ x, U v x = V v x) :
      (∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x, U v x
        ∂conjugateKernelMeasure g X.kernel t q v) =
      ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x, V v x
        ∂conjugateKernelMeasure g X.kernel t q v := by
    apply intervalIntegral.integral_congr
    intro v hv
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (hh v (uIcc_of_le hvw ▸ hv))
  rw [heq _ _ h1, heq _ _ h2] at hd
  dsimp only at hd ⊢
  refine ⟨hd.1, hd.2, ?_⟩
  have hcostr := hcost E hdim X htime δ hδcost ha hJ hN hstatic y hy t ht q hq r hrange
  have hsmall : σ * (r ^ 2 / 4) ≤ σ / 4 := by
    have hh := mul_le_mul_of_nonneg_left (show r ^ 2 ≤ 1 by
      nlinarith only [hr2]) hσ.1.le
    nlinarith only [hh]
  have hfloor := mul_le_mul_of_nonneg_left (le_min hd.1 hd.2)
    (div_nonneg hσ.1.le (sq_nonneg r))
  have he : σ / r ^ 2 * (r ^ 2 / 4) = σ / 4 := by field_simp [hr.ne']
  rw [he] at hfloor
  exact hcostr.trans_le (hsmall.trans hfloor)
end RicciFlow.Bamler.Structure
