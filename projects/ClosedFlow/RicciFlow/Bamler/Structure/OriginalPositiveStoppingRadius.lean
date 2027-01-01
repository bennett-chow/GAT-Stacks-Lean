/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalStoppingStartupTests
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingPositiveStoppingRadius

/-! # An actual positive stopping scale on the original closed row

Original unit tests supply the passing upper range. A genuine strict
failure at a positive lower radius then selects a positive equality scale
for the normalized test, with strict passage at EVERY larger radius.
The threshold is chosen before the source and model.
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

/-- A strict failed normalized test on the actual original source
produces a positive equality radius below the fixed startup range, followed
by strict passage at every larger radius through `1/10`. The original
metric, kernel, coordinates and pole are retained throughout. -/
theorem exists_original_row_positive_stopping_radius_threshold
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
    ∀ rb ∈ Ioo (0 : ℝ) rmin,
    0 < twoCoordinateStoppingDefect X.data.S.base.metric X.kernel y t q σ rb →
    let M1 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedGradientLength X.data.S.base.metric (y 0) 0 v x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v
    let M2 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian X.data.S.base.metric y 0 v x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v
    ∃ ρ ∈ Ioo rb rmin,
      twoCoordinateStoppingCost X.data.S.base.metric X.kernel y t q
        (t - ρ ^ 2) (t - σ * ρ ^ 2) = (σ / ρ ^ 2) * min (M1 ρ) (M2 ρ) ∧
      ∀ r ∈ Ioc ρ (1 / 10 : ℝ),
      twoCoordinateStoppingCost X.data.S.base.metric X.kernel y t q
        (t - r ^ 2) (t - σ * r ^ 2) < (σ / r ^ 2) * min (M1 r) (M2 r) := by
  obtain ⟨δ₀, hδ₀, hmax, hstartup⟩ :=
    exists_original_row_strict_stopping_startup_threshold.{u, uE} A F hσ hrmin
  refine ⟨δ₀, hδ₀, hmax, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq rb hrb hbad
  have hδ512 : δ ≤ 1 / 512 := hδ.2.trans hmax
  let g := X.data.S.base.metric
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let f := twoCoordinateStoppingDefect g X.kernel y t q σ
  have hpass (r : ℝ) (hr : r ∈ Icc rmin (1 / 10 : ℝ)) : f r < 0 := by
    have hh := hstartup E hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq r hr
    exact sub_neg.mpr hh.2.2
  have htop : f rmin < 0 := hpass rmin ⟨le_rfl, hrmin.2⟩
  have hK : IsEvolvingHeatKernel g a 0 X.kernel := by
    simpa only [g, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ512]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hDtime : D ⊆ Icc a 0 := fun v hv =>
    ⟨by linarith only [ha8, hv.1], by linarith only [hv.2]⟩
  have hDsplit : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hv.1, hv.2, hinv, hδ512]
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hDsplit Subset.rfl)
  have hJD := hDtime.trans hJ'
  have hrmin2 : rmin ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
    (sq_le_sq₀ hrmin.1.le (by norm_num)).2 hrmin.2
  have has : a ≤ t - rmin ^ 2 := by
    nlinarith only [ha8, ht.1, hrmin2]
  have hwindow : Icc (t - rmin ^ 2) (t - σ * rb ^ 2) ⊆ D := by
    intro v hv
    have hprod : 0 ≤ σ * rb ^ 2 := mul_nonneg hσ.1.le (sq_nonneg rb)
    constructor <;> nlinarith only [hv.1, hv.2, ht.1, ht.2, hrmin2, hprod]
  obtain ⟨ρ, hρ, hzero, hbelow⟩ := X.data.isSolution.exists_positive_twoCoordinateStoppingRadius
    y hJD hys hK hg hσ hrb.1 hrb.2.le has
    (by linarith only [ht.2] : t ≤ 0) hwindow q hbad htop
  dsimp only
  refine ⟨ρ, hρ, sub_eq_zero.mp hzero, ?_⟩
  intro r hr
  have hh : f r < 0 := by
    by_cases hlow : r ≤ rmin
    · exact hbelow r ⟨hr.1, hlow⟩
    · exact hpass r ⟨(lt_of_not_ge hlow).le, hr.2⟩
  exact sub_neg.mp hh
end RicciFlow.Bamler.Structure
