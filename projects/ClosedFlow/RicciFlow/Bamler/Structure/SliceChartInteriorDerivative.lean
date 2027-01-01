/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivativeHyp

/-! # Interior gradient and Hessian bounds for the transformed coordinates

Assembly of `SliceChartInteriorDerivativeStatement` over the interior standard
parabolic estimate at order two, `Bamler.StdParabolic.StdParabolicInteriorModelAt 2`
(Bamler, Inventiones 2023, Lemma 9.15(b), `τ = r²`, on manifolds modelled on an inner
product space). The order-one case of that estimate is proved
(`stdParabolicInteriorModelAt_one`), so the gradient bound is unconditional.

Fix `c = min (1/20) h₀`, with `h₀` from the slice-chart coordinate bound. Every point
`z` with `d_t(q, z) < s/4` is the center of the backward cylinder `P(z; c s, -(c s)²)`
on which `HypB` holds with `A = C₀ s` (`sliceChart_hypB`). The interior estimate at
order `m` gives `|∇^m ŷ| ≤ C_m C₀ s (c s)⁻ᵐ` on `P(z; c s/2, -(c s)²/4)`, in particular
at `(t', z)` for every `t' ∈ [t - (c s)²/4, t]`.

## Main results

* `sliceChartInteriorDerivative_of_children`: the frozen statement over order two.
* `SliceChartInteriorDerivativeWindowStatement`: the same bounds on the time window
  `[t - h₁ s², t]`, together with `|∇³ŷ| ≤ C / s²`, measured with the metric of the
  same time.
* `sliceChartInteriorDerivativeWindow_of_children`: the window statement over orders
  two and three.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open Bamler.StdParabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- A square-root bound gives a square bound, with no sign hypothesis on the radicand. -/
theorem le_sq_of_sqrt_le {x a C : ℝ} (h : Real.sqrt x ≤ a) (haC : a ≤ C) : x ≤ C ^ 2 := by
  rcases le_or_gt 0 x with hx | hx
  · calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.trans haC) 2
  · nlinarith only [hx, sq_nonneg C]

/-- **Order-`m` interior bound for one transformed coordinate.** Given the interior
estimate at order `m` with constant `Cm` for the actual flow, the `m`-th covariant
derivative of `ŷᵢ` at `(t', z)`, `t' ∈ [t - (c s)²/4, t]`, `d_t(q, z) < s/4`, is at most
`Cm C₀ s / (c s)ᵐ`. The slice is smooth. -/
theorem sliceChart_funDerivNorm_le {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} {y : Fin 2 → ℝ → X.data.M → ℝ}
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {q : X.data.M} {t η s : ℝ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (ht : t ≤ 0) (hη : η ∈ Ioc (0 : ℝ) 1) (hs : 0 < s)
    (hkst : X.kernelStart ≤ splittingStart t η s)
    (hst0 : splittingStart 0 δ 1 ≤ splittingStart t η s)
    (hend : t + s ^ 2 ≤ splittingEnd 0 δ 1)
    (hrad : ENNReal.ofReal s ≤ curvatureRadius X.data.S q t)
    {C₀ h₀ c : ℝ}
    (hcoord : ∀ i (t' : ℝ) (x : X.data.M), t' ∈ Icc (t - h₀ * s ^ 2) (t + h₀ * s ^ 2) →
      riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (3 / 10 * s) →
      |splittingLinearAction B (poleShiftedCoordinates y t q) i t' x| ≤ C₀ * s)
    (hc : 0 < c) (hc20 : c ≤ 1 / 20) (hch : c ^ 2 ≤ h₀) {m : ℕ} {Cm : ℝ}
    (hm : ∀ (Du : RealTimeInterval) (v : ℝ → X.data.M → ℝ) (x : X.data.M) (τ r A α : ℝ),
      HypB X.data.S Du v x τ r (r ^ 2) A α → Ioc (τ - r ^ 2) τ ⊆ X.domain.regular →
        Ioc (τ - r ^ 2) τ ⊆ Du.regular → ConclB X.data.S v x τ r (r ^ 2) A Cm m 0)
    (i : Fin 2) {t' : ℝ} {z : X.data.M} (ht' : t' ∈ Icc (t - (c * s) ^ 2 / 4) t)
    (hz : riemannianEDistOf (X.data.S.base.metric t) q z < ENNReal.ofReal (s / 4)) :
    funDerivNorm (X.data.S.base.metric t') m
        (splittingLinearAction B (poleShiftedCoordinates y t q) i t') z ≤
      Cm * (C₀ * s) / (c * s) ^ m ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (splittingLinearAction B (poleShiftedCoordinates y t q) i t') := by
  obtain ⟨Du, hB, hreg, hregu⟩ :=
    sliceChart_hypB X hJ hy B ht hη hs hkst hst0 hend hrad hcoord hc hc20 hch i hz
  have hC := hm Du _ z t (c * s) (C₀ * s) 0 hB hreg hregu
  have hr : 0 < c * s := mul_pos hc hs
  have hr2 : 0 < (c * s) ^ 2 := by positivity
  refine ⟨?_, hB.heat.sliceSmooth t'
    (hB.heat_carrier ⟨by linarith only [ht'.1, hr2], ht'.2⟩)⟩
  have hmin : min ((c * s) ^ 2) ((c * s) ^ 2 / 4) = (c * s) ^ 2 / 4 :=
    min_eq_right (by linarith only [hr2])
  have hmem : (t', z) ∈ Bamler.StdParabolic.parabolicNbhd X.data.S.base.metric z t (c * s / 2)
      (-min ((c * s) ^ 2) ((c * s) ^ 2 / 4)) := by
    refine ⟨?_, ?_⟩
    · rw [hmin, uIcc_of_ge (by linarith only [hr2])]
      exact ⟨by linarith only [ht'.1], ht'.2⟩
    · change riemannianEDistOf (X.data.S.base.metric t) z z < ENNReal.ofReal (c * s / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
  have hp := hC.1 rfl (t', z) hmem
  simp only [mul_zero, add_zero, zpow_neg, zpow_natCast, mixedDerivNorm,
    iteratedDeriv_zero] at hp
  rw [div_eq_mul_inv]
  exact hp

/-- **The frozen slice-chart interior derivative statement, over the interior standard
parabolic estimate at order two.** The gradient part uses only the proved order-one
case. -/
theorem sliceChartInteriorDerivative_of_children
    (h2 : StdParabolicInteriorModelAt.{u, uE} 2) :
    SliceChartInteriorDerivativeStatement.{u, uE} := by
  intro A
  obtain ⟨C₀, h₀, η₀, hC₀, hh₀, hη₀, hcb⟩ := sliceChartCoordinateBoundStatement.{u, uE} A
  obtain ⟨C₁, hC₁, h1'⟩ := stdParabolicInteriorModelAt_one.{u, uE} 4
  obtain ⟨C₂, hC₂, h2'⟩ := h2 4
  set c : ℝ := min (1 / 20) h₀ with hcdef
  have hc : 0 < c := lt_min (by norm_num) hh₀.1
  have hc20 : c ≤ 1 / 20 := min_le_left _ _
  have hch : c ^ 2 ≤ h₀ := by
    have := min_le_right (1 / 20 : ℝ) h₀
    nlinarith only [this, hc, hc20]
  refine ⟨C₁ * C₀ / c + C₂ * C₀ / c ^ 2 + 1, min η₀ 1, by positivity,
    lt_min hη₀ one_pos, ?_⟩
  intro E _ _ _ hdim X δ y htime hJ hy q t η s B ht hη hs hkst hst0 hend hrad hent hv
    g yt i z hz
  have hcoord := hcb E hdim X δ y htime hJ hy q t η s B ht
    ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ hs hkst hst0 hend hrad hent hv
  have hη1 : η ∈ Ioc (0 : ℝ) 1 := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hs0 := hs.1
  have hcs2 : 0 ≤ (c * s) ^ 2 := sq_nonneg _
  have htt : t ∈ Icc (t - (c * s) ^ 2 / 4) t := ⟨by linarith only [hcs2], le_rfl⟩
  obtain ⟨hg1, hsm⟩ := sliceChart_funDerivNorm_le X hJ hy B ht0 hη1 hs0 hkst hst0 hend hrad
    hcoord hc hc20 hch (h1' E hdim X.data.M X.domain X.data.S X.data.isSolution) i htt hz
  obtain ⟨hh1, -⟩ := sliceChart_funDerivNorm_le X hJ hy B ht0 hη1 hs0 hkst hst0 hend hrad
    hcoord hc hc20 hch (h2' E hdim X.data.M X.domain X.data.S X.data.isSolution) i htt hz
  rw [funDerivNorm_one_eq_sqrt_inner_gradient _ hsm] at hg1
  rw [funDerivNorm_two_eq_sqrt_normSq_hessTensorAt _ hsm] at hh1
  have hT1 : 0 ≤ C₁ * C₀ / c := by positivity
  have hT2 : 0 ≤ C₂ * C₀ / c ^ 2 := by positivity
  have he1 : C₁ * (C₀ * s) / (c * s) ^ 1 = C₁ * C₀ / c := by
    field_simp
  have he2 : C₂ * (C₀ * s) / (c * s) ^ 2 = C₂ * C₀ / c ^ 2 / s := by
    field_simp
  rw [he1] at hg1
  rw [he2] at hh1
  refine ⟨le_sq_of_sqrt_le hg1 (by linarith only [hT2]), le_sq_of_sqrt_le hh1 ?_⟩
  exact div_le_div_of_nonneg_right (by linarith only [hT1]) hs0.le

/-- **Window form, with the third derivative.** The slice-chart interior bounds hold on
the time window `[t - h₁ s², t]`, measured with the metric of the same time, on the
time-`t` ball of radius `s / 4`; in addition `|∇³ŷᵢ| ≤ C / s²` there. The constants
`C, η₁, h₁` depend only on `A`. -/
def SliceChartInteriorDerivativeWindowStatement : Prop :=
  ∀ A : ℝ, ∃ C η₁ h₁ : ℝ, 0 < C ∧ 0 < η₁ ∧ h₁ ∈ Ioc (0 : ℝ) 1 ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ (q : X.data.M) (t η s : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → η ∈ Ioc (0 : ℝ) η₁ → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ splittingStart t η s →
  splittingStart 0 δ 1 ≤ splittingStart t η s →
  t + s ^ 2 ≤ splittingEnd 0 δ 1 →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q →
  IsStrongSplittingMap X.data.S.base.metric X.kernel t η s q
    (splittingLinearAction B (poleShiftedCoordinates y t q)) →
  ∀ (i : Fin 2) (t' : ℝ) (z : X.data.M), t' ∈ Icc (t - h₁ * s ^ 2) t →
    riemannianEDistOf (X.data.S.base.metric t) q z < ENNReal.ofReal (s / 4) →
    let g := X.data.S.base.metric t'
    let v : X.data.M → ℝ := splittingLinearAction B (poleShiftedCoordinates y t q) i t'
    g.inner z (gradientFun g v z) (gradientFun g v z) ≤ C ^ 2 ∧
      normSq0S g z 2 (hessTensorAt g v z) ≤ (C / s) ^ 2 ∧
      funDerivNorm g 3 v z ≤ C / s ^ 2

/-- The window statement over the interior standard parabolic estimate at orders two
and three. -/
theorem sliceChartInteriorDerivativeWindow_of_children
    (h2 : StdParabolicInteriorModelAt.{u, uE} 2) (h3 : StdParabolicInteriorModelAt.{u, uE} 3) :
    SliceChartInteriorDerivativeWindowStatement.{u, uE} := by
  intro A
  obtain ⟨C₀, h₀, η₀, hC₀, hh₀, hη₀, hcb⟩ := sliceChartCoordinateBoundStatement.{u, uE} A
  obtain ⟨C₁, hC₁, h1'⟩ := stdParabolicInteriorModelAt_one.{u, uE} 4
  obtain ⟨C₂, hC₂, h2'⟩ := h2 4
  obtain ⟨C₃, hC₃, h3'⟩ := h3 4
  set c : ℝ := min (1 / 20) h₀ with hcdef
  have hc : 0 < c := lt_min (by norm_num) hh₀.1
  have hc20 : c ≤ 1 / 20 := min_le_left _ _
  have hch : c ^ 2 ≤ h₀ := by
    have := min_le_right (1 / 20 : ℝ) h₀
    nlinarith only [this, hc, hc20]
  have hc4 : c ^ 2 / 4 ≤ 1 := by nlinarith only [hc, hc20]
  refine ⟨C₁ * C₀ / c + C₂ * C₀ / c ^ 2 + C₃ * C₀ / c ^ 3 + 1, min η₀ 1, c ^ 2 / 4,
    by positivity, lt_min hη₀ one_pos, ⟨by positivity, hc4⟩, ?_⟩
  intro E _ _ _ hdim X δ y htime hJ hy q t η s B ht hη hs hkst hst0 hend hrad hent hv
    i t' z ht' hz g v
  have hcoord := hcb E hdim X δ y htime hJ hy q t η s B ht
    ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ hs hkst hst0 hend hrad hent hv
  have hη1 : η ∈ Ioc (0 : ℝ) 1 := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hs0 := hs.1
  have ht'' : t' ∈ Icc (t - (c * s) ^ 2 / 4) t :=
    ⟨by have := ht'.1; rw [mul_pow]; linarith only [this], ht'.2⟩
  obtain ⟨hg1, hsm⟩ := sliceChart_funDerivNorm_le X hJ hy B ht0 hη1 hs0 hkst hst0 hend hrad
    hcoord hc hc20 hch (h1' E hdim X.data.M X.domain X.data.S X.data.isSolution) i ht'' hz
  obtain ⟨hh1, -⟩ := sliceChart_funDerivNorm_le X hJ hy B ht0 hη1 hs0 hkst hst0 hend hrad
    hcoord hc hc20 hch (h2' E hdim X.data.M X.domain X.data.S X.data.isSolution) i ht'' hz
  obtain ⟨hk1, -⟩ := sliceChart_funDerivNorm_le X hJ hy B ht0 hη1 hs0 hkst hst0 hend hrad
    hcoord hc hc20 hch (h3' E hdim X.data.M X.domain X.data.S X.data.isSolution) i ht'' hz
  rw [funDerivNorm_one_eq_sqrt_inner_gradient _ hsm] at hg1
  rw [funDerivNorm_two_eq_sqrt_normSq_hessTensorAt _ hsm] at hh1
  have hT1 : 0 ≤ C₁ * C₀ / c := by positivity
  have hT2 : 0 ≤ C₂ * C₀ / c ^ 2 := by positivity
  have hT3 : 0 ≤ C₃ * C₀ / c ^ 3 := by positivity
  have he1 : C₁ * (C₀ * s) / (c * s) ^ 1 = C₁ * C₀ / c := by
    field_simp
  have he2 : C₂ * (C₀ * s) / (c * s) ^ 2 = C₂ * C₀ / c ^ 2 / s := by
    field_simp
  have he3 : C₃ * (C₀ * s) / (c * s) ^ 3 = C₃ * C₀ / c ^ 3 / s ^ 2 := by
    field_simp
  rw [he1] at hg1
  rw [he2] at hh1
  rw [he3] at hk1
  refine ⟨le_sq_of_sqrt_le hg1 (by linarith only [hT2, hT3]), le_sq_of_sqrt_le hh1 ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith only [hT1, hT3]) hs0.le
  · exact hk1.trans (div_le_div_of_nonneg_right (by linarith only [hT1, hT2]) (by positivity))

end RicciFlow.Bamler.Structure
