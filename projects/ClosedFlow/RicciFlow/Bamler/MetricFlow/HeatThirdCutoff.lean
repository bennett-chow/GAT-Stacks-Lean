/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatHessianCutoff

/-!
# The cutoff form of the interior third-derivative estimate for the heat equation

Under Ricci flow `h = ∇²u` solves the Lichnerowicz heat equation, so `□ ∇h = Rm * ∇h + ∇Rm * h`
and `□ |∇³u|² ≤ -2 |∇⁴u|² + C(n) (|Rm| |∇³u|² + |∇Rm| |∇²u| |∇³u|)`. With the weight
`e^{-a t}` the pair `(|∇²u|², |∇³u|²)` satisfies the hypotheses of the first-order Bernstein
estimate with a source (`bernstein_first_order_estimate_of_support_src`).

* `hess4NormSq g f`: `|∇⁴ f|²`, the squared norm of the Levi-Civita derivative of `∇³f`.
* `gradNormSq_hess3NormSq_le`: the Kato-type inequality `|∇|∇³f|²|² ≤ 4 |∇³f|² |∇⁴f|²`.
* `ThirdJointSmoothOn`, `ThirdEvolutionOn`: joint smoothness of `|∇³u|²` and its evolution
  inequality, as hypotheses.
* `heat_hess3NormSq_cutoff_le`: if `|∇²u|² ≤ K²`, `4 |Rm| ≤ a` and the reaction of `|∇³u|²` is at
  most `a |∇³u|² + σ |∇²u|²` where `χ > 0`, then
  `t χ² e^{-a t} |∇³u|² ≤ K² + 9 ε K² t + γ K² t` for `T σ ≤ γ`.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.HeatGradient RicciFlow.Analysis.Parabolic.BernsteinSupport
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open scoped Classical in
/-- `|∇⁴ f|²_g`: the squared norm of the Levi-Civita covariant derivative of `∇³ f`, and `0` if
`f` is not smooth. -/
def hess4NormSq (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) : ℝ :=
  if hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f then
    normSq0S g x 4
      (covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x)
  else 0

theorem hess4NormSq_nonneg (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    0 ≤ hess4NormSq g f x := by
  unfold hess4NormSq
  split_ifs
  · exact normSq0S_nonneg g x 4 _
  · exact le_rfl

theorem hess4NormSq_eq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hess4NormSq g f x = normSq0S g x 4
      (covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x) := by
  simp only [hess4NormSq, hf, dite_true]

/-- `|∇³f|²` is smooth for a smooth function `f`. -/
theorem contMDiff_hess3NormSq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (hess3NormSq g f) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set T3 := covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)
  have h := inner0S_contMDiff g T3 T3
  refine h.congr fun y => ?_
  rw [hess3NormSq_eq g hf y]
  rfl

/-- **Kato-type inequality** `|∇|∇³f|²|² ≤ 4 |∇³f|² |∇⁴f|²`. -/
theorem gradNormSq_hess3NormSq_le (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    gradNormSq g (hess3NormSq g f) x ≤ 4 * hess3NormSq g f x * hess4NormSq g f x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set T3 := covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf) with hT3
  have hfun : (fun y => normSq0S g y 3 (T3 y)) = hess3NormSq g f := by
    funext y
    rw [hess3NormSq_eq g hf y]
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (hess3NormSq g f) := contMDiff_hess3NormSq g hf
  have hdu : DuFieldRealizes (fun y => normSq0S g y 3 (T3 y)) (duSec (hess3NormSq g f) hsm) := by
    rw [hfun]
    exact duSec_realizes _ _
  have hreal : TotalNabla0SRealizes 3 (metricCov g) T3 (covStep g 3 T3) := by
    intro X y slots
    rw [covStep_apply]
    exact totalNabla0SFun_apply_section 3 (metricCov g) X T3 y slots
  have h := normSq0S_du_le (metricCov g) g (leviCivitaConnectionOfMetric_isMetricCompatible g)
    T3 (covStep g 3 T3) hreal (duSec (hess3NormSq g f) hsm) hdu x
  have hl : normSq0S g x 1 (duSec (hess3NormSq g f) hsm x) =
      gradNormSq g (hess3NormSq g f) x := by
    rw [duSec_apply]
    exact inner0S_differential1FormFun_eq_gradNormSq g _ x
  rw [hl, ← hess4NormSq_eq g hf x, congrFun hfun x] at h
  exact h

end Defs

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **Joint smoothness of `|∇³u|²`** on a manifold `M` modelled by `I`, for every Ricci flow on
`M` and every solution `u` of the heat equation, at the times regular for both. -/
def ThirdJointSmoothOn (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] : Prop :=
  ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
    ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ), IsHeatOn Du (flowG S) u →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => hess3NormSq (S.base.metric p.1) (u p.1) p.2)
        ((D.regular ∩ Du.regular) ×ˢ univ)

/-- **The evolution inequality of `|∇³u|²` with constant `C`** on a manifold `M` modelled by
`I`: for every Ricci flow on `M`, every solution `u` of the heat equation, every window `[0, T]`
and every time `t` of the window regular for both,
`□ |∇³u|² ≤ -2 |∇⁴u|² + C (|Rm| |∇³u|² + |∇Rm| |∇²u| |∇³u|)` at `(t, x)`. -/
def ThirdEvolutionOn (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (C : ℝ) : Prop :=
  ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
    ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ), IsHeatOn Du (flowG S) u →
      ∀ T t : ℝ, 0 < T → t ∈ Icc 0 T → t ∈ D.regular → t ∈ Du.regular → ∀ x : M,
        parabolicOperatorWithDrift (flowG S) T (fun _ y => (0 : TangentSpace I y))
            (fun s => hess3NormSq (S.base.metric s) (u s)) t x ≤
          -2 * hess4NormSq (S.base.metric t) (u t) x +
            C * (curvDerivNorm 0 (S.base.metric t) x * hess3NormSq (S.base.metric t) (u t) x +
              curvDerivNorm 1 (S.base.metric t) x *
                Real.sqrt (hessNormSq (S.base.metric t) (u t) x) *
                Real.sqrt (hess3NormSq (S.base.metric t) (u t) x))

end Predicates

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- **Cutoff form of the interior third-derivative estimate.** Let `χ` be a parabolic cutoff on
`[0, T]` with error `ε`, `34 ε T ≤ 1/2`. Assume joint smoothness and the evolution inequalities of
`|∇²u|²` and of `|∇³u|²` (constant `C`) on the window. If, where `χ > 0`, `|∇²u|² ≤ K²`,
`4 |Rm| ≤ a` and `C (|Rm| |∇³u|² + |∇Rm| |∇²u| |∇³u|) ≤ a |∇³u|² + σ |∇²u|²`, with `σ ≥ 0` and
`T σ ≤ γ`, then `t χ² e^{-a t} |∇³u|² ≤ K² + 9 ε K² t + γ K² t` on `[0, T] × M`. -/
theorem heat_hess3NormSq_cutoff_le {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {T ε K a C σ γ : ℝ} (cut : ParabolicCutoff (flowG S) T ε) (hT : 0 < T)
    (hreg : Icc 0 T ⊆ D.regular) {Du : RealTimeInterval} {u : ℝ → M → ℝ}
    (hu : IsHeatOn Du (flowG S) u) (hDu : Icc 0 T ⊆ Du.regular) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hσ : 0 ≤ σ) (hTσ : T * σ ≤ γ) (hsmall : 34 * ε * T ≤ 1 / 2)
    (hjoint₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => hessNormSq (S.base.metric p.1) (u p.1) p.2)
      ((D.regular ∩ Du.regular) ×ˢ univ))
    (hjoint₃ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => hess3NormSq (S.base.metric p.1) (u p.1) p.2)
      ((D.regular ∩ Du.regular) ×ˢ univ))
    (hevol₂ : ∀ t ∈ Icc 0 T, ∀ x,
      parabolicOperatorWithDrift (flowG S) T (fun _ y => (0 : TangentSpace I y))
          (fun s => hessNormSq (S.base.metric s) (u s)) t x ≤
        -2 * hess3NormSq (S.base.metric t) (u t) x +
          4 * curvDerivNorm 0 (S.base.metric t) x * hessNormSq (S.base.metric t) (u t) x)
    (hevol₃ : ∀ t ∈ Icc 0 T, ∀ x,
      parabolicOperatorWithDrift (flowG S) T (fun _ y => (0 : TangentSpace I y))
          (fun s => hess3NormSq (S.base.metric s) (u s)) t x ≤
        -2 * hess4NormSq (S.base.metric t) (u t) x +
          C * (curvDerivNorm 0 (S.base.metric t) x * hess3NormSq (S.base.metric t) (u t) x +
            curvDerivNorm 1 (S.base.metric t) x *
              Real.sqrt (hessNormSq (S.base.metric t) (u t) x) *
              Real.sqrt (hess3NormSq (S.base.metric t) (u t) x)))
    (hHK : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x →
      hessNormSq (S.base.metric t) (u t) x ≤ K ^ 2)
    (hRm : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x →
      4 * curvDerivNorm 0 (S.base.metric t) x ≤ a)
    (hreact : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x →
      C * (curvDerivNorm 0 (S.base.metric t) x * hess3NormSq (S.base.metric t) (u t) x +
          curvDerivNorm 1 (S.base.metric t) x *
            Real.sqrt (hessNormSq (S.base.metric t) (u t) x) *
            Real.sqrt (hess3NormSq (S.base.metric t) (u t) x)) ≤
        a * hess3NormSq (S.base.metric t) (u t) x + σ * hessNormSq (S.base.metric t) (u t) x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      t * cut.chi t x ^ 2 * (Real.exp (-(a * t)) * hess3NormSq (S.base.metric t) (u t) x) ≤
        K ^ 2 + 9 * ε * K ^ 2 * t + γ * K ^ 2 * t := by
  set w : ℝ → ℝ := fun s => Real.exp (-(a * s)) with hwdef
  have hw0 (s : ℝ) : 0 < w s := Real.exp_pos _
  have hw1 (s : ℝ) (hs : 0 ≤ s) : w s ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hwsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1) := by
    have hc : ContDiff ℝ ∞ w := by
      rw [hwdef]; fun_prop
    exact hc.contMDiff.comp contMDiff_fst
  have hwd (t : ℝ) (ht : t ∈ Icc 0 T) : derivWithin w (Icc 0 T) t = -a * w t :=
    (hasDerivAt_exp_neg_mul a t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t ht)
  have hwdiff (t : ℝ) : DifferentiableWithinAt ℝ w (Icc 0 T) t :=
    (hasDerivAt_exp_neg_mul a t).differentiableAt.differentiableWithinAt
  have hwin : Icc 0 T ⊆ D.regular ∩ Du.regular := fun s hs => ⟨hreg hs, hDu hs⟩
  have hU : IsOpen (D.regular ∩ Du.regular) := D.regular_isOpen.inter Du.regular_isOpen
  have hslice (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.sliceSmooth t (Du.regular_subset (hDu ht))
  set Hs : ℝ → M → ℝ := fun s => hessNormSq (S.base.metric s) (u s) with hHsdef
  set H3 : ℝ → M → ℝ := fun s => hess3NormSq (S.base.metric s) (u s) with hH3def
  set H4 : ℝ → M → ℝ := fun s => hess4NormSq (S.base.metric s) (u s) with hH4def
  have hjw₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 * Hs p.1 p.2) ((D.regular ∩ Du.regular) ×ˢ univ) :=
    hwsm.contMDiffOn.mul hjoint₂
  have hjw₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 * H3 p.1 p.2) ((D.regular ∩ Du.regular) ×ˢ univ) :=
    hwsm.contMDiffOn.mul hjoint₃
  have hHss (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Hs t) :=
    contMDiff_hessNormSq _ (hslice t ht)
  have hH3s (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (H3 t) :=
    contMDiff_hess3NormSq _ (hslice t ht)
  have hHs0 (t : ℝ) (x : M) : 0 ≤ Hs t x := hessNormSq_nonneg _ _ x
  have hH30 (t : ℝ) (x : M) : 0 ≤ H3 t x := hess3NormSq_nonneg _ _ x
  have hH40 (t : ℝ) (x : M) : 0 ≤ H4 t x := hess4NormSq_nonneg _ _ x
  have h := bernstein_first_order_estimate_of_support_src cut
    (fun s y => w s * Hs s y) (fun s y => w s * H3 s y) (fun s y => w s * H4 s y)
    0 K (T * K) σ γ le_rfl hK (mul_nonneg hT.le hK) le_rfl hsmall hσ hTσ
    (fun t _ x => mul_nonneg (hw0 t).le (hHs0 t x))
    (fun t _ x => mul_nonneg (hw0 t).le (hH30 t x))
    (fun t _ x => mul_nonneg (hw0 t).le (hH40 t x))
    (fun t ht x hx => (mul_le_of_le_one_left (hHs0 t x) (hw1 t ht.1)).trans (hHK t ht x hx))
    (hjw₀.continuousOn.mono (prod_mono hwin (subset_univ _)))
    (hjw₁.continuousOn.mono (prod_mono hwin (subset_univ _)))
    (fun t ht _ x => (differentiableAt_time_of_contMDiffOn
      (F := fun s y => w s * Hs s y) hU hjw₀ (hwin ht) x).differentiableWithinAt)
    (fun t ht _ x => (differentiableAt_time_of_contMDiffOn
      (F := fun s y => w s * H3 s y) hU hjw₁ (hwin ht) x).differentiableWithinAt)
    (fun t ht _ x => (contMDiff_const.mul (hHss t ht)).mdifferentiableAt (by simp))
    (fun t ht _ x => (contMDiff_const.mul (hH3s t ht)).mdifferentiableAt (by simp))
    (fun t ht _ x => gradientFun_mdiffAt _ (contMDiff_const.mul (hHss t ht)) x)
    (fun t ht _ x => gradientFun_mdiffAt _ (contMDiff_const.mul (hH3s t ht)) x)
    (fun t ht _ x hx => by
      rw [parabolic_time_mul_nhds T _ w Hs t x (hwdiff t)
        (differentiableAt_time_of_contMDiffOn (F := Hs) hU hjoint₂ (hwin ht) x
          ).differentiableWithinAt
        (Eventually.of_forall fun y => (hHss t ht).mdifferentiableAt (by simp))
        (gradientFun_mdiffAt _ (hHss t ht) x), hwd t ht]
      have he := mul_le_mul_of_nonneg_left (hevol₂ t ht x) (hw0 t).le
      have hr := mul_le_mul_of_nonneg_right (hRm t ht x hx)
        (mul_nonneg (hw0 t).le (hHs0 t x))
      simp only [zero_mul, add_zero]
      nlinarith)
    (fun t ht _ x hx => by
      rw [parabolic_time_mul_nhds T _ w H3 t x (hwdiff t)
        (differentiableAt_time_of_contMDiffOn (F := H3) hU hjoint₃ (hwin ht) x
          ).differentiableWithinAt
        (Eventually.of_forall fun y => (hH3s t ht).mdifferentiableAt (by simp))
        (gradientFun_mdiffAt _ (hH3s t ht) x), hwd t ht]
      have he := mul_le_mul_of_nonneg_left (hevol₃ t ht x) (hw0 t).le
      have hr := mul_le_mul_of_nonneg_left (hreact t ht x hx) (hw0 t).le
      simp only [mul_zero, zero_mul, zero_add]
      nlinarith)
    (fun t ht _ x => by
      change gradNormSq (S.base.metric t) (fun y => w t * Hs t y) x ≤ _
      rw [gradNormSq_const_mul _ _ ((hHss t ht).mdifferentiableAt (by simp))]
      have hk := gradNormSq_hessNormSq_le (S.base.metric t) (hslice t ht) x
      have := mul_le_mul_of_nonneg_left hk (sq_nonneg (w t))
      change w t ^ 2 * gradNormSq (S.base.metric t) (Hs t) x ≤ _
      nlinarith)
    (fun t ht _ x => by
      change gradNormSq (S.base.metric t) (fun y => w t * H3 t y) x ≤ _
      rw [gradNormSq_const_mul _ _ ((hH3s t ht).mdifferentiableAt (by simp))]
      have hk := gradNormSq_hess3NormSq_le (S.base.metric t) (hslice t ht) x
      have := mul_le_mul_of_nonneg_left hk (sq_nonneg (w t))
      change w t ^ 2 * gradNormSq (S.base.metric t) (H3 t) x ≤ _
      nlinarith)
  intro t ht x
  have h' := h t ht x
  simp only [mul_zero, zero_mul, add_zero, mul_one, one_mul] at h'
  exact h'

end Cutoff

end Bamler.StdParabolic
