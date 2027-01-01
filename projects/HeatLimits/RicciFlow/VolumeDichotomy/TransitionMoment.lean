/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.GaussianMoment
import RicciFlow.VolumeDichotomy.Proposed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The large-scalar transition error

Source: `VolumeDichotomy02.tex`, §3, the transition following `scalar-cut`.
The proof derives the power saving from subcritical scalar sublevel moments.
It splits at `f = T^(1-p/3)` with `ε=p/48`; this avoids assuming any Gaussian
moment with an exponent below one. Integrability is retained explicitly.
-/
noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Measure
variable {X : Type*} [MeasurableSpace X]

/-- Subcritical scalar moments imply a power saving on the actual transition
region `sqrt(1+f) ≤ S`. No transition integral estimate is a premise. -/
theorem gaussian_transition_moment_of_sublevel_moment
    (μ : Measure X) (f S : X → ℝ) (hf : Measurable f) (hSmeas : Measurable S)
    (hf0 : ∀ x, 0 ≤ f x) {m : ℝ} (hm : 0 < m) (hlower : ∀ x, m ≤ S x)
    (hmoment : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun x => S x ^ (2 - ε)) {x | f x ≤ t} μ ∧
      (∫ x in {x | f x ≤ t}, S x ^ (2 - ε) ∂μ) ≤ C * (1 + t) ^ (1 + ε))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T →
      IntegrableOn (fun x => S x ^ (2 - p) * gaussianWeight f T x)
        {x | Real.sqrt (1 + f x) ≤ S x} μ ∧
      (∫ x in {x | Real.sqrt (1 + f x) ≤ S x},
        S x ^ (2 - p) * gaussianWeight f T x ∂μ) ≤ K * T ^ (1 - p / 4) := by
  let ε := p / 48
  let a := 1 - p / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by dsimp [ε]; linarith
  have hep : ε < p := by dsimp [ε]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hSpos (x : X) : 0 < S x := hm.trans_le (hlower x)
  obtain ⟨C, hC, hsub⟩ := hmoment ε hε hε1
  obtain ⟨D, hD, hgauss⟩ := gaussian_moment_of_sublevel_moment μ f
    (fun x => S x ^ (2 - ε)) hf hf0
    (fun x => Real.rpow_nonneg (hSpos x).le _) hε hε1 hC hsub
  refine ⟨C * 2 ^ (1 + ε) + D, add_pos (mul_pos hC (by positivity)) hD, ?_⟩
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hT0 : 0 ≤ T := hTpos.le
  let R := {x | Real.sqrt (1 + f x) ≤ S x}
  let L := {x | f x ≤ T ^ a}
  let q := fun x => S x ^ (2 - ε)
  let w := gaussianWeight f T
  let u := fun x => S x ^ (2 - p) * w x
  have hRm : MeasurableSet R := measurableSet_le
    ((Real.continuous_sqrt.measurable).comp (measurable_const.add hf)) hSmeas
  have hLm : MeasurableSet L := measurableSet_le hf measurable_const
  have hq0 (x : X) : 0 ≤ q x := Real.rpow_nonneg (hSpos x).le _
  have hw0 (x : X) : 0 ≤ w x := (Real.exp_pos _).le
  have hw1 (x : X) : w x ≤ 1 := by
    change Real.exp (-f x / T) ≤ 1
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf0 x)) hT0)
  have hfactor (x : X) : S x ^ (2 - p) = S x ^ (ε - p) * q x := by
    dsimp [q]
    rw [← Real.rpow_add (hSpos x)]
    congr 1
    ring
  have hdom (x : X) : u x ≤ m ^ (ε - p) * (q x * w x) := by
    dsimp only [u]
    rw [hfactor]
    have hb := Real.rpow_le_rpow_of_nonpos hm (hlower x) (by linarith : ε - p ≤ 0)
    nlinarith [mul_nonneg (hq0 x) (hw0 x)]
  have hwmeas : Measurable w := Real.measurable_exp.comp (hf.neg.div_const T)
  have hqi := (hgauss T hT).1
  have hui : Integrable u μ := by
    apply (hqi.const_mul (m ^ (ε - p))).mono_nonneg
    · exact (((Real.continuous_rpow_const (by linarith : 0 ≤ 2 - p)).measurable.comp
        hSmeas).mul hwmeas).aestronglyMeasurable
    · exact ae_of_all _ (fun x => mul_nonneg (Real.rpow_nonneg (hSpos x).le _) (hw0 x))
    · exact ae_of_all _ hdom
  have hlowint : Integrable (L.indicator q) μ :=
    ((hsub (T ^ a) (Real.rpow_nonneg hT0 _)).1).integrable_indicator hLm
  have hmajor (x : X) : R.indicator u x ≤
      L.indicator q x + T ^ (a * (ε - p) / 2) * (q x * w x) := by
    by_cases hx : x ∈ R
    · rw [indicator_of_mem hx]
      by_cases hL : x ∈ L
      · rw [indicator_of_mem hL]
        have hroot : 1 ≤ Real.sqrt (1 + f x) := by
          have hs := Real.sq_sqrt (show 0 ≤ 1 + f x by linarith [hf0 x])
          have hr := Real.sqrt_nonneg (1 + f x)
          nlinarith [hf0 x]
        have hS1 : 1 ≤ S x := hroot.trans hx
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by linarith : ε - p ≤ 0)
        have huq : u x ≤ q x := by
          dsimp only [u]
          rw [hfactor]
          calc
            S x ^ (ε - p) * q x * w x ≤ 1 * q x * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpow (hq0 x)) (hw1 x)
                (hw0 x) (by simpa using hq0 x)
            _ = q x := by ring
        exact huq.trans (le_add_of_nonneg_right
          (mul_nonneg (Real.rpow_nonneg hT0 _) (mul_nonneg (hq0 x) (hw0 x))))
      · rw [indicator_of_notMem hL, zero_add]
        have hcut : T ^ a < f x := lt_of_not_ge hL
        have hscale : T ^ (a / 2) ≤ S x := by
          calc
            T ^ (a / 2) = Real.sqrt (T ^ a) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0]
              congr 1
              ring
            _ ≤ Real.sqrt (1 + f x) := Real.sqrt_le_sqrt (by linarith)
            _ ≤ S x := hx
        have hb := Real.rpow_le_rpow_of_nonpos
          (Real.rpow_pos_of_pos hTpos (a / 2)) hscale (by linarith : ε - p ≤ 0)
        have hpow : (T ^ (a / 2)) ^ (ε - p) = T ^ (a * (ε - p) / 2) := by
          rw [← Real.rpow_mul hT0]
          congr 1
          ring
        rw [hpow] at hb
        dsimp only [u]
        rw [hfactor]
        nlinarith [mul_nonneg (hq0 x) (hw0 x)]
    · rw [indicator_of_notMem hx]
      apply add_nonneg
      · exact indicator_nonneg (fun y _ => hq0 y) x
      · exact mul_nonneg (Real.rpow_nonneg hT0 _) (mul_nonneg (hq0 x) (hw0 x))
  have hfirst : (∫ x in R, u x ∂μ) ≤
      (∫ x in L, q x ∂μ) + T ^ (a * (ε - p) / 2) * (∫ x, q x * w x ∂μ) := by
    rw [← integral_indicator hRm, ← integral_indicator hLm, ← integral_const_mul,
      ← integral_add hlowint (hqi.const_mul _)]
    exact integral_mono (hui.indicator hRm) (hlowint.add (hqi.const_mul _)) hmajor
  have hlow : (1 + T ^ a) ^ (1 + ε) ≤ 2 ^ (1 + ε) * T ^ (1 - p / 4) := by
    have hTa : 1 ≤ T ^ a := Real.one_le_rpow hT ha.le
    calc
      _ ≤ (2 * T ^ a) ^ (1 + ε) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = 2 ^ (1 + ε) * T ^ (a * (1 + ε)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hT0 _), ← Real.rpow_mul hT0]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT (by dsimp [a, ε]; nlinarith [sq_nonneg p]))
        (by positivity)
  have hhigh : T ^ (a * (ε - p) / 2) * T ^ (1 + ε) ≤ T ^ (1 - p / 4) := by
    rw [← Real.rpow_add hTpos]
    apply Real.rpow_le_rpow_of_exponent_le hT
    dsimp [a, ε]
    nlinarith [mul_pos hp (sub_pos.mpr hp1)]
  refine ⟨hui.integrableOn, ?_⟩
  calc
    (∫ x in R, u x ∂μ) ≤ _ := hfirst
    _ ≤ C * (1 + T ^ a) ^ (1 + ε) +
        T ^ (a * (ε - p) / 2) * (D * T ^ (1 + ε)) := by
      exact add_le_add (hsub _ (Real.rpow_nonneg hT0 _)).2
        (mul_le_mul_of_nonneg_left (hgauss T hT).2 (by positivity))
    _ ≤ C * (2 ^ (1 + ε) * T ^ (1 - p / 4)) + D * T ^ (1 - p / 4) := by
      have h₁ := mul_le_mul_of_nonneg_left hlow hC.le
      have h₂ := mul_le_mul_of_nonneg_left hhigh hD.le
      nlinarith
    _ = (C * 2 ^ (1 + ε) + D) * T ^ (1 - p / 4) := by ring

end Measure

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- The manuscript's transition error estimate from the actual Li–Wang
sublevel moments and a uniform positive scalar lower bound. -/
theorem transition_moment_of_liWangMoment
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ x, m ≤ metricScalarAt g x)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T →
      IntegrableOn (fun x => metricScalarAt g x ^ (2 - p) * gaussianWeight (f : M → ℝ) T x)
        {x | Real.sqrt (1 + f x) ≤ metricScalarAt g x} (riemannianVolumeMeasure I M g) ∧
      (∫ x in {x | Real.sqrt (1 + f x) ≤ metricScalarAt g x},
        metricScalarAt g x ^ (2 - p) * gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure I M g) ≤ K * T ^ (1 - p / 4) := by
  apply gaussian_transition_moment_of_sublevel_moment _ _ _ f.contMDiff.continuous.measurable
    (metricScalar_smooth g).continuous.measurable _ hm hlower hLW hp hp1
  intro x
  have hS : 0 ≤ metricScalarAt g x := (hm.trans_le (hlower x)).le
  have heq := hn.2.2 x
  have hgrad := normGradSqFun_nonneg g (f : M → ℝ) x
  linarith

end Geometry
end RicciFlow.VolumeDichotomy
