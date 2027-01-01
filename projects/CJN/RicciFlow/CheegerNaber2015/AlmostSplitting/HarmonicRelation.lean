/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicGradient
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination

/-!
# Differentiating approximate linear relations of harmonic coordinates

Interior Cheng–Yau estimates turn a uniform error in a linear relation of
three harmonic functions into a uniform error of their actual gradients.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- If three smooth harmonic coordinates satisfy their diagonal-direction
linear relation up to 4ζ on B_{4r}, their gradients satisfy it up to t
on B_r. One ζ works for all geometries with the stated Ricci bound. -/
theorem exists_harmonic_relation_gradient_tolerance (n : ℕ) (hn : 0 < n) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (Eucl n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g) (p : M),
      ricciBoundedBelowOn g (riemannianBallOf g p (4 * r)) (-((n - 1 : ℕ) : ℝ)) →
      ∀ h : Fin 3 → M → ℝ,
      (∀ i, ContMDiffOn (Eucl n) 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf g p (4 * r))) →
      (∀ i x, x ∈ riemannianBallOf g p (4 * r) → laplacian (LeviCivita g) g (h i) x = 0) →
      (∀ x ∈ riemannianBallOf g p (4 * r), |h 0 x + h 1 x - Real.sqrt 2 * h 2 x| ≤ 4 * ζ) →
      ∀ x ∈ riemannianBallOf g p r,
        let e := gradFun g (h 0) x + gradFun g (h 1) x - Real.sqrt 2 • gradFun g (h 2) x
        Real.sqrt (g.inner x e e) ≤ t := by
  have hn' : Module.finrank ℝ (Euc n) = n := by simp
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by omega⟩
  let C := 4 * chengYauEnergyConstant n * (r⁻¹ ^ 2 + 1)
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) (chengYauEnergyConstant_pos hn)) (by positivity)
  let ζ := t / (4 * (Real.sqrt C + 1))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hbud : Real.sqrt C * (4 * ζ) ≤ t := by
    have hh := (div_mul_cancel₀ t (by positivity : 4 * (Real.sqrt C + 1) ≠ 0))
    change ζ * (4 * (Real.sqrt C + 1)) = t at hh
    nlinarith
  refine ⟨ζ, hζ, ?_⟩
  intro M _ _ _ _ _ _ g hg p hRic h hsm hh hlin x hx
  let U := riemannianBallOf g p (4 * r)
  have hopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  let c : Fin 3 → ℝ := ![1, 1, -Real.sqrt 2]
  let f := fun y => ∑ i, c i * h i y
  have hff (y : M) : f y = h 0 y + h 1 y - Real.sqrt 2 * h 2 y := by
    simp [f, c, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]
  obtain ⟨hf, hfh⟩ := contMDiffOn_harmonic_combination g h hopen hsm hh c
  have hq : ricciBoundedBelowOn g U
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by simpa [hn'] using hRic
  have hxK : x ∈ riemannianClosedBallOf g p r :=
    (show riemannianEDistOf g p x < ENNReal.ofReal r from hx).le
  have hgrad := normGradSq_le_chengYau_of_harmonic_bound g hg p (c := 0) hr
    (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 ≤ 4 * ζ) hf (fun y hy => by simpa only [sub_zero, ← hff] using
      (hlin y hy)) hfh hq hxK
  have hxu : x ∈ U := riemannianBallOf_mono g p (by linarith : r ≤ 4 * r) hx
  have hder := gradFun_matrix_rows g (fun (_ : Fin 1) i => c i) h
    (fun i => ((hsm i).contMDiffAt (hopen.mem_nhds hxu)).mdifferentiableAt (by simp)) 0
  have he : gradFun g f x = gradFun g (h 0) x + gradFun g (h 1) x -
      Real.sqrt 2 • gradFun g (h 2) x := by
    simpa [f, c, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using hder
  change Real.sqrt (g.inner x _ _) ≤ t
  rw [← he]
  apply (Real.sqrt_le_iff).mpr ⟨ht.le, ?_⟩
  have hm : normGradSqFun g f x ≤ C * (4 * ζ) ^ 2 := by simpa [hn', C] using hgrad
  have hs := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt C * (4 * ζ)) ht.le).mpr hbud
  rw [mul_pow, Real.sq_sqrt hC.le] at hs
  exact hm.trans hs

end DifferentialGeometry
