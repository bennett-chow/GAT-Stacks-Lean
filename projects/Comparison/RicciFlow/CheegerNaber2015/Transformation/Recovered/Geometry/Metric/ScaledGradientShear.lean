/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientShear
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination

/-! The actual positive-scale scalar correction has the expected gradient and stays harmonic. -/
noncomputable section
open Bundle Manifold Set Filter Finset
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Scaling the actual scalar shear gives exactly the scaled corrected original
gradient. Only differentiability at the evaluation point is needed. -/
theorem gradFun_scaled_sub_sum_coordinates
    (g : SmoothRiemannianMetric I M) {n : ℕ} (u : Fin n → M → ℝ)
    (f : M → ℝ) (c : Fin n → ℝ) (s : ℝ) {x : M}
    (hu : ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    gradFun g (fun y => s * (f y - ∑ a, c a * u a y)) x =
      s • (gradFun g f x - ∑ a, c a • gradFun g (u a) x) := by
  have hsum : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ∑ a, c a * u a y) x := by
    have he : (fun y => ∑ a, c a * u a y) = ∑ a, c a • u a := by
      funext y
      simp
    rw [he]
    exact MDifferentiableAt.sum (t := Finset.univ) fun a _ => (hu a).const_smul (c a)
  have hs := Geometry.Connection.gradFun_const_smul g s (hf.sub hsum)
  change gradFun g (fun y => s * (f y - ∑ a, c a * u a y)) x = _ at hs
  rw [hs]
  change s • gradFun g (fun y => f y - ∑ a, c a * u a y) x = _
  rw [gradFun_sub_sum_coordinates g u f c hu hf]

/-- The same actual scaled scalar shear remains smooth and harmonic on the
original open set. No regularity or harmonicity outside that set is required. -/
theorem contMDiffOn_harmonic_scaled_sub_sum_coordinates
    (g : SmoothRiemannianMetric I M) {n : ℕ} (u : Fin n → M → ℝ)
    (f : M → ℝ) (c : Fin n → ℝ) (s : ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hhu : ∀ a x, x ∈ U → laplacian (LeviCivita g) g (u a) x = 0)
    (hhf : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => s * (f y - ∑ a, c a * u a y)) U ∧
      ∀ x ∈ U, laplacian (LeviCivita g) g
        (fun y => s * (f y - ∑ a, c a * u a y)) x = 0 := by
  let fs : Fin (n + 1) → M → ℝ := Fin.cons f u
  let cs : Fin (n + 1) → ℝ := Fin.cons s (fun a => -s * c a)
  have hfs (a : Fin (n + 1)) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fs a) U := by
    refine Fin.cases hf (fun b => hu b) a
  have hhs (a : Fin (n + 1)) (x : M) (hx : x ∈ U) :
      laplacian (LeviCivita g) g (fs a) x = 0 := by
    refine Fin.cases (hhf x hx) (fun b => hhu b x hx) a
  have hh := contMDiffOn_harmonic_combination g fs hU hfs hhs cs
  have he : (fun y => ∑ a, cs a * fs a y) =
      (fun y => s * (f y - ∑ a, c a * u a y)) := by
    funext y
    simp only [Fin.sum_univ_succ, cs, fs, Fin.cons_zero, Fin.cons_succ]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  rwa [he] at hh
end DifferentialGeometry
