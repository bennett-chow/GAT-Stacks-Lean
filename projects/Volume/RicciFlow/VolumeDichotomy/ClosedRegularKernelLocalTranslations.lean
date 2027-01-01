/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularKernelSimultaneousTranslation
import RicciFlow.VolumeDichotomy.ClosedSignedChartFixedHeight

/-! # Regular trajectories realizing simultaneous invariance of the physical kernel -/
noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Operator Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Every pair of regular chart points with a common signed heat direction
admits synchronized local translations. Both heights increase by the same
parameter and the actual two-time heat kernel keeps its original value. -/
theorem closedRegularChart_exists_local_kernel_translations
    (C : F.ChartCylinder) (B : F.RegularChart) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : C.chart.times) (hs : (s : ℝ) ∈ Icc C.τ₀ C.τ₁) (hs' : (s : ℝ) ∈ interior C.chart.times)
    (d : B.times) (hd : C.τ₂ < d) (W : Opens C.chart.Carrier) (V : Opens B.Carrier)
    (hW : (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source)
    {r : ℝ} (hr : r < C.radius)
    (hball : ∀ y : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center y.val) ∈ closedBall C.ballCenter r)
    (u : C.chart.Carrier → ℝ) (v : B.Carrier → ℝ)
    (hu : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ (u ∘ (Subtype.val : W → _)))
    (hv : ContMDiff (𝓡 B.dim) 𝓘(ℝ) ∞ (v ∘ (Subtype.val : V → _)))
    (H : RegularChartSignedHeatCommutation C.chart B s.property d.property W V u v) :
    let m := (C.chart.metric s).restrictOpen W
    let g := (B.metric d).restrictOpen V
    let f := u ∘ (Subtype.val : W → _)
    let k := v ∘ (Subtype.val : V → _)
    (∀ z, hessTensorAt m f z = 0) → (∀ z, normGradSqFun m f z = 1) →
    (∀ z, normGradSqFun g k z = 1) → ∀ x : W, ∀ y : V,
      ∃ (η : ℝ → W) (γ : ℝ → V) (a b : ℝ), 0 ∈ Ioo a b ∧ η 0 = x ∧ γ 0 = y ∧
        IsMIntegralCurveOn η (gradientFun m f) (Ioo a b) ∧
        IsMIntegralCurveOn γ (gradientFun g k) (Ioo a b) ∧
        ∀ q ∈ Ioo a b, f (η q) = f x + q ∧ k (γ q) = k y + q ∧
          F.regularPartHeatKernel (B.toSpaceTime ((γ q).val, d))
              (C.chart.toSpaceTime ((η q).val, s)) =
            F.regularPartHeatKernel (B.toSpaceTime (y.val, d))
              (C.chart.toSpaceTime (x.val, s)) := by
  intro m g f k hess h₁ h₂ x y
  obtain ⟨η, a, b, h0, hx, hη, tf⟩ := closedLine_exists_local_signed_translation m hu h₁ x
  obtain ⟨γ, c, e, h0', hy, hγ, tk⟩ := closedLine_exists_local_signed_translation g hv h₂ y
  let J := Ioo (max a c) (min b e)
  have zero : (0 : ℝ) ∈ J := ⟨max_lt h0.1 h0'.1, lt_min h0.2 h0'.2⟩
  have left : J ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have right : J ⊆ Ioo c e := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  refine ⟨η, γ, max a c, min b e, zero, hx, hy, hη.mono left, hγ.mono right, ?_⟩
  have harm (z : W) : laplacian (LeviCivita m) m f z = 0 := by
    have trace := lap_eq_hess_on m isOpen_univ hu.contMDiffOn (mem_univ z)
    change laplacian (LeviCivita m) m f z = _ at trace
    rw [hess z] at trace
    have ht := metricTracePair0SAt_smul m (x := z) 0 (hessTensorAt m f z)
    simp only [zero_smul, zero_mul] at ht
    exact trace.trans ht
  intro q hq
  refine ⟨tf q (left hq), tk q (right hq), ?_⟩
  have eqn := closedRegularChart_kernel_constant_under_simultaneous_translation C B hI hIl s hs hs'
    d hd W V hW hr hball u v hu H harm η γ isOpen_Ioo isPreconnected_Ioo (hη.mono left)
    (hγ.mono right) q hq 0 zero
  simpa only [hx, hy] using eqn

end RicciFlow.VolumeDichotomy
