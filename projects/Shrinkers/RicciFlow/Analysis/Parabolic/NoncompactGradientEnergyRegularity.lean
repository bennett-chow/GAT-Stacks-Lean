/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.NoncompactGradientEnergy
import RicciFlow.Analysis.Calculus.IntegralBalance

/-! # Local absolute continuity of noncompact Ricci-flow gradient energy -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The global cutoff balance implies local absolute continuity of the actual
gradient energy and the actual Hessian-energy derivative almost everywhere.
There is no assumed trace at a missing endpoint of the time domain. -/
theorem gradient_energy_absoluteContinuity_and_ae_derivative_of_cutoffs
    (g : ℝ → SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (k u : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry k) (U ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (hheat : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => k r y)
      (-laplacian (LeviCivita (g t)) (g t) (k t) y -
        (1 / 2) * traceTimeDerivMetric I g t y * k t y) t)
    (hforward : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (LeviCivita (g t)) (g t) (u t) y) t)
    (hgdot : ∀ t ∈ U, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * metricRicciAt (g t) x (vec2 X Y)) t)
    (hk0 : ∀ t ∈ U, ∀ x, 0 ≤ k t x)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n))
    (hχ01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hχgrad : ∀ n t, t ∈ U → ∀ x,
      normGradSqFun (g t) (χ n) x ≤ C / ((n : ℝ) + 1) ^ 2 * χ n x)
    (hχlap : ∀ n t, t ∈ U → ∀ x,
      |laplacian (LeviCivita (g t)) (g t) (χ n) x| ≤ D / ((n : ℝ) + 1) ^ 2)
    (hEi : ∀ t ∈ U, Integrable
      (fun x => normGradSqFun (g t) (u t) x * k t x) (riemannianMeasureFamily g t))
    {L : ℝ} (hEL : ∀ t ∈ U,
      (∫ x, normGradSqFun (g t) (u t) x * k t x ∂riemannianMeasureFamily g t) ≤ L) :
    let E := fun t => ∫ x, normGradSqFun (g t) (u t) x * k t x ∂riemannianMeasureFamily g t
    let H := fun t => ∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x) * k t x
      ∂riemannianMeasureFamily g t
    (∀ a b, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval E a b) ∧
      ∀ᵐ t, t ∈ U → HasDerivAt E (-2 * H t) t := by
  intro E H
  let F (p : ℝ × M) := normSq0S (g p.1) p.2 2 (hessTensorAt (g p.1) (u p.1) p.2) * k p.1 p.2
  have hbalance (a b : ℝ) (hab : a ≤ b) (hKU : Icc a b ⊆ U) :
      IntegrableOn H (Icc a b) ∧ E b + 2 * (∫ t in Icc a b, H t) = E a := by
    let q := g a
    obtain ⟨hi, he⟩ := integrable_hessian_and_gradient_energy_balance_of_cutoffs q g hU hg k u
      hk hu hheat hforward hgdot hk0 hab hKU χ hχ hχ01 hχlim hC hD
      (fun n t ht => hχgrad n t (hKU ht)) (fun n t ht => hχlap n t (hKU ht))
      (fun t ht => hEi t (hKU ht)) (fun t ht => hEL t (hKU ht))
    have hs := integrable_riemannianSpacetimeMeasure_slices q g hU hg hKU hi
    have hf := integral_riemannianSpacetimeMeasure q g hU hg hKU F hi
    rw [hf] at he
    exact ⟨hs.2, he⟩
  have hint (a b : ℝ) (hab : a ≤ b) (hKU : Icc a b ⊆ U) :
      IntervalIntegrable (fun t => -2 * H t) volume a b ∧
      ∀ t ∈ Icc a b, E t - E a = ∫ s in a..t, -2 * H s := by
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hbalance a b hab hKU).1.const_mul (-2)), ?_⟩
    intro t ht
    have he := (hbalance a t ht.1 (Icc_subset_Icc le_rfl ht.2 |>.trans hKU)).2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
      ← integral_Icc_eq_integral_Ioc]
    linarith only [he]
  constructor
  · intro a b hab hKU
    exact (RicciFlow.Analysis.absolutelyContinuous_and_ae_hasDerivAt_of_integral_balance
      hab (hint a b hab hKU).1 (hint a b hab hKU).2).1
  · apply RicciFlow.Analysis.ae_hasDerivAt_of_locally_integral_balance
    intro t ht
    obtain ⟨a, b, _, habnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds ht)
    have hi := Icc_mem_nhds_iff.mp habnhds
    exact ⟨a, b, hi.1, hi.2, (hint a b (hi.1.trans hi.2).le hsub).1,
      (hint a b (hi.1.trans hi.2).le hsub).2⟩
end DifferentialGeometry.Analysis.Parabolic
