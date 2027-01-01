/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.NoncompactGradientEnergy
import RicciFlow.Geometry.Operator.Gradient.WeightedEnergy
import RicciFlow.Geometry.Operator.Hessian.Linearity

/-! # Conserved gradient pairings with affine caloric functions -/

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

/-- The weighted gradient pairing with a caloric function having zero Hessian
is integrable on every slice and conserved. The two original gradient energies
are finite and uniformly bounded; no L2 bounds on the functions are needed.
The proof polarizes the actual global energy balances for their sum and difference. -/
theorem weighted_gradient_pairing_conserved_of_zero_hessian
    (g : ℝ → SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (k u v : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry k) (U ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (U ×ˢ univ))
    (hheat : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => k r y)
      (-laplacian (LeviCivita (g t)) (g t) (k t) y -
        (1 / 2) * traceTimeDerivMetric I g t y * k t y) t)
    (hforward : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (LeviCivita (g t)) (g t) (u t) y) t)
    (hvforward : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => v r y)
      (laplacian (LeviCivita (g t)) (g t) (v t) y) t)
    (hgdot : ∀ t ∈ U, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * metricRicciAt (g t) x (vec2 X Y)) t)
    (hk0 : ∀ t ∈ U, ∀ x, 0 ≤ k t x)
    {a b : ℝ} (hab : a ≤ b) (hKU : Icc a b ⊆ U)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n))
    (hχ01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hχgrad : ∀ n t, t ∈ Icc a b → ∀ x,
      normGradSqFun (g t) (χ n) x ≤ C / ((n : ℝ) + 1) ^ 2 * χ n x)
    (hχlap : ∀ n t, t ∈ Icc a b → ∀ x,
      |laplacian (LeviCivita (g t)) (g t) (χ n) x| ≤ D / ((n : ℝ) + 1) ^ 2)
    (hEi : ∀ t ∈ Icc a b, Integrable
      (fun x => normGradSqFun (g t) (u t) x * k t x) (riemannianMeasureFamily g t))
    {L : ℝ} (hEL : ∀ t ∈ Icc a b,
      (∫ x, normGradSqFun (g t) (u t) x * k t x ∂riemannianMeasureFamily g t) ≤ L)
    (hVi : ∀ t ∈ Icc a b, Integrable
      (fun x => normGradSqFun (g t) (v t) x * k t x) (riemannianMeasureFamily g t))
    {L_v : ℝ} (hVL : ∀ t ∈ Icc a b,
      (∫ x, normGradSqFun (g t) (v t) x * k t x ∂riemannianMeasureFamily g t) ≤ L_v)
    (hvhess : ∀ t ∈ Icc a b, ∀ x, hessTensorAt (g t) (v t) x = 0) :
    (∀ t ∈ Icc a b, Integrable
      (fun x => (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (v t) x) * k t x)
      (riemannianMeasureFamily g t)) ∧
    (∫ x, (g b).inner x (gradFun (g b) (u b) x) (gradFun (g b) (v b) x) * k b x
      ∂riemannianMeasureFamily g b) =
      ∫ x, (g a).inner x (gradFun (g a) (u a) x) (gradFun (g a) (v a) x) * k a x
        ∂riemannianMeasureFamily g a := by
  let q := g a
  have hus (t : ℝ) (ht : t ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hvs (t : ℝ) (ht : t ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (v t) :=
    hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hks (t : ℝ) (ht : t ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (k t) :=
    hk.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have he (t : ℝ) (ht : t ∈ Icc a b) := integrable_weighted_gradient_add_sub
    (g t) (hus t (hKU ht)) (hvs t (hKU ht))
    (hks t (hKU ht)).continuous.aestronglyMeasurable
    (Eventually.of_forall (hk0 t (hKU ht))) (hEi t ht) (hVi t ht)
  have hp (t : ℝ) (ht : t ∈ Icc a b) := integrable_weighted_gradient_pairing_and_polarization
    (g t) (hus t (hKU ht)) (hvs t (hKU ht))
    (hks t (hKU ht)).continuous.aestronglyMeasurable
    (Eventually.of_forall (hk0 t (hKU ht))) (hEi t ht) (hVi t ht)
  have hplus : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => u r y + v r y)
      (laplacian (LeviCivita (g t)) (g t) (fun x => u t x + v t x) y) t := by
    intro t ht y
    rw [laplacian_add_at _ _
      (Eventually.of_forall ((hus t ht).mdifferentiable (by simp)))
      (Eventually.of_forall ((hvs t ht).mdifferentiable (by simp)))
      (gradientFun_mdiffAt (g t) (hus t ht) y) (gradientFun_mdiffAt (g t) (hvs t ht) y)]
    exact (hforward t ht y).add (hvforward t ht y)
  have hminus : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => u r y - v r y)
      (laplacian (LeviCivita (g t)) (g t) (fun x => u t x - v t x) y) t := by
    intro t ht y
    rw [laplacian_sub _ _ ((hus t ht).mdifferentiable (by simp))
      ((hvs t ht).mdifferentiable (by simp))
      (gradientFun_mdiffAt (g t) (hus t ht) y) (gradientFun_mdiffAt (g t) (hvs t ht) y)]
    exact (hforward t ht y).sub (hvforward t ht y)
  have hLp (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ x, normGradSqFun (g t) (fun y => u t y + v t y) x * k t x
        ∂riemannianMeasureFamily g t) ≤ 2 * L + 2 * L_v := by
    linarith only [(he t ht).2.2.1, hEL t ht, hVL t ht]
  have hLm (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ x, normGradSqFun (g t) (fun y => u t y - v t y) x * k t x
        ∂riemannianMeasureFamily g t) ≤ 2 * L + 2 * L_v := by
    linarith only [(he t ht).2.2.2, hEL t ht, hVL t ht]
  have hbp := (integrable_hessian_and_gradient_energy_balance_of_cutoffs q g hU hg k
    (fun t x => u t x + v t x) hk (hu.add hv) hheat hplus hgdot hk0 hab hKU
    χ hχ hχ01 hχlim hC hD hχgrad hχlap (fun t ht => (he t ht).1) hLp).2
  have hbm := (integrable_hessian_and_gradient_energy_balance_of_cutoffs q g hU hg k
    (fun t x => u t x - v t x) hk (hu.sub hv) hheat hminus hgdot hk0 hab hKU
    χ hχ hχ01 hχlim hC hD hχgrad hχlap (fun t ht => (he t ht).2.1) hLm).2
  have hsame :
      (∫ p, normSq0S (g p.1) p.2 2
        (hessTensorAt (g p.1) (fun y => u p.1 y + v p.1 y) p.2) * k p.1 p.2
        ∂riemannianSpacetimeMeasure q g a b) =
      ∫ p, normSq0S (g p.1) p.2 2
        (hessTensorAt (g p.1) (fun y => u p.1 y - v p.1 y) p.2) * k p.1 p.2
        ∂riemannianSpacetimeMeasure q g a b := by
    apply integral_congr_ae
    filter_upwards [ae_mem_riemannianSpacetimeMeasure q g a b] with p ht
    rw [hessTensorAt_add (g p.1) (hus p.1 (hKU ht)) (hvs p.1 (hKU ht)),
      hessTensorAt_sub (g p.1) (hus p.1 (hKU ht)) (hvs p.1 (hKU ht)),
      hvhess p.1 ht p.2, add_zero, sub_zero]
  refine ⟨fun t ht => (hp t ht).1, ?_⟩
  linarith only [hbp, hbm, hsame, (hp a ⟨le_rfl, hab⟩).2, (hp b ⟨hab, le_rfl⟩).2]
end DifferentialGeometry.Analysis.Parabolic
