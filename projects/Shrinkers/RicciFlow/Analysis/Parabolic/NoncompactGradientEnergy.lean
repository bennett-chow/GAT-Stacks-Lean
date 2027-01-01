/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactAdjointBochnerIntegral
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegrability
import RicciFlow.Geometry.Operator.Hessian.CutoffGradientEnergy
import RicciFlow.MeasureTheory.Integral.CutoffDissipation
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeCompactTests
import RicciFlow.Geometry.Operator.HeatBochner
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-! # Noncompact Ricci-flow energy balance from actual square cutoffs -/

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

omit [SigmaCompactSpace M] in
private theorem boundary_error_le
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (χ : M → ℝ) (x : M) (n : ℕ) {C D ε k : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hk : 0 ≤ k) (hχ : 0 ≤ χ x)
    (hgrad : normGradSqFun g χ x ≤ C / ((n : ℝ) + 1) ^ 2 * χ x)
    (hlap : |laplacian (LeviCivita g) g χ x| ≤ D / ((n : ℝ) + 1) ^ 2) :
    |(-normGradSqFun g u x * laplacian (LeviCivita g) g χ x -
        2 * g.inner x (gradientFun g χ x) (gradientFun g (normGradSqFun g u) x)) * k| ≤
      ε * (χ x * (normSq0S g x 2 (hessTensorAt g u x) * k)) +
        ((4 * C) / ((n : ℝ) + 1) ^ 2 / ε + D / ((n : ℝ) + 1) ^ 2) *
          (normGradSqFun g u x * k) := by
  have hcross := abs_cutoff_gradient_energy_cross_le g hu χ x
    (δ := C / ((n : ℝ) + 1) ^ 2) (ε := ε)
    (div_nonneg hC (sq_nonneg _)) hε hχ hgrad
  have hgrad0 := normGradSqFun_nonneg g u x
  have hbd : |(-normGradSqFun g u x) * laplacian (LeviCivita g) g χ x| ≤
      normGradSqFun g u x * (D / ((n : ℝ) + 1) ^ 2) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hgrad0]
    exact mul_le_mul_of_nonneg_left hlap hgrad0
  rw [abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ (|(-normGradSqFun g u x) * laplacian (LeviCivita g) g χ x| +
        |2 * g.inner x (gradientFun g χ x) (gradientFun g (normGradSqFun g u) x)|) * k :=
      mul_le_mul_of_nonneg_right (abs_sub _ _) hk
    _ ≤ (normGradSqFun g u x * (D / ((n : ℝ) + 1) ^ 2) +
        (ε * χ x * normSq0S g x 2 (hessTensorAt g u x) +
          (4 * (C / ((n : ℝ) + 1) ^ 2) / ε) * normGradSqFun g u x)) * k :=
      mul_le_mul_of_nonneg_right (add_le_add hbd hcross) hk
    _ = _ := by ring

private theorem cutoff_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Q : α → ℝ} (hQ : Integrable Q μ) {χ : ℕ → α → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (χ n) μ)
    (hχ : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, χ n x * Q x ∂μ) atTop (𝓝 (∫ x, Q x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖Q x‖)
  · intro n
    exact (hm n).mul hQ.aestronglyMeasurable
  · exact hQ.norm
  · intro n
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχ n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ n x).2
  · filter_upwards with x
    simpa only [one_mul] using (hlim x).mul_const (Q x)

/-- Uniformly bounded finite slice gradient energies and an actual smooth
square-cutoff exhaustion imply spacetime Hessian integrability and the exact
global gradient-energy balance. Hessian integrability is derived by absorption
and Fatou before removing the cutoff errors. The adjoint density need not
be a probability density, and the heat solution need not lie in L2. -/
theorem integrable_hessian_and_gradient_energy_balance_of_cutoffs
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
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
      (∫ x, normGradSqFun (g t) (u t) x * k t x ∂riemannianMeasureFamily g t) ≤ L) :
    let H := fun p : ℝ × M =>
      normSq0S (g p.1) p.2 2 (hessTensorAt (g p.1) (u p.1) p.2) * k p.1 p.2
    let μ := riemannianSpacetimeMeasure q g a b
    Integrable H μ ∧
      (∫ x, normGradSqFun (g b) (u b) x * k b x ∂riemannianMeasureFamily g b) +
        2 * (∫ p, H p ∂μ) =
      ∫ x, normGradSqFun (g a) (u a) x * k a x ∂riemannianMeasureFamily g a := by
  intro H μ
  let Q (p : ℝ × M) := normGradSqFun (g p.1) (u p.1) p.2 * k p.1 p.2
  let R (n : ℕ) (p : ℝ × M) :=
    (-normGradSqFun (g p.1) (u p.1) p.2 *
        laplacian (LeviCivita (g p.1)) (g p.1) (χ n) p.2 -
      2 * (g p.1).inner p.2 (gradientFun (g p.1) (χ n) p.2)
        (gradientFun (g p.1) (normGradSqFun (g p.1) (u p.1)) p.2)) * k p.1 p.2
  have hQ0 (t : ℝ) (ht : t ∈ U) (x : M) : 0 ≤ Q (t, x) :=
    mul_nonneg (normGradSqFun_nonneg (g t) (u t) x) (hk0 t ht x)
  have hcoeff := chartGramMatrix_joint_contMDiffOn g U hg
  have hG := gradSq_joint g hU hcoeff u hu
  have hQi : Integrable Q μ :=
    integrable_riemannianSpacetimeMeasure_of_bounded_nonneg_slice_integrals q g hU hg hKU
      ((hG.mul hk).continuousOn.mono (Set.prod_mono hKU Subset.rfl))
      (fun t ht => hQ0 t (hKU ht)) hEi hEL
  have hslab : ∀ᵐ p ∂μ, p.1 ∈ Icc a b := ae_mem_riemannianSpacetimeMeasure q g a b
  have hH0 : ∀ᵐ p ∂μ, 0 ≤ H p := by
    filter_upwards [hslab] with p hp
    exact mul_nonneg (normSq0S_nonneg (g p.1) p.2 2 (hessTensorAt (g p.1) (u p.1) p.2))
      (hk0 p.1 (hKU hp) p.2)
  have hQa : ∀ᵐ p ∂μ, 0 ≤ Q p := hslab.mono (fun p hp => hQ0 p.1 (hKU hp) p.2)
  have hlocal (n : ℕ) := adjoint_heat_cutoff_gradient_energy_balance q g hU hg k u hk hu
    hheat hforward hgdot (hχ n).1 (hχ n).2 hab hKU
  have hHi (n : ℕ) : Integrable (fun p => χ n p.2 * H p) μ := by
    simpa only [H, mul_assoc] using (hlocal n).1
  have hRi (n : ℕ) : Integrable (R n) μ := (hlocal n).2.1
  have herror (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᵐ p ∂μ,
      |R n p| ≤ ε * (χ n p.2 * H p) +
        ((4 * C) / ((n : ℝ) + 1) ^ 2 / ε + D / ((n : ℝ) + 1) ^ 2) * Q p := by
    filter_upwards [hslab] with p hp
    have hus : ContMDiff I 𝓘(ℝ) ∞ (u p.1) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨hKU hp, mem_univ x⟩)
    exact boundary_error_le (g p.1) hus (χ n) p.2 n hC hε (hk0 p.1 (hKU hp) p.2)
      (hχ01 n p.2).1 (hχgrad n p.1 hp p.2) (hχlap n p.1 hp p.2)
  have hendpoint (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun n => ∫ x, χ n x * Q (t, x) ∂riemannianMeasureFamily g t) atTop
        (𝓝 (∫ x, Q (t, x) ∂riemannianMeasureFamily g t)) := by
    exact cutoff_limit (hEi t ht) (fun n => (hχ n).1.continuous.aestronglyMeasurable)
      hχ01 hχlim
  apply integrable_dissipation_and_balance_of_cutoff_errors (μ := μ) (H := H) (q := Q)
    (r := R) hH0 hQa hQi
    (C := 4 * C) (by positivity) hD (χ := fun n p => χ n p.2)
    (fun n => Eventually.of_forall (fun p => hχ01 n p.2))
    (Eventually.of_forall (fun p => hχlim p.2)) hHi hRi herror
    (hendpoint a ⟨le_rfl, hab⟩) (hendpoint b ⟨hab, le_rfl⟩)
  intro n
  simpa only [Q, H, mul_assoc] using (hlocal n).2.2
end DifferentialGeometry.Analysis.Parabolic
