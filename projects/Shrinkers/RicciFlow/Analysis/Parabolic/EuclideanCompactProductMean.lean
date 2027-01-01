/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.ConservedGradientPairing
import RicciFlow.Geometry.Operator.EuclideanProductAffine
import RicciFlow.Geometry.Operator.Cutoff.EuclideanCompactProduct

/-! # Conserved horizontal derivative means on a Euclidean product -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace (V × N) := borel (V × N)
private local instance : BorelSpace (V × N) := ⟨rfl⟩

/-- Horizontal derivatives of a caloric function have conserved weighted
means on a Euclidean product with a compact factor. Their integrability follows
from finite gradient energy and finite adjoint mass. Both quantities are
uniformly bounded on the slab; the density need not have mass one. Product
cutoffs and affine caloric test functions are constructed internally. -/
theorem horizontal_derivative_mean_conserved_euclidean_compact_product
    (h : ℝ → SmoothRiemannianMetric J N) :
    let g := fun t => (euclideanMetric (E := V)).prod (h t)
    ∀ {U : Set ℝ} (_ : IsOpen U)
    (_ : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J))
      ((𝓘(ℝ, V).prod J).prod 𝓘(ℝ, (V × F) →L[ℝ] (V × F) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (V × N) => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace ((V × F) →L[ℝ] (V × F) →L[ℝ] ℝ)
        (fun x => TangentSpace (𝓘(ℝ, V).prod J) x →L[ℝ]
          TangentSpace (𝓘(ℝ, V).prod J) x →L[ℝ] ℝ))) (U ×ˢ univ))
    (k u : ℝ → (V × N) → ℝ) (w : V)
    (_ : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J)) 𝓘(ℝ) ∞ (Function.uncurry k) (U ×ˢ univ))
    (_ : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J)) 𝓘(ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (_ : ∀ t ∈ U, ∀ y : (V × N), HasDerivAt (fun r => k r y)
      (-laplacian (LeviCivita (g t)) (g t) (k t) y -
        (1 / 2) * traceTimeDerivMetric (𝓘(ℝ, V).prod J) g t y * k t y) t)
    (_ : ∀ t ∈ U, ∀ y : (V × N), HasDerivAt (fun r => u r y)
      (laplacian (LeviCivita (g t)) (g t) (u t) y) t)
    (_ : ∀ t ∈ U, ∀ (x : (V × N)) (X Y : TangentSpace (𝓘(ℝ, V).prod J) x),
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * metricRicciAt (g t) x (vec2 X Y)) t)
    (_ : ∀ t ∈ U, ∀ x, 0 ≤ k t x)
    {a b : ℝ} (_ : a ≤ b) (_ : Icc a b ⊆ U)
    (_ : ∀ t ∈ Icc a b, Integrable
      (fun x => normGradSqFun (g t) (u t) x * k t x) (riemannianMeasureFamily g t))
    {L : ℝ} (_ : ∀ t ∈ Icc a b,
      (∫ x, normGradSqFun (g t) (u t) x * k t x ∂riemannianMeasureFamily g t) ≤ L),
    ∀ (_ : ∀ t ∈ Icc a b, Integrable (k t) (riemannianMeasureFamily g t))
    {B : ℝ} (_ : ∀ t ∈ Icc a b, (∫ x, k t x ∂riemannianMeasureFamily g t) ≤ B),
    (∀ t ∈ Icc a b, Integrable
      (fun x => mvfderiv (𝓘(ℝ, V).prod J) (u t) x (w, 0) * k t x)
      (riemannianMeasureFamily g t)) ∧
      (∫ x, mvfderiv (𝓘(ℝ, V).prod J) (u b) x (w, 0) * k b x
        ∂riemannianMeasureFamily g b) =
      ∫ x, mvfderiv (𝓘(ℝ, V).prod J) (u a) x (w, 0) * k a x
        ∂riemannianMeasureFamily g a := by
  intro g U hU hg k u w hk hu hheat hforward hgdot hk0 a b hab hKU hEi L hEL hki B hmass
  let v : ℝ → (V × N) → ℝ := fun _ p => inner ℝ w p.1
  have hs : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ (fun p : V × N => inner ℝ w p.1) :=
    (InnerProductSpace.toDual ℝ V w).contDiff.contMDiff.comp contMDiff_fst
  have hv : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J)) 𝓘(ℝ) ∞
      (Function.uncurry v) (U ×ˢ univ) := (hs.comp contMDiff_snd).contMDiffOn
  have hvheat : ∀ t ∈ U, ∀ x : V × N, HasDerivAt (fun r => v r x)
      (laplacian (LeviCivita (g t)) (g t) (v t) x) t := by
    intro t _ x
    rw [laplacian_horizontal_linear]
    exact hasDerivAt_const t (inner ℝ w x.1)
  have hnorm (t : ℝ) (x : V × N) : normGradSqFun (g t) (v t) x = ‖w‖ ^ 2 :=
    normGradSq_horizontal_linear (h t) w x
  have hVi (t : ℝ) (ht : t ∈ Icc a b) : Integrable
      (fun x => normGradSqFun (g t) (v t) x * k t x) (riemannianMeasureFamily g t) := by
    simpa only [hnorm] using (hki t ht).const_mul (‖w‖ ^ 2)
  have hVL (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ x, normGradSqFun (g t) (v t) x * k t x ∂riemannianMeasureFamily g t) ≤
      ‖w‖ ^ 2 * B := by
    simp_rw [hnorm]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hmass t ht) (sq_nonneg _)
  obtain ⟨C, D, hC, hD, χ, hχ, h01, hgrad, hlap, he⟩ :=
    RicciFlow.Geometry.Operator.exists_euclidean_compact_product_cutoffs (V := V) (J := J) (N := N)
  have hlim (x : V × N) : Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    have heq : ∀ᶠ n in atTop, χ n x = 1 :=
      (he {x} isCompact_singleton).mono (fun n hn => (hn x (mem_singleton x)).self_of_nhds)
    exact tendsto_const_nhds.congr' (heq.mono fun _ hn => hn.symm)
  have hc := weighted_gradient_pairing_conserved_of_zero_hessian g hU hg k u v hk hu hv
    hheat hforward hvheat hgdot hk0 hab hKU χ hχ h01 hlim hC hD
    (fun n t _ x => hgrad (h t) n x) (fun n t _ x => hlap (h t) n x) hEi hEL hVi hVL
    (fun t _ x => hessTensorAt_horizontal_linear (h t) w x)
  have hpair (t : ℝ) (x : V × N) :
      (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (v t) x) =
      mvfderiv (𝓘(ℝ, V).prod J) (u t) x (w, 0) := by
    have hvgrad : gradFun (g t) (v t) x = (w, 0) := gradient_horizontal_linear (h t) w x
    rw [hvgrad]
    exact gradFun_metricDual_mvfderiv (g t) (u t) x (w, 0)
  simpa only [hpair] using hc
end DifferentialGeometry.Analysis.Parabolic
