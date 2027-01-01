/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.Busemann.Line.MetricSplit
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Signed distance heights, opposite rays, and the complete product

We use the height increasing along the designated positive ray. It is the
negative of the pinned geometry library's Busemann function.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.L2

namespace RicciFlow.SplittingHeights

section Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On tests supported away from the pole, the distributional distance
Laplacian is bounded above by the radial Euclidean comparison coefficient. -/
theorem distance_test (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (q : M)
    (hd : 1 < Module.finrank ℝ E) (hric : RicciBoundedBelow (I := I) g 0)
    (φ : C^∞⟮I, M; ℝ⟯) (hφ : φ ∈ compactlySupportedSmoothFunctions I M)
    (hq : tsupport (φ : M → ℝ) ⊆ ({q}ᶜ : Set M)) (hpos : ∀ x : M, 0 ≤ φ x) :
    let ρ := fun x : M ↦ (riemannianEDist I q x).toReal
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, ρ x * ΔG (I := I) g φ x ∂μ) ≤
      ∫ x, ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ x * φ x ∂μ := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hg.isContinuousRiemannianBundle
  exact (dist_isLaplacianLEDistributionalOn (I := I) g hg q (by omega) hric).test_le φ hφ hq hpos

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- With the book's positive sign, the weak Laplacian on a minimizing ray is
nonnegative on every nonnegative smooth test of compact support. -/
theorem signed_ray_test (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g)
    {p : M} {γ : ℝ → M} (hγ : IsMinimizingRay (I := I) g p γ)
    (hd : 1 < Module.finrank ℝ E) (hric : RicciBoundedBelow (I := I) g 0)
    (φ : C^∞⟮I, M; ℝ⟯) (hφ : φ ∈ compactlySupportedSmoothFunctions I M)
    (hpos : ∀ x : M, 0 ≤ φ x) :
    0 ≤ ∫ x, (-busemann (I := I) γ x) * ΔG (I := I) g φ x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hg.isContinuousRiemannianBundle
  have hweak := busemann_isLaplacianLEDistributionalOn (I := I) g hg hγ (by omega) hric
  have hle := hweak.test_le φ hφ (subset_univ _) hpos
  simpa only [neg_mul, integral_neg, neg_nonneg, zero_mul, integral_zero] using hle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- In the book's convention the height is the positive line parameter. The
two opposite heights sum to zero on the entire manifold. -/
theorem signed_line_heights (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E) (hric : RicciBoundedBelow (I := I) g 0) :
    (∀ t : ℝ, -busemann (I := I) γ (γ t) = t) ∧
      ∀ x : M, -busemann (I := I) γ x - busemann (I := I) (fun t ↦ γ (-t)) x = 0 := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hg.isContinuousRiemannianBundle
  constructor
  · intro t
    rw [hγ.busemann_apply_line t, neg_neg]
  · intro x
    linarith [hγ.busemann_add_reverse_eq_zero (I := I) hg hd hric x]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- For the pinned library's sign, the smooth line height has a unit parallel
gradient. Reflection of its sign also reflects its parallel gradient. -/
theorem parallel_line_gradient (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E) (hric : RicciBoundedBelow (I := I) g 0) (x : M) :
    let B := busemann (I := I) γ
    normGradSqFun (I := I) g B x = 1 ∧
      (LeviCivita (I := I) g).toFun (fun y : M ↦ gradFun (I := I) g B y) x = 0 := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hg.isContinuousRiemannianBundle
  exact ⟨normGradSqFun_busemann_eq_one g hg hγ.positive_ray x
    ((hγ.busemann_contMDiff (I := I) hg hd hric).contMDiffAt.mdifferentiableAt (by simp)),
    hγ.covariantDerivative_gradFun_busemann_eq_zero hg hd hric x⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The zero level has a smooth metric and one global diffeomorphism from its
product with the real line. The pullback metric is exactly the product, and the
book's signed height is the second coordinate at every source point. -/
theorem global_product_with_signed_height (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E) (hric : RicciBoundedBelow (I := I) g 0) :
    let b := busemann (I := I) γ
    let N := DifferentialGeometry.Topology.Morse.LevelSetSpace b 0
    let K := DifferentialGeometry.Topology.Morse.MorseModel (Module.finrank ℝ E - 1)
    ∃ cs : ChartedSpace K N, letI := cs
      ∃ hm : IsManifold 𝓘(ℝ, K) ∞ N, letI := hm
        ∃ (h : SmoothRiemannianMetric 𝓘(ℝ, K) N)
          (F : (N × ℝ) ≃ₘ⟮(𝓘(ℝ, K)).prod 𝓘(ℝ, ℝ), I⟯ M),
          (∀ z : N × ℝ, -b (F z) = z.2) ∧
            Diffeomorph.pullbackMetricCross g F = h.prod (flatModelMetric ℝ) := by
  let m := Module.finrank ℝ E - 1
  let e : E ≃L[ℝ] DifferentialGeometry.Topology.Morse.MorseModel (m + 1) := by
    apply ContinuousLinearEquiv.ofFinrankEq
    rw [Module.finrank_fin_fun]
    dsimp only [m]
    omega
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hg.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  let : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ, image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  let : IsManifold J ∞ M := by
    dsimp [J]
    infer_instance
  have hbJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ b :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I := I) (e := e)).2
      (hγ.busemann_contMDiff (I := I) hg hd hric)
  have hreg : ∀ x : M, b x = 0 → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hg hγ.positive_ray x
      ((hγ.busemann_contMDiff (I := I) hg hd hric).contMDiffAt.mdifferentiableAt (by simp))
      ((DifferentialGeometry.Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff
        I e b x).1 hx)
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hreg
  let F := busemannProdDiffeomorph (I := I) g hg hγ hd hric e
  refine ⟨inferInstance, inferInstance, busemannLevelMetric (I := I) g hg hγ hd hric e, F, ?_, ?_⟩
  · intro z
    change -busemann (I := I) γ (busemannFlow g hg hγ hd hric (-z.2) z.1.1) = z.2
    rw [busemann_busemannFlow, z.1.2, zero_add, neg_neg]
  · exact pullbackMetricCross_busemannProdDiffeomorph (I := I) g hg hγ hd hric e

end Geometry

/-- Rationalizing the distance to a finite pole gives a uniform error bound as
the pole recedes. Here a is transverse distance and v is positive axial separation. -/
theorem remote_pole_height_error {v a : ℝ} (hv : 0 < v) :
    let d := Real.sqrt (v ^ 2 + a ^ 2)
    d - v = a ^ 2 / (d + v) ∧ 0 ≤ d - v ∧ d - v ≤ a ^ 2 / (2 * v) := by
  let d := Real.sqrt (v ^ 2 + a ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = v ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hvd : v ≤ d := by nlinarith [sq_nonneg a]
  have hpos : 0 < d + v := by linarith
  have hc : d - v = a ^ 2 / (d + v) := (eq_div_iff hpos.ne').mpr (by nlinarith)
  refine ⟨hc, sub_nonneg.mpr hvd, ?_⟩
  rw [hc]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- At the cut hypersurface of a flat circle times a Euclidean plane, the outward
angular derivative jumps downward by precisely twice pi divided by the distance. -/
theorem flat_seam_normal_jump (v z : ℝ) :
    let a := Real.sqrt (Real.pi ^ 2 + v ^ 2 + z ^ 2)
    HasDerivAt (fun w ↦ Real.sqrt ((Real.pi + w) ^ 2 + v ^ 2 + z ^ 2))
      (Real.pi / a) 0 ∧
    HasDerivAt (fun w ↦ Real.sqrt ((-Real.pi + w) ^ 2 + v ^ 2 + z ^ 2))
      (-Real.pi / a) 0 ∧
    (-Real.pi / a) - (Real.pi / a) = -(2 * Real.pi / a) ∧
      -(2 * Real.pi / a) < 0 := by
  let a := Real.sqrt (Real.pi ^ 2 + v ^ 2 + z ^ 2)
  have ha0 : 0 < Real.pi ^ 2 + v ^ 2 + z ^ 2 := by positivity
  have ha : 0 < a := Real.sqrt_pos.mpr ha0
  have hd (k : ℝ) (hk : k ^ 2 = Real.pi ^ 2) :
      HasDerivAt (fun w ↦ Real.sqrt ((k + w) ^ 2 + v ^ 2 + z ^ 2)) (k / a) 0 := by
    have hlin : HasDerivAt (fun w : ℝ ↦ k + w) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add k
    have hsq := (((hlin.pow 2).add_const (v ^ 2)).add_const (z ^ 2))
    have hpos : (fun w : ℝ ↦ (k + w) ^ 2 + v ^ 2 + z ^ 2) 0 ≠ 0 := by
      simpa only [add_zero, hk] using ha0.ne'
    have hh := hsq.sqrt hpos
    convert hh using 1
    simp only [Pi.pow_apply, add_zero, hk, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    dsimp only [a]
    ring
  exact ⟨hd _ rfl, hd _ (by ring), by ring, neg_neg_of_pos (div_pos (by positivity) ha)⟩

end RicciFlow.SplittingHeights

end
