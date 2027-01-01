/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.EndpointHalf
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.SegmentIntegral

/-! Actual two-endpoint minimizing-segment inequalities.
Source: Cheeger--Colding 1996, Theorem 2.11, printed pp. 198--200.
The local ball version has an explicit constant and a triple-ball Ricci domain. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Geometry.Riemannian.NormalCoordinates Integral.Measure

section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual two-endpoint segment inequality on sets whose endpoint balls
lie in a common Ricci-controlled domain. All integrals are nonnegative lower
integrals, so the assertion includes infinite-energy functions. -/
theorem lintegral_minJoin_le_of_ball_domains
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R : ℝ} (hq : 0 ≤ q)
    {A B W : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, riemannianEDist I x y < ENNReal.ofReal R)
    (hballs : ∀ x ∈ A ∪ B,
      {y : M | riemannianEDist I x y < ENNReal.ofReal R} ⊆ W)
    (hRic : ricciBoundedBelowOn g W
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 *
      (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
      ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
        (riemannianVolumeMeasure I M g A + riemannianVolumeMeasure I M g B) *
        ∫⁻ y in W, e y ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let K := ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R
  let H : M × M → ℝ≥0∞ := fun xy => riemannianEDist I xy.1 xy.2 *
    (∫⁻ t in Icc (1 / 2 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
  have hH : AEMeasurable H (μ.prod μ) := aemeasurable_lintegral_minJoin_Icc g hEnorm e he _ _
  have hdir {S T : Set M} (hS : MeasurableSet S) (hSin : S ⊆ A ∪ B)
      (hST : ∀ x ∈ S, ∀ y ∈ T, riemannianEDist I x y < ENNReal.ofReal R) :
      (∫⁻ x in S, ∫⁻ y in T, H (x, y) ∂μ ∂μ) ≤
        (K * ∫⁻ y in W, e y ∂μ) * μ S := by
    calc
      _ ≤ ∫⁻ _x in S, (K * ∫⁻ y in W, e y ∂μ) ∂μ := by
        apply setLIntegral_mono' hS
        intro x hx
        have hball := hballs x (hSin hx)
        have hRicx : ricciBoundedBelowOn g
            {y : M | riemannianEDist I x y < ENNReal.ofReal R}
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) :=
          fun y hy => hRic y (hball hy)
        calc
          _ ≤ ∫⁻ y in {y : M | riemannianEDist I x y < ENNReal.ofReal R}, H (x, y) ∂μ :=
            lintegral_mono_set (fun y hy => hST x hx y hy)
          _ ≤ K * ∫⁻ y in {y : M | riemannianEDist I x y < ENNReal.ofReal R}, e y ∂μ :=
            lintegral_minJoin_half_le_ball_integral g hEnorm hn x hq hRicx e he
          _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hball)
      _ = _ := setLIntegral_const _ _
  have hforward := hdir hA subset_union_left hcross
  have hbackward := hdir hB subset_union_right
    (fun y hy x hx => by rw [riemannianEDist_comm]; exact hcross x hx y hy)
  have hsplit := (ae_lintegral_minJoin_le_half_add_half g hEnorm e he).filter_mono
    (ae_mono (Measure.restrict_le_self (s := A ×ˢ B)))
  calc
    _ ≤ ∫⁻ xy in A ×ˢ B, H xy + H xy.swap ∂μ.prod μ := lintegral_mono_ae hsplit
    _ = (∫⁻ xy in A ×ˢ B, H xy ∂μ.prod μ) +
        ∫⁻ xy in A ×ˢ B, H xy.swap ∂μ.prod μ := lintegral_add_left' hH.restrict _
    _ = (∫⁻ x in A, ∫⁻ y in B, H (x, y) ∂μ ∂μ) +
        ∫⁻ y in B, ∫⁻ x in A, H (y, x) ∂μ ∂μ := by
      rw [setLIntegral_prod H hH.restrict,
        setLIntegral_prod_symm (fun xy => H xy.swap) hH.prod_swap.restrict]
      rfl
    _ ≤ (K * ∫⁻ y in W, e y ∂μ) * μ A + (K * ∫⁻ y in W, e y ∂μ) * μ B :=
      add_le_add hforward hbackward
    _ = _ := by dsimp only [K, μ]; ring

/-- A local segment inequality for arbitrary measurable endpoint subsets of
one ball; only the Ricci bound on the concentric triple ball is required. -/
theorem lintegral_minJoin_le_of_subsets_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 *
      (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
      ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) * ENNReal.ofReal (2 * r) *
        (riemannianVolumeMeasure I M g A + riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          e y ∂riemannianVolumeMeasure I M g := by
  apply lintegral_minJoin_le_of_ball_domains g hEnorm hn hq hA hB
    (R := 2 * r) (W := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)})
    (e := e) (he := he) (hRic := hRic)
  · intro x hx y hy
    calc
      riemannianEDist I x y ≤ riemannianEDist I x o + riemannianEDist I o y :=
        riemannianEDist_triangle
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (by rw [riemannianEDist_comm]; exact hAsub hx) (hBsub hy)
      _ = ENNReal.ofReal (2 * r) := by
        rw [← ENNReal.ofReal_add hr.le (by positivity)]
        congr 1
        ring
  · intro x hx y hy
    have hxball : riemannianEDist I o x < ENNReal.ofReal r :=
      hx.elim (fun h => hAsub h) (fun h => hBsub h)
    calc
      riemannianEDist I o y ≤ riemannianEDist I o x + riemannianEDist I x y :=
        riemannianEDist_triangle
      _ < ENNReal.ofReal r + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hxball hy
      _ = ENNReal.ofReal (3 * r) := by
        rw [← ENNReal.ofReal_add hr.le (by positivity)]
        congr 1
        ring

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
