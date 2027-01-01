/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalFixedToleranceWeak
import RicciFlow.VolumeDichotomy.CompactScalarOperatorConvergence

/-! # All late actual closed rows carry the transported weak coordinate -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The finite compact convergence data produce a weak map on every late
actual source row. Uniform operator convergence and one positive numerical
error tolerance are constructed internally. The pole can depend on the row. -/
theorem eventually_isWeakSplittingMap_transportedScalar
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    (h : ℕ → ℝ → SmoothRiemannianMetric I N)
    (Φ : ℕ → PartialDiffeomorph I I M N ∞) (K : ℕ → KernelFunction N)
    {a T δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hK : ∀ j, IsEvolvingHeatKernel (h j) a T (K j)) (ha : a ≤ splittingStart T δ 1)
    (p : ℕ → N) (v : ℝ → M → ℝ) {S : Set ℝ} (hS : IsOpen S)
    (hJS : Icc (splittingStart T δ 1) (splittingEnd T δ 1) ⊆ S)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (hzero : ∀ t ∈ S, ∀ x, x ∉ C → v t x = 0)
    (hagrees : ∀ᶠ j in atTop, ∃ U : TopologicalSpace.Opens M, C ⊆ U ∧
      (U : Set M) ⊆ (Φ j).source ∧
      ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ U,
        ∀ z w : TangentSpace I x, (G j t).inner x z w =
          (h j t).inner (Φ j x) (mfderiv I I (Φ j) x z) (mfderiv I I (Φ j) x w))
    (hconv : ∀ D : Set M, IsCompact D → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ j ≥ N, ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1),
        metricDerivNormSupOn D m (G j t) (g t) R < ε)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc (splittingStart T δ 1) (splittingEnd T δ 1) ×ˢ univ))
    (r : ℝ → M → ℝ)
    (hr : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ContinuousOn (r t) C)
    (hdensity : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
        |K j (p j) T (Φ j x) t * riemannianVolumeDensity R (G j t) x - r t x| ≤ ε)
    {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β)
    (hheatBound : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      |derivWithin (fun s => v s x) (Icc (splittingStart T δ 1) (splittingEnd T δ 1)) t -
        laplacian (LeviCivita (g t)) (g t) (v t) x| ≤ A)
    (hgramBound : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      abs (|normGradSqFun (g t) (v t) x - 1| - 1) ≤ A)
    (hmodelHeat : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1),
      (∫ x in C, |derivWithin (fun s => v s x)
        (Icc (splittingStart T δ 1) (splittingEnd T δ 1)) t -
          laplacian (LeviCivita (g t)) (g t) (v t) x| * r t x
            ∂riemannianVolumeMeasure I M R) ≤ β)
    (hmodelGram : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1),
      1 + (∫ x in C, (|normGradSqFun (g t) (v t) x - 1| - 1) * r t x
        ∂riemannianVolumeMeasure I M R) ≤ β)
    (hsmall : 2 * β * (splittingEnd T δ 1 - splittingStart T δ 1) ≤ δ) :
    ∀ᶠ j in atTop, IsWeakSplittingMap (h j) (K j) T δ 1 (p j)
      (fun _ : Fin 1 => transportedScalar (Φ j) v) := by
  let V := (riemannianVolumeMeasure I M R).real C
  have hV : 0 ≤ V := measureReal_nonneg
  let η := β / (1 + A * V)
  have hη : 0 < η := div_pos hβ (by positivity)
  have herror : η + A * η * V = β := by
    have hm := div_mul_cancel₀ β (show 1 + A * V ≠ 0 by positivity)
    dsimp only [η]
    nlinarith
  have hbudget : ENNReal.ofReal (β + (η + A * η * V)) *
      volume (Icc (splittingStart T δ 1) (splittingEnd T δ 1)) ≤ ENNReal.ofReal δ := by
    rw [herror, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ β + β)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hOp := eventually_compact_scalar_operator_error_le R G g isCompact_Icc
    (uniqueDiffOn_Icc (splitting_time_order hδ hδ1 zero_lt_one).1) hconv hg v
    (hv.mono (Set.prod_mono hJS Subset.rfl)) hC hη
  filter_upwards [hagrees, hOp, hdensity η hη] with j hj hjo hjd
  obtain ⟨U,hCU,hUs,hm⟩ := hj
  exact isWeakSplittingMap_transportedScalar_of_compact_errors (Φ j) R g (G j) (h j)
    (K j) hδ hδ1 (hK j) ha (p j) v hS hJS hv hC hzero U hCU hUs hm r hr hη.le
    hheatBound hgramBound hjo hjd hmodelHeat hmodelGram hbudget

end RicciFlow.VolumeDichotomy
