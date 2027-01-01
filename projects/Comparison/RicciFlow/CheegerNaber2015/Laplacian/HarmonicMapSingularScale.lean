/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.HarmonicWedge
import RicciFlow.MeasureTheory.VariationSingularScale
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# Singular scale of a smooth harmonic map

Cheeger--Naber, Annals 182 (2015), Definition 1.30 uses degrees one through the
rank of the target. The Laplacian of each original differential-wedge norm is
constructed from the harmonic map on a neighborhood of the closed observation
region. The numerical scale can then be evaluated with any finite signed
representatives satisfying the smooth test identities on that ball.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Norm of the exterior differential of the first `ℓ` components, in their given order. -/
def prefixDifferentialWedgeNorm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (ℓ : Fin (k + 1)) : M → ℝ :=
  differentialWedgeNorm g (fun a : Fin ℓ.val => u (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a))

/-- The degree-zero prefix contributes the constant one. -/
@[simp] theorem prefixDifferentialWedgeNorm_zero (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (x : M) : prefixDifferentialWedgeNorm g u 0 x = 1 :=
  differentialWedgeNorm_fin_zero _ _ _

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- Local smooth harmonicity on a neighborhood of a set, for a finite tuple of scalar functions. -/
def IsSmoothHarmonicMapNear (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (K : Set M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
    (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) ∧
    ∀ a x, x ∈ U → laplacian (LeviCivita g) g (u a) x = 0

/-- Every original prefix has a finite signed Laplacian on the relatively compact
observation region. Only smooth harmonicity on a neighborhood is required. -/
theorem IsSmoothHarmonicMapNear.exists_prefixLaplacian {g : SmoothRiemannianMetric I M}
    {k : ℕ} {u : Fin k → M → ℝ} {V : Set M} (h : IsSmoothHarmonicMapNear g u (closure V))
    (hV : IsOpen V) (hc : IsCompact (closure V)) (ℓ : Fin (k + 1)) :
    ∃ σ, IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u ℓ) V σ := by
  obtain ⟨U, hU, hVU, hu, hh⟩ := h
  exact exists_isLaplacianMeasureOn_differentialWedgeNorm g _ hU hV hc hVU
    (fun a => hu (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a))
    (fun a => hh (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a))

/-- The singular scale of the original harmonic coordinate tuple at a given
center, tolerance and radius cap. The positive prefixes are indexed by `Fin k`
through `j.succ`. Both measure families are built from the map and the metric. -/
def harmonicMapSingularScale (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (x : M) (δ R : ℝ) (hc : IsCompact (closure (riemannianBallOf g x R)))
    (h : IsSmoothHarmonicMapNear g u (closure (riemannianBallOf g x R))) : ℝ :=
  let B := riemannianBallOf g x
  let hopen : IsOpen (B R) := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  variationSingularScale B (fun j : Fin k =>
    (laplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ) (B R)
      (h.exists_prefixLaplacian hopen hc j.succ)).variation)
    (fun j => (riemannianVolumeMeasure I M g).withDensity
      (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm g u j.succ y))) δ R

/-- Any finite signed representatives of the original prefix Laplacians compute
the geometric singular scale. No restriction is imposed on their extensions
outside the observation ball. -/
theorem harmonicMapSingularScale_eq_of_test (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (x : M) (δ R : ℝ)
    (hc : IsCompact (closure (riemannianBallOf g x R)))
    (h : IsSmoothHarmonicMapNear g u (closure (riemannianBallOf g x R)))
    (σ : Fin k → SignedMeasure M)
    (ht : ∀ j, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ riemannianBallOf g x R →
      (∫ y, prefixDifferentialWedgeNorm g u j.succ y * ΔG g φ y
        ∂riemannianVolumeMeasure I M g) = ∫ᵛ y, φ y ∂<•σ j) :
    harmonicMapSingularScale g u x δ R hc h =
      variationSingularScale (riemannianBallOf g x) (fun j => (σ j).variation)
        (fun j => (riemannianVolumeMeasure I M g).withDensity
          (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm g u j.succ y))) δ R := by
  let B := riemannianBallOf g x
  have hopen (r : ℝ) : IsOpen (B r) := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hvar (j : Fin k) (r : ℝ) (hr : r < R) :
      (laplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ) (B R)
        (h.exists_prefixLaplacian (hopen R) hc j.succ)).variation (B r) =
          (σ j).variation (B r) := by
    have hex := h.exists_prefixLaplacian (hopen R) hc j.succ
    have hs : IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ) (B R) (σ j) :=
      ⟨hopen R, hex.choose_spec.locallyIntegrableOn, ht j⟩
    have hBR : B r ⊆ B R :=
      fun y hy => (show riemannianEDistOf g x y < ENNReal.ofReal r from hy).trans_le
        (ENNReal.ofReal_le_ofReal hr.le)
    rw [hs.laplacianMeasureOn_eq, VectorMeasure.variation_restrict (hopen R).measurableSet,
      Measure.restrict_apply (hopen r).measurableSet, inter_eq_left.mpr hBR]
  unfold harmonicMapSingularScale
  dsimp only
  unfold variationSingularScale
  congr 1
  ext s
  constructor
  · rintro ⟨hs, hh⟩
    exact ⟨hs, fun r hsr hr j => (hvar j r hr) ▸ hh r hsr hr j⟩
  · rintro ⟨hs, hh⟩
    refine ⟨hs, fun r hsr hr j => ?_⟩
    rw [hvar j r hr]
    exact hh r hsr hr j

end DifferentialGeometry
