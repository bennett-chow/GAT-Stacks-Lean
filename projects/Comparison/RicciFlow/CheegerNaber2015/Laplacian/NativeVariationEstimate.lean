/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.HigherOrderEstimate
import RicciFlow.CheegerNaber2015.Laplacian.JordanRestriction

/-! Equation (1.28) for any finite ambient signed representative of each prefix. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual finite signed representative used in the singular scale satisfies
the whole-domain Jordan mass bound on the inner ball, independent of every
choice of extension outside that ball. -/
theorem HasHigherOrderSplittingEstimates.variation_lt
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {o : M} {α ε : ℝ}
    (h : HasHigherOrderSplittingEstimates g u o α ε)
    (hK : IsCompact (riemannianClosedBallOf g o (3 / 2)))
    (ℓ : Fin (k + 1)) {σ : SignedMeasure M}
    (hσ : IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u ℓ)
      (riemannianBallOf g o (3 / 2)) σ) :
    σ.variation (riemannianBallOf g o (3 / 2)) <
      ENNReal.ofReal ε * riemannianVolumeMeasure I M g (riemannianBallOf g o (3 / 2)) := by
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  obtain ⟨P, N, _, _, hPf, hNf, hPN, _, _, _, hvar, _, ht⟩ := h.2 ℓ
  let : IsFiniteMeasureOnCompacts P := hPf
  let : IsFiniteMeasureOnCompacts N := hNf
  have hAK : riemannianBallOf g o (3 / 2) ⊆ riemannianClosedBallOf g o (3 / 2) :=
    fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal (3 / 2) from hx).le
  have hKU : riemannianClosedBallOf g o (3 / 2) ⊆ U := fun x hx =>
    (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 / 2) from hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  rw [hσ.variation_eq_subtype_jordan_sum U hAK hK hKU P N hPN ht hσ.isOpen.measurableSet
    (Subset.rfl : riemannianBallOf g o (3 / 2) ⊆ riemannianBallOf g o (3 / 2))]
  exact hvar

end DifferentialGeometry
