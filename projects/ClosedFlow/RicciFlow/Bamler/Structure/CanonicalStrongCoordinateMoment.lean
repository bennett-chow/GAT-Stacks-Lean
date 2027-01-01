/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.FinalPoleSecondMoment
import RicciFlow.Bamler.Structure.StrongSplittingKernelRepresentative

/-! # The final-pole moment of the canonical actual strong coordinates

No extension of the supplied total map
is a hypothesis: the SAME kernel canonically extends the tested coordinate.
The original coordinate is retained in the integral at every tested time;
only its canonical terminal value occurs in the error term.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every original strong coordinate has the actual shifted final-pole moment
bound on the whole unit band, with no caller-supplied caloric extension. -/
theorem IsStrongSplittingMap.canonical_second_moment_le_at_final_pole
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s δ : ℝ} {p : M} {k : ℕ}
    {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K 0 δ 1 p y)
    (hK : IsEvolvingHeatKernel S.base.metric a 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a 0)
    (hflow : Ioo a 0 ⊆ J.regular) (hcarrier : Icc a 0 ⊆ J.carrier)
    (ha : a ≤ splittingStart 0 δ 1) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 128)
    (hs : s ∈ Icc (-2 : ℝ) (-1)) (q : M)
    (hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s 0 p)
    (hD : (riemannianEDistOf (S.base.metric 0) p q).toReal ≤ D) (j : Fin k) :
    (∫ x, y j s x ^ 2 ∂conjugateKernelMeasure S.base.metric K 0 q s) ≤
      2 * (0 - s) * (1 + finalPoleL2TransferConstant Y D *
        Real.sqrt (9 * Real.sqrt (18 * δ))) +
      strongSplittingKernelRepresentative S.base.metric K 0 δ y j 0 q ^ 2 := by
  obtain ⟨hU, hEq, _hsmooth, _hheat, _hpole, hrestart⟩ := hy.kernelRepresentative_spec hK
    ⟨hδ, by linarith only [hsmall]⟩ ha le_rfl
  have hinv : 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hsmall]
  have hsband : s ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hs.1, hs.2, hinv, hsmall]
  have hfun : strongSplittingKernelRepresentative S.base.metric K 0 δ y j s = y j s :=
    funext (hEq j s hsband)
  have hh := hU.caloric_second_moment_le_at_final_pole hdim Y D hS hK hg hflow hcarrier
    ha hδ hsmall hs q hR hN hD j (hrestart j s hsband).1
  simpa only [hfun] using hh

end RicciFlow.Bamler.Structure
