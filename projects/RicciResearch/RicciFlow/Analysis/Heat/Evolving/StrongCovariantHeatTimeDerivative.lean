/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatInclusion

/-! Pointwise time differentiation of a compatible strong connection heat family.
The high-order continuous evolution represents the spatial field, so the
geometric right-hand side is continuous when the operator is continuous. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- In a compatible strong family, the spatial H^(n+2) field agrees almost
everywhere with the continuous time evolution at order n+2. -/
theorem compatible_strong_covariant_heat_spatial_field
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (rank : ℕ) (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) (T : ℝ)
    (u0 : ∀ n : ℕ, TensorHs q 0 rank ((n + 1 : ℕ) : ℝ))
    (p : ∀ n : ℕ, timeH1 (TensorHs q 0 rank (n : ℝ)) T ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) T)
    (hp : ∀ n, IsStrongCovariantHeatSolution q g rank V n T (u0 n) (p n))
    (hcompat : ∀ n m (hnm : n ≤ m), strongCovariantInclusion q rank hnm T (p m) = p n)
    (n : ℕ) : (p n).2 =ᵐ[timeMeasure T] (p (n + 2)).1.toFun := by
  let J := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  have hJ := J.coeFn_compLpL (p := 2) (μ := timeMeasure T) (p n).2
  change timeL2Inclusion _ (p n).2 =ᵐ[timeMeasure T] _ at hJ
  rw [(hp n).field_eq] at hJ
  filter_upwards [hJ, coeFn_ofContinuousOn (p n).1.continuousOn_toFun,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t hJt hpt ht
  apply tensorHsInclusion_injective
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  change J ((p n).2 t) = J ((p (n + 2)).1.toFun t)
  rw [← hJt]
  change (p n).1.toFunL2 t = (p n).1.toFun t at hpt
  change (p n).1.toFunL2 t = _
  rw [hpt]
  have h := congrArg (fun a => a.1.toFun t) (hcompat n (n + 2) (Nat.le_add_right n 2))
  rw [strongCovariantInclusion_toFun q rank (Nat.le_add_right n 2) T (p (n + 2)) ht] at h
  exact h.symm

/-- Operator continuity upgrades the strong connection heat equation to a pointwise
time derivative at every time in the closed interval. -/
theorem compatible_strong_covariant_heat_time_derivative
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (rank : ℕ) (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) (T : ℝ)
    (u0 : ∀ n : ℕ, TensorHs q 0 rank ((n + 1 : ℕ) : ℝ))
    (p : ∀ n : ℕ, timeH1 (TensorHs q 0 rank (n : ℝ)) T ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) T)
    (hp : ∀ n, IsStrongCovariantHeatSolution q g rank V n T (u0 n) (p n))
    (hcompat : ∀ n m (hnm : n ≤ m), strongCovariantInclusion q rank hnm T (p m) = p n)
    (n : ℕ) (hH : ContinuousOn (fun t => covariantHeatHs q (g t) rank n (V t)) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (p n).1.toFun
      (covariantHeatHs q (g t) rank n (V t) ((p (n + 2)).1.toFun t)) (Icc 0 T) t := by
  have hright : ContinuousOn
      (fun t => covariantHeatHs q (g t) rank n (V t) ((p (n + 2)).1.toFun t)) (Icc 0 T) :=
    hH.clm_apply (p (n + 2)).1.continuousOn_toFun
  have heq : (p n).1.deriv =ᵐ[timeMeasure T]
      fun t => covariantHeatHs q (g t) rank n (V t) ((p (n + 2)).1.toFun t) := by
    filter_upwards [(hp n).equation,
      compatible_strong_covariant_heat_spatial_field q g rank V T u0 p hp hcompat n]
      with r heq hfield
    rw [heq, hfield]
  exact (p n).1.hasDerivWithinAt_toFun_of_continuousOn hright heq ht

end RicciFlow.Analysis.Heat
