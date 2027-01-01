/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeInclusion
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeTrace

/-! Compatible strong solutions have compatible continuous natural traces
at every Sobolev order, including both endpoints. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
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

/-- A compatible family of strong Hodge solutions determines continuous
natural traces with the same compatibility at every time, not just almost
everywhere. -/
theorem exists_compatible_strong_hodge_traces
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T : ℝ} (hT : 0 < T)
    (u0 : ∀ n : ℕ, TensorHs q 0 1 ((n + 1 : ℕ) : ℝ))
    (p : ∀ n : ℕ, timeH1 (TensorHs q 0 1 (n : ℝ)) T ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) T)
    (hp : ∀ n, IsStrongHodgeSolution q g n T (u0 n) (p n))
    (hcompat : ∀ n m (hnm : n ≤ m), strongHodgeInclusion q hnm T (p m) = p n) :
    ∃ v : ∀ n : ℕ, ℝ → TensorHs q 0 1 ((n + 1 : ℕ) : ℝ),
      (∀ n, ContinuousOn (v n) (Icc 0 T) ∧ v n 0 = u0 n) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T → tensorHsInclusion
        (by exact_mod_cast Nat.le_add_right n 1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
          (v n t) = (p n).1.toFun t) ∧
      ∀ (n m : ℕ) (hnm : n ≤ m) (t : ℝ), t ∈ Icc 0 T → tensorHsInclusion
        (by exact_mod_cast Nat.add_le_add_right hnm 1 :
          ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) (v m t) = v n t := by
  classical
  have hex (n : ℕ) := (hp n).exists_continuous_trace hT
  choose v hv hinit hlink hae using hex
  refine ⟨v, fun n => ⟨hv n, hinit n⟩, hlink, ?_⟩
  intro n m hnm t ht
  apply tensorHsInclusion_injective
    (by exact_mod_cast Nat.le_add_right n 1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
  have hcurve := congrArg (fun p => p.1.toFun t) (hcompat n m hnm)
  rw [strongHodgeInclusion_toFun q hnm T (p m) ht, ← hlink m t ht] at hcurve
  rw [← tensorHsInclusion_trans_apply] at hcurve
  rw [← tensorHsInclusion_trans_apply, hlink n t ht]
  exact hcurve

end RicciFlow.Analysis.Heat
