/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.NormalizedSplitting
import RicciFlow.CheegerJiangNaber.Transformation.PreliminaryContract
import RicciFlow.CheegerJiangNaber.Splitting.FixedScales

/-! Positive exactly normalized splitting families on fixed positive scale intervals. -/

noncomputable section
open Manifold Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers

/-- An explicit tolerance for a normalized family over a fixed scale interval.
Dependence on the positive lower radius is essential in this elementary result. -/
def coarseNormalizationTolerance (n k : ℕ) (ρ ε : ℝ) : ℝ :=
  fixedScaleSplittingTolerance n ρ 2 (gramNormalizationTolerance k ε)

theorem coarseNormalizationTolerance_pos (n k : ℕ) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) : 0 < coarseNormalizationTolerance n k ρ ε :=
  fixedScaleSplittingTolerance_pos n hρ (by norm_num)
    (gramNormalizationTolerance_pos k hε)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The same sufficiently accurate original splitting has one positive,
exactly normalized family on every fixed interval `[ρ,1]`. This is the coarse
scale prefix, with a tolerance depending on `ρ`; it does not prove the uniform
preliminary transformation theorem. -/
theorem IsHarmonicSplittingOnBall.exists_coarse_normalized_family
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1)))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {ρ δ ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε)
    (hδ : δ ≤ coarseNormalizationTolerance (Module.finrank ℝ E) k ρ ε) :
    ∃ F : PositiveNormalizedSplittingFamily g u p ρ ε,
      ∀ s : ℝ, ρ ≤ s → s ≤ 1 →
        ‖F.matrix s - 1‖ ≤ gramNormalizationLoss k * gramNormalizationTolerance k ε := by
  classical
  have hspl (s : ℝ) (hρs : ρ ≤ s) (hs1 : s ≤ 1) :=
    h.on_fixed_scale_interval hg hRic hρ hρs (by linarith : s ≤ 2)
      (gramNormalizationTolerance_pos k hε) hδ
  choose A hAt hAp hdet hnorm hsplit hclose using
    fun s hρs hs1 => (hspl s hρs hs1).exists_normalized_splitting le_rfl
  let F : PositiveNormalizedSplittingFamily g u p ρ ε :=
    { radius_pos := hρ
      radius_le_one := hρ1
      matrix := fun s => if hs : ρ ≤ s ∧ s ≤ 1 then A s hs.1 hs.2 else 1
      lower := by
        intro s hρs hs1
        simpa only [dite_eq_left (show ρ ≤ s ∧ s ≤ 1 from ⟨hρs, hs1⟩)] using hAt s hρs hs1
      positive_diagonal := by
        intro s hρs hs1
        simpa only [dite_eq_left (show ρ ≤ s ∧ s ≤ 1 from ⟨hρs, hs1⟩)] using hAp s hρs hs1
      splitting := by
        intro s hρs hs1
        simpa only [dite_eq_left (show ρ ≤ s ∧ s ≤ 1 from ⟨hρs, hs1⟩)] using hsplit s hρs hs1
      normalized := by
        intro s hρs hs1
        simpa only [dite_eq_left (show ρ ≤ s ∧ s ≤ 1 from ⟨hρs, hs1⟩)] using hnorm s hρs hs1 }
  refine ⟨F, ?_⟩
  intro s hρs hs1
  change ‖(if hs : ρ ≤ s ∧ s ≤ 1 then A s hs.1 hs.2 else 1) - 1‖ ≤ _
  simpa only [dite_eq_left (show ρ ≤ s ∧ s ≤ 1 from ⟨hρs, hs1⟩)] using hclose s hρs hs1

end CheegerJiangNaber
