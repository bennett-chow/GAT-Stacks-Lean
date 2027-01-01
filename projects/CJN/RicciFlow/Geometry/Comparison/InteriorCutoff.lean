/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ScaledRicciCutoff

/-! Actual smooth cutoffs compactly inside a Ricci-controlled ball. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]

/-- The lower Ricci geometry constructs a cutoff equal to one on the half ball,
supported compactly inside the original ball, with dimension-only derivative bounds. -/
theorem exists_smooth_interior_ricci_cutoff (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2)) :
    ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ riemannianBallOf g o R ∧
      (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn ψ (fun _ => 1) (riemannianBallOf g o (R / 2)) ∧
      (∀ x, normGradSqFun g ψ x ≤ 4 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2) ∧
      (∀ x, |laplacian (LeviCivita g) g ψ x| ≤
        4 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2) := by
  have hN : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (show 1 ≤ Module.finrank ℝ E by omega)
    linarith
  have hdR : (δ * R) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hδ hR.le]
  have hcoef : -((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (R / 2) ^ 2 ≤
      -((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 := by
    rw [hN, div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < R / 2))]
    nlinarith only [mul_nonneg hN0 (show 0 ≤ 4 - δ ^ 2 * R ^ 2 by nlinarith only [hdR])]
  have hlocal : ricciBoundedBelowOn g (riemannianBallOf g o (6 * (R / 2)))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (R / 2) ^ 2) := by
    intro x _ v
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g x v)).trans (hRic x v)
  obtain ⟨ψ, hψ, hc, hs, hrange, hone, hG, hL⟩ :=
    exists_smooth_ricci_cutoff_at_radius g hg hn o (by positivity : 0 < R / 2) hlocal
  have hfactor : ricciCutoffBound (Module.finrank ℝ E) / (R / 2) ^ 2 =
      4 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2 := by ring
  refine ⟨ψ, hψ, hc, ?_, hrange, ?_, ?_, ?_⟩
  · intro x hx
    exact (hs hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  · intro x hx
    exact hone (show riemannianEDistOf g o x ≤ ENNReal.ofReal (R / 2) from hx.le)
  · simpa only [hfactor] using hG
  · simpa only [hfactor] using hL

end DifferentialGeometry
