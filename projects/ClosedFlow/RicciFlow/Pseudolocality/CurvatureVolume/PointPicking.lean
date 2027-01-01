/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Selection.RadialCurvature
import RicciFlow.Pseudolocality.CurvatureVolume.Statements

/-!
# Initial-metric point selection for curvature-volume pseudolocality

This is Lu's Claim A in a general form. All spatial distances use the fixed
initial metric. The flow-specific bound terminates selection but does not
enter the factor four or the retained radial budget. The finite-distance
component is retained explicitly, so connectedness is not an extra premise.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Select an earlier high-curvature point and control its entire earlier
initial-metric cylinder. No differential equation or future convergence is
used in this selection step. -/
theorem exists_initial_metric_curvature_pole
    {g : ℝ → SmoothRiemannianMetric I M} {a b t₁ A R : ℝ}
    (hbound : UniformCurvatureBound g (Icc a b)) (hA : 0 ≤ A)
    (p x₁ : M) (ht₁ : t₁ ∈ Ioc a b)
    (hx₁ : x₁ ∈ riemannianBallOf (g a) p R)
    (hQ₁ : 0 < curvatureNorm (g t₁) x₁) :
    ∃ T ∈ Ioc a t₁, ∃ q : M,
      curvatureNorm (g t₁) x₁ ≤ curvatureNorm (g T) q ∧
      riemannianEDistOf (g a) p q ≠ ⊤ ∧
      (riemannianEDistOf (g a) p q).toReal +
          2 * A / Real.sqrt (curvatureNorm (g T) q) ≤
        (riemannianEDistOf (g a) p x₁).toReal +
          2 * A / Real.sqrt (curvatureNorm (g t₁) x₁) ∧
      ∀ t ∈ Ioc a T, ∀ x ∈ riemannianBallOf (g a) q
          (A / Real.sqrt (curvatureNorm (g T) q)),
        curvatureNorm (g t) x ≤ 4 * curvatureNorm (g T) q := by
  let S : Set (ℝ × M) :=
    {z | z.1 ∈ Ioc a b ∧ riemannianEDistOf (g a) p z.2 ≠ ⊤}
  let C : ℝ × M → ℝ := fun z => curvatureNorm (g z.1) z.2
  let d : ℝ × M → ℝ := fun z => (riemannianEDistOf (g a) p z.2).toReal
  obtain ⟨B, _, hB⟩ := hbound
  have hb : BddAbove (C '' S) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hB z.1 ⟨hz.1.1.le, hz.1.2⟩ z.2
  change riemannianEDistOf (g a) p x₁ < ENNReal.ofReal R at hx₁
  have hfinite₁ : riemannianEDistOf (g a) p x₁ ≠ ⊤ :=
    ne_top_of_lt hx₁
  obtain ⟨z, hz, ht, hQ, hbudget, hcontrol⟩ :=
    RicciFlow.Analysis.exists_radial_curvature_point (X := ℝ × M) (T := ℝ)
      S C d Prod.fst hb (x₀ := (t₁, x₁))
      (fun _ _ => Real.sqrt_nonneg _) ⟨ht₁, hfinite₁⟩ hQ₁ hA
  refine ⟨z.1, ⟨hz.1.1, ht⟩, z.2, hQ, hz.2, hbudget, ?_⟩
  intro t htt x hx
  change riemannianEDistOf (g a) z.2 x <
    ENNReal.ofReal (A / Real.sqrt (C z)) at hx
  have hqx : riemannianEDistOf (g a) z.2 x ≠ ⊤ := ne_top_of_lt hx
  have hsum : riemannianEDistOf (g a) p z.2 + riemannianEDistOf (g a) z.2 x ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hz.2, hqx⟩
  have htriangle := riemannianEDistOf_triangle (g a) p z.2 x
  have hpx : riemannianEDistOf (g a) p x ≠ ⊤ :=
    ne_top_of_le_ne_top hsum htriangle
  have hreal := ENNReal.toReal_mono hsum htriangle
  rw [ENNReal.toReal_add hz.2 hqx] at hreal
  have hsmall := ENNReal.toReal_lt_of_lt_ofReal hx
  apply hcontrol (t, x) ⟨⟨htt.1, htt.2.trans hz.1.2⟩, hpx⟩ htt.2
  dsimp only [d, C]
  linarith

end RicciFlow.Pseudolocality
