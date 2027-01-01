/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.AngularField.Global
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.RegularSublevel

/-! Integral Chern transgression on a compact regular sublevel wherever a
smooth unit field exists. The boundary term uses the actual induced measure and
outward normal flux of the intrinsic Chern vector. -/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.Geometry.Operator Topology.Morse Integral.DivergenceTheorem

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (MorseModel 4) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
local notation "Sec" => Cₛ^∞⟮I; MorseModel 4, (TangentSpace I : M → Type)⟯

private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (LevelSetSpace f a) :=
  borel (LevelSetSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (LevelSetSpace f a) := ⟨rfl⟩

/-- A regular compact sublevel in a four-manifold carrying a smooth unit field
satisfies the integral bulk-to-boundary formula. This applies to a compact shell
by taking a defining function for both of its boundary components. -/
theorem integral_eulerCurvatureDensity_eq_neg_angular_flux
    (g : SmoothRiemannianMetric I M) (N : Sec) (hN : ∀ x, g.inner x (N x) (N x) = 1)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x) (hc : IsCompact {x | f x ≤ a}) :
    letI := manifoldLevelSetChartedSpace I f a hf hreg
    letI := manifoldLevelSetIsManifold I f a hf hreg
    letI : SigmaCompactSpace (LevelSetSpace f a) :=
      (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
    ∃ Z : Sec, (∀ x, IsAngularVectorAt g N x (Z x)) ∧
      (∫ x in {x | f x ≤ a}, eulerCurvatureDensity g x
        ∂(Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) =
        -(∫ y : LevelSetSpace f a, (Real.sqrt (normGradSqFun g f y.1))⁻¹ *
          mvfderiv I f y.1 (Z y.1)
          ∂(Integral.Measure.riemannianVolumeMeasure (I := 𝓘(ℝ, MorseModel 3))
            (M := LevelSetSpace f a) (levelSetMetric I g f a hf hreg))) := by
  let := manifoldLevelSetChartedSpace I f a hf hreg
  let := manifoldLevelSetIsManifold I f a hf hreg
  let : SigmaCompactSpace (LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  obtain ⟨Z,hZ,hd⟩ := exists_angularSection g (by simp [MorseModel]) N hN
  refine ⟨Z,hZ,eq_neg_of_add_eq_zero_left ?_⟩
  have hs := integral_sublevel_divergence_eq_levelSet_flux_of_isCompact I g f a hf hreg hc Z
  simp_rw [hd] at hs
  rw [integral_neg] at hs
  rw [← hs,add_neg_cancel]

end DifferentialGeometry.FourManifold.Chern
