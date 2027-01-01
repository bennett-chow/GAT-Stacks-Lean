/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCollarRadial

/-! # The fixed compact potential complement of the true exterior -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The complement of the cutoff supported strictly inside the primitive's
true exterior region f>F + 1. -/
def scalarCollarInnerComplement (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (F : ℝ) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := 1 - signedPotentialCutoff f (F + 1)

theorem scalarCollarInnerComplement_compact
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4) (F : ℝ) :
    HasCompactSupport (scalarCollarInnerComplement f F : M → ℝ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have hp := normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp (hp.eventually_gt_atTop (F + 2))
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  by_contra hh
  have hf : F + 2 < f x := hout hh
  have hone := Real.smoothTransition.one_of_one_le (show 1 ≤ f x - (F + 1) by linarith)
  apply hx
  change 1 - Real.smoothTransition (f x - (F + 1)) = 0
  rw [hone,sub_self]

/-- The actual compact inner collar of the switched buffered primitive has
one bound before the temperature, outer radius and regularization are chosen. -/
theorem actual_scalar_switch_potential_collar_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) :
    let H := fun s : ℝ => h s * Real.smoothTransition (4 - s)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
      ∀ (W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (B T : ℝ), 0 ≤ B → 4 ≤ T →
        (∀ x, |W x| ≤ B) →
        |∫ x, scalarCollarInnerComplement f F x * scalarCollarSwitchDensity g f W H T x*
          gaussianRadialSmoothTest f gaussianExhaustionCutoff gaussianExhaustionCutoff.contDiff
            T (l + 1 : ℕ) x
          ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)| ≤ C * B := by
  intro H
  have hH : ContDiff ℝ ∞ H := hh.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  obtain ⟨C,hC,hbound⟩ := compact_scalar_switch_collar_radial_bound g f
    (scalarCollarInnerComplement f F) hn hdim (scalarCollarInnerComplement_compact hn hdim F) H hH
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with l hl
  intro W B T hB hT hW
  exact hl W B T hB hT (fun x _ => hW x)

end RicciFlow.VolumeDichotomy
