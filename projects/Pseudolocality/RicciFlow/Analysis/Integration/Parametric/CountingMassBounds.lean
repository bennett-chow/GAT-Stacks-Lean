/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Multiplicity
import RicciFlow.Topology.LocalHomeomorph.RestrictedInjectivity

/-! # Integrated multiplicity bounds from actual parametric density -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Integration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Counting every preimage retains uniform mass bounds under collapse. The
bounds follow from the actual area formula, without a global inverse. -/
theorem lintegral_count_bounds_of_paramDensity_bounds
    (g : SmoothRiemannianMetric I M) {f : E → M} {K : Set E} {m C : ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) I 1 f) (hK : MeasurableSet K)
    (hloc : IsLocalHomeomorphOn f K)
    (hdensity : ∀ x ∈ K, m ≤ paramDensity g f x ∧ paramDensity g f x ≤ C) :
    ENNReal.ofReal m * modelHaar (E := E) K ≤
      ∫⁻ y, (K ∩ f ⁻¹' {y}).encard.toENNReal
        ∂riemannianVolumeMeasure (I := I) (M := M) g ∧
    (∫⁻ y, (K ∩ f ⁻¹' {y}).encard.toENNReal
        ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal C * modelHaar (E := E) K := by
  have he := lintegral_encard_fiber_eq_lintegral_paramDensity g
    isOpen_univ hK (subset_univ K) hf.contMDiffOn
    (RicciFlow.Topology.isLocallyInjective_domRestrict_of_localHomeomorphOn hloc)
  change (∫⁻ y, (K ∩ f ⁻¹' {y}).encard.toENNReal
    ∂riemannianVolumeMeasure (I := I) (M := M) g) = _ at he
  rw [he]
  constructor
  · calc
      ENNReal.ofReal m * modelHaar (E := E) K =
          ∫⁻ _ in K, ENNReal.ofReal m ∂modelHaar (E := E) := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' hK (fun x hx => ENNReal.ofReal_le_ofReal (hdensity x hx).1)
  · calc
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal C ∂modelHaar (E := E) :=
        setLIntegral_mono' hK (fun x hx => ENNReal.ofReal_le_ofReal (hdensity x hx).2)
      _ = _ := setLIntegral_const _ _

end RicciFlow.Analysis.Integration
