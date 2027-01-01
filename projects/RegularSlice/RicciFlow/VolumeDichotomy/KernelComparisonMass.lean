/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelPullbackDensity
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume

/-! # Subprobability of the actual inner coordinate densities

Restriction of a mass-one kernel to an open comparison image has mass at most
one. Pulling it back multiplies by the actual Riemannian volume density, and
multiplying by a cutoff valued in [0,1] preserves the bound. No coordinate
change-of-variables identity is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The pulled-back density, with any cutoff between zero and one, remains a
subprobability density relative to the fixed reference volume. -/
theorem comparisonKernelDensity_lintegral_le_one
    (q : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (Φ : M ≃ₘ⟮I, I⟯ N) (ρ : N → ℝ≥0∞) (hρ : Measurable ρ)
    (hmass : ∫⁻ y, ρ y ∂riemannianVolumeMeasure I N g ≤ 1)
    (χ : M → ℝ≥0∞) (hχ : ∀ x, χ x ≤ 1) :
    ∫⁻ x, χ x * comparisonKernelDensity q g Φ ρ x
      ∂riemannianVolumeMeasure I M q ≤ 1 := by
  calc
    _ ≤ ∫⁻ x, comparisonKernelDensity q g Φ ρ x
        ∂riemannianVolumeMeasure I M q := lintegral_mono fun x => by
      exact mul_le_of_le_one_left' (hχ x)
    _ = ∫⁻ y, ρ y ∂riemannianVolumeMeasure I N g := by
      have he := comparisonKernelDensity_mass q g Φ ρ hρ MeasurableSet.univ
      have hrange : range (Φ : M → N) = univ := Φ.surjective.range_eq
      simpa only [image_univ, hrange, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] using he
    _ ≤ 1 := hmass

omit [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
/-- The restriction of an actual kernel to an arbitrary open comparison image
has mass at most one, measured in the actual restricted Riemannian metric. -/
theorem kernel_density_restrictOpen_mass_le_one
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (ρ : M → ℝ≥0∞)
    (hmass : ∫⁻ x, ρ x ∂riemannianVolumeMeasure I M g ≤ 1) :
    let : SigmaCompactSpace U := by
      let : SecondCountableTopology H := I.secondCountableTopology
      let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
      let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
      let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
      infer_instance
    ∫⁻ x : U, ρ x ∂riemannianVolumeMeasure I U (g.restrictOpen U) ≤ 1 := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : SigmaCompactSpace U := inferInstance
  have he := setLIntegral_restrictOpen g U U.isOpen.measurableSet (Subset.rfl) ρ
  have hpre : (Subtype.val ⁻¹' (U : Set M) : Set U) = univ := by
    ext x
    simp only [mem_preimage, mem_univ, iff_true]
    exact x.property
  dsimp only at he ⊢
  rw [hpre, Measure.restrict_univ] at he
  exact he.trans_le ((setLIntegral_le_lintegral (U : Set M) ρ).trans hmass)

end RicciFlow.VolumeDichotomy
