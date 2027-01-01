import IndexTheory.Geometry.WhitneyFormRestriction
import IndexTheory.Geometry.WhitneyAugmentedPairing
import IndexTheory.Analysis.VolterraParametrix

/-! # Kernel pairings with actual Whitney form restrictions -/
noncomputable section
open Set Filter MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BoundedContinuousFunction
namespace IndexTheory.Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (W : Whitney.Data E M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "FormsM" => DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
  DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 × DifferentialForm 𝓘(ℝ, E) M 4

/-- The augmented Whitney pairing against a restricted form is exactly its physical
set-integral pairing with the same ambient kernel. -/
theorem colPair_formRestriction4
    (Q : ℝ → M → M → (Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n))
    (Φ : FormsM) (t : ℝ) (y : K) (b : Whitney.FormFibre4 W.n) :
    Volterra.colPair (Measure.comap (Subtype.val : K → M)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g))
      (fun x : K => augPair W g x) (fun t (x y : K) => Q t x y)
      (W.formRestriction4 K Φ) t y b =
        ∫ x in K, fibrePair4 W g Φ x (Q t x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  rw [Volterra.colPair, ← integral_subtype_comap hK.isClosed.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => augPair_formVec4 W g x (Q t x y b) Φ

end IndexTheory.Collar
