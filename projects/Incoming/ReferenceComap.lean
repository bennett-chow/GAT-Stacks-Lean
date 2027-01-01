/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AmbientCeilingInputs

/-! # Pull back the marked reference volume to the second open -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

open ComplexManifold.PotentialCurrent DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

variable {N M : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

/-- Restrict the first volume before changing coordinates. The map into
the target needs to be a measurable embedding only on the first open. -/
theorem reference_comap {Y : Type*} [MeasurableSpace Y] {ι : N → Y}
    (hi : MeasurableEmbedding ι) (D : TopologicalSpace.Opens N) (Ω : TopologicalSpace.Opens M)
    [SigmaCompactSpace D] [SigmaCompactSpace Ω] (b : Ω ≃ₘ⟮II, II⟯ D)
    (k : SmoothRiemannianMetric II N) (F : ENNReal) :
    ((F • riemannianVolumeMeasure II N k).map ι).comap (fun x : Ω => ι (b x).val) =
      F • riemannianVolumeMeasure II Ω (Diffeomorph.pullbackMetricCross (k.restrictOpen D) b) := by
  have hj : Topology.IsOpenEmbedding (Subtype.val : D → N) :=
    D.isOpen.isOpenEmbedding_subtypeVal
  have mj : MeasurableEmbedding (Subtype.val : D → N) := hj.measurableEmbedding
  have eq : riemannianVolumeMeasure II D (k.restrictOpen D) =
      (riemannianVolumeMeasure II N k).comap (Subtype.val : D → N) := by
    rw [← mj.comap_map (riemannianVolumeMeasure II D (k.restrictOpen D)),
      map_riemannianVolumeMeasure_restrictOpen k D]
    ext s hs
    rw [mj.comap_apply, mj.comap_apply, Measure.restrict_apply (mj.measurableSet_image.mpr hs),
      inter_eq_left.mpr (fun _ hy => by obtain ⟨x, -, rfl⟩ := hy; exact x.property)]
  let e := b.toHomeomorph.toMeasurableEquiv
  have hb : MeasurableEmbedding (b : Ω → D) := e.measurableEmbedding
  have he (μ : Measure D) : μ.map b.symm = μ.comap b := e.map_symm
  change Measure.comap ((ι ∘ (Subtype.val : D → N)) ∘ b) _ = _
  rw [← Measure.comap_comap (fun _ hs => hb.measurableSet_image.mpr hs)
        (hi.comp mj).injective (fun _ hs => (hi.comp mj).measurableSet_image.mpr hs),
      ← Measure.comap_comap (fun _ hs => mj.measurableSet_image.mpr hs)
        hi.injective (fun _ hs => hi.measurableSet_image.mpr hs),
      hi.comap_map, Measure.comap_smul, ← eq, Measure.comap_smul,
      ← he, riemannianVolumeMeasure_pullback_cross]

end MMPCheck.Projective
end
