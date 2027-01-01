/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass

/-! # Unweighted volume on the same embeddings as the compact kernel masses -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] {d : ℕ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D]
  [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩

private local instance (U : Opens D) : MeasurableSpace U := borel U
private local instance (U : Opens D) : BorelSpace U := ⟨rfl⟩

/-- On each chart compact, the unweighted volumes of the actual images converge.
The maps and row sequence are those of the distinguished kernel comparison. -/
theorem RegularSliceComparison.tendsto_volume_on_compact
    {g : SmoothRiemannianMetric (𝓡 d) D} {p : D} {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ν : ℕ → Measure N} {limitMass : Set D → ℝ}
    (c : RegularSliceComparison g p G ν limitMass) (K : Set c.domain) (compact : IsCompact K) :
    Tendsto (fun i => (riemannianVolumeMeasure 𝓘(ℝ, E) N (G (c.seq i))).real (c.embed i '' K))
      atTop (𝓝 ((riemannianVolumeMeasure (𝓡 d) D g).real (Subtype.val '' K))) := by
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen (𝓡 d) c.domain.isOpen)
  let sequence i := localPullMetric (G (c.seq i)) (c.embed i) (c.localDiffeo i)
  have conv := tendsto_real_withDensity_on_isCompact (gs := sequence)
    (fun C hC => c.metric C hC 0) (w := fun _ _ => 1) (w' := fun _ => 1)
    (Eventually.of_forall fun _ => continuous_const)
    (tendsto_const_nhds.tendstoUniformly_const.tendstoLocallyUniformly)
    compact
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul] at conv
  have source (i : ℕ) := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (sequence i) (G (c.seq i)) (c.embed i) (c.localDiffeo i) (c.injective i)
    (fun x v w => localPullMetric_inner _ _ _ x v w) compact.measurableSet
  have target := riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    g c.domain (compact.image continuous_subtype_val).measurableSet
    (image_subset_iff.mpr fun x _ => x.property)
  rw [preimage_image_eq _ Subtype.val_injective] at target
  simpa only [Measure.real, source, target] using conv

end RicciFlow.VolumeDichotomy
