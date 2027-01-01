/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume

/-! # Volume of a finite Riemannian covering

A smooth isometric sheet preserves the volume of each Borel subset of its base.
Adding the disjoint sheets and gluing the local identities computes the
pushforward measure, including on nonorientable manifolds.
-/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.FiniteCoverVolume

open Set Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : Opens M) : MeasurableSpace U := borel U
private local instance (U : Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : Opens N) : MeasurableSpace V := borel V
private local instance (V : Opens N) : BorelSpace V := ⟨rfl⟩

/-- A sheet on which the projection restricts to an isometric diffeomorphism
has the same Riemannian measure as its base on corresponding Borel subsets. -/
theorem sheet_preimage_volume (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (π : N → M) (hπ : Continuous π)
    (U : Opens M) (V : Opens N) (e : V ≃ₘ⟮I, I⟯ U)
    (hmap : ∀ z : V, (e z : M) = π z)
    (hmetric : h.restrictOpen V = Diffeomorph.pullbackMetric (g.restrictOpen U) e)
    (B : Set M) (hB : MeasurableSet B) (hBU : B ⊆ U) :
    riemannianVolumeMeasure I N h (π ⁻¹' B ∩ (V : Set N)) =
      riemannianVolumeMeasure I M g B := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  let A := π ⁻¹' B ∩ (V : Set N)
  have hA : MeasurableSet A := (hπ.measurable hB).inter V.isOpen.measurableSet
  have hsheet := riemannianVolumeMeasure_restrictOpen_preimage_of_subset h V hA inter_subset_right
  rw [← hsheet, hmetric, riemannianVolumeMeasure_pullback]
  rw [Measure.map_apply e.symm.continuous.measurable (continuous_subtype_val.measurable hA)]
  have hpre : ⇑e.symm ⁻¹' (Subtype.val ⁻¹' A) = (Subtype.val : U → M) ⁻¹' B := by
    ext z
    change (π (e.symm z) ∈ B ∧ ↑(e.symm z) ∈ (V : Set N)) ↔ (z : M) ∈ B
    rw [← hmap, e.apply_symm_apply]
    simp only [Subtype.coe_prop, and_true]
  rw [hpre]
  exact riemannianVolumeMeasure_restrictOpen_preimage_of_subset g U hB hBU
-- End of sheet_preimage_volume

/-- For a Riemannian covering with exactly d isometric sheets over each member
of a countable open cover, the pushforward volume is d times base volume. -/
theorem pushforward_volume_of_finite_cover {J : Type*} [Countable J] (d : ℕ)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (π : N → M) (hπ : Continuous π) (U : J → Opens M)
    (hcover : (⋃ j, (U j : Set M)) = univ) (V : J → Fin d → Opens N)
    (htiles : ∀ j, π ⁻¹' (U j : Set M) = ⋃ k, (V j k : Set N))
    (hdisj : ∀ j, Pairwise fun k l => Disjoint (V j k : Set N) (V j l : Set N))
    (e : ∀ j k, (V j k) ≃ₘ⟮I, I⟯ (U j))
    (hmap : ∀ j k (z : V j k), (e j k z : M) = π z)
    (hmetric : ∀ j k, h.restrictOpen (V j k) =
      Diffeomorph.pullbackMetric (g.restrictOpen (U j)) (e j k)) :
    Measure.map π (riemannianVolumeMeasure I N h) =
      (d : ℝ≥0∞) • riemannianVolumeMeasure I M g := by
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro j
  ext1 B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    Measure.map_apply hπ.measurable (hB.inter (U j).isOpen.measurableSet),
    Measure.smul_apply, smul_eq_mul]
  let C := B ∩ (U j : Set M)
  let tiles := fun k : Fin d => π ⁻¹' C ∩ (V j k : Set N)
  have hC : MeasurableSet C := hB.inter (U j).isOpen.measurableSet
  have hsplit : π ⁻¹' C = ⋃ k, tiles k := by
    ext z
    constructor
    · intro hz
      have hu : z ∈ π ⁻¹' (U j : Set M) := hz.2
      rw [htiles] at hu
      obtain ⟨k, hk⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨k, hz, hk⟩
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact hk.1
  have hd : Pairwise (Disjoint on tiles) := fun k l hkl =>
    (hdisj j hkl).mono inter_subset_right inter_subset_right
  have hm (k : Fin d) : MeasurableSet (tiles k) :=
    (hπ.measurable hC).inter (V j k).isOpen.measurableSet
  have heach (k : Fin d) : riemannianVolumeMeasure I N h (tiles k) =
      riemannianVolumeMeasure I M g C :=
    sheet_preimage_volume g h π hπ (U j) (V j k) (e j k) (hmap j k) (hmetric j k)
      C hC inter_subset_right
  change riemannianVolumeMeasure I N h (π ⁻¹' C) = (d : ℝ≥0∞) * riemannianVolumeMeasure I M g C
  rw [hsplit, measure_iUnion hd hm]
  simp [heach, tsum_fintype, nsmul_eq_mul]
-- End of pushforward_volume_of_finite_cover

end RicciFlow.FiniteCoverVolume
