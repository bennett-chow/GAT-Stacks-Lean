/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OpenDensityTransfer
import OpenMoment

/-! # One fixed Sobolev density on the outgoing resolution -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (N M : Type) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

local notation "II" => 𝓘(ℝ, E)

set_option maxHeartbeats 1400000 in
-- Keep the two different Borel spaces and the restrictions explicit.
/-- The pullback of the incoming ceiling has a higher moment upstairs,
using only the reference volume comparison on the common open. -/
theorem resolution_moment : ResolutionMoment E N M := by
  classical
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro Y _ ι emb h m hm hp θ higher D Ω _ _
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  intro b H q V major
  obtain ⟨C, hC, bound⟩ := major
  obtain ⟨f, p, hf, pf, hpow, int, eq⟩ := higher
  let τ := adaptedVolume h m
  let u := (Subtype.val : D → N)
  let ρ := adaptedVolume (h.restrictOpen D) (fun x : D => m x)
  have sub : MeasurableEmbedding u := D.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have mb : MeasurableEmbedding (b : Ω → D) := b.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have mq : MeasurableEmbedding q := emb.comp (sub.comp mb)
  have back : (ρ.map b.symm).map q ≤ θ.withDensity (fun y => ENNReal.ofReal (f y)) := by
    have label : q ∘ (b.symm : D → Ω) = ι ∘ u := by
      funext x
      simp only [Function.comp_apply, q, b.apply_symm_apply, u]
    have restricted : ρ = τ.comap u := adaptedVolume_restrictOpen D h m
    rw [Measure.map_map mq.measurable b.symm.continuous.measurable, label, ← eq,
      ← Measure.map_map emb.measurable sub.measurable, restricted, sub.map_comap]
    exact Measure.map_mono_of_aemeasurable Measure.restrict_le_self emb.measurable.aemeasurable
  obtain ⟨w, cw, pw, density⟩ := open_density_transfer b (h.restrictOpen D)
    (fun x : D => m x) (hm.comp continuous_subtype_val) (fun x => hp x) (H.restrictOpen Ω)
  have : SigmaFinite V := riemannianVolumeMeasure_sigmaFinite _
  have moment := open_moment V q mq w cw.measurable (fun x => (pw x).le) θ C hC bound
    f p hf pf hpow int (by rw [density]; exact back)
  let W := fun y : M => if hy : y ∈ Ω then w ⟨y, hy⟩ else 0
  have inside : (fun x : Ω => W x) = w := funext fun x => dite_eq_left x.property
  have outside : ∀ x ∉ Ω, W x = 0 := fun x hx => dite_eq_right hx
  have full : MemLp W (ENNReal.ofReal p) (riemannianVolumeMeasure II M H) := by
    have he : (Ω : Set M).indicator W = W := by
      funext y
      by_cases hy : y ∈ Ω
      · exact Set.indicator_of_mem hy W
      · exact (Set.indicator_of_notMem hy W).trans (outside y hy).symm
    rw [← he, memLp_indicator_iff_restrict Ω.isOpen.measurableSet,
      ← map_riemannianVolumeMeasure_restrictOpen H Ω]
    apply Ω.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.memLp_map_measure_iff.mpr
    change MemLp (fun x : Ω => W x) _ _
    rw [inside]
    exact moment
  refine ⟨W, p, hpow, full, inside.symm ▸ cw, ?_, outside, ?_⟩
  · intro x
    exact (congrFun inside x).symm ▸ pw x
  intro μ ν
  have eν : ν = μ.map b.symm := by
    unfold ν
    simp_rw [show ∀ x : Ω, W x = w x from congrFun inside]
    exact density
  refine ⟨eν, ?_⟩
  intro g c _ fin dom
  rw [eν, ← Measure.map_smul _ b.symm.continuous.measurable.aemeasurable]
  refine ⟨Measure.isFiniteMeasure_map _ _, ?_⟩
  filter_upwards [dom] with t ht
  rw [riemannianVolumeMeasure_pullback_cross]
  exact Measure.map_mono_of_aemeasurable ht b.symm.continuous.measurable.aemeasurable

end MMPCheck.Projective
