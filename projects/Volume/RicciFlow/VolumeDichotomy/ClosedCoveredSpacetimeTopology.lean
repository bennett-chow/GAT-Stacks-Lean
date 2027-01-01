/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Spacetime.Basic

/-! # The actual interior locus covered by a fixed-dimensional product atlas

The model dimension n is spatial; physical time remains an additional real
coordinate. No assertion is made that the chosen charts cover the ambient space.
-/
noncomputable section
open Set Filter Topology Manifold
open TopologicalSpace
open scoped Manifold ContDiff
namespace RicciFlow.Geometry
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}

/-- The interior physical-time points covered by chosen n-dimensional charts. -/
def CoveredSpacetime (A : Set (SpacetimeChart I X time)) (n : ℕ) : Type u :=
  {x : X // time x ∈ interior I ∧
    ∃ φ ∈ A, φ.dim = n ∧ x ∈ range φ}

namespace CoveredSpacetime
variable {A : Set (SpacetimeChart I X time)} {n : ℕ}
instance instTopologicalSpace : TopologicalSpace (CoveredSpacetime A n) :=
  instTopologicalSpaceSubtype
@[coe] def val (z : CoveredSpacetime A n) : X := Subtype.val z
instance instCoeOut : CoeOut (CoveredSpacetime A n) X := ⟨val⟩
theorem val_injective : Function.Injective (val : CoveredSpacetime A n → X) :=
  Subtype.val_injective
theorem isEmbedding_val : IsEmbedding (val : CoveredSpacetime A n → X) :=
  IsEmbedding.subtypeVal
theorem continuous_val : Continuous (val : CoveredSpacetime A n → X) :=
  continuous_subtype_val
instance instT2Space [T2Space X] : T2Space (CoveredSpacetime A n) :=
  isEmbedding_val.t2Space
instance instSecondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (CoveredSpacetime A n) :=
  isEmbedding_val.secondCountableTopology
/-- The literal physical clock restricted to the covered locus. -/
def clock (z : CoveredSpacetime A n) : ℝ := time z.val
theorem clock_eq (z : CoveredSpacetime A n) : clock z = time z.val := rfl
theorem clock_mem_interior (z : CoveredSpacetime A n) : clock z ∈ interior I := z.2.1
theorem exists_mem_range (z : CoveredSpacetime A n) :
    ∃ φ ∈ A, φ.dim = n ∧ z.val ∈ range φ := z.2.2
end CoveredSpacetime

namespace SpacetimeChart
/-- The globally open, boundaryless physical-time domain of a product chart. -/
def interiorTimeDomain (φ : SpacetimeChart I X time) : Opens ℝ :=
  ⟨interior φ.times, isOpen_interior⟩

/-- The original chart on its interior time domain, with time first. -/
def interiorChartMap (φ : SpacetimeChart I X time)
    (p : φ.interiorTimeDomain × φ.Carrier) : X :=
  φ (p.2, ⟨p.1, interior_subset p.1.2⟩)

theorem time_interiorChartMap (φ : SpacetimeChart I X time)
    (p : φ.interiorTimeDomain × φ.Carrier) :
    time (φ.interiorChartMap p) = (p.1 : ℝ) :=
  φ.time_apply _

/-- Restricting an actual product chart to its interior physical times preserves
its open embedding into the actual ambient topology. -/
theorem isOpenEmbedding_interiorChartMap (φ : SpacetimeChart I X time) :
    IsOpenEmbedding φ.interiorChartMap := by
  let inc : φ.interiorTimeDomain → φ.times := inclusion interior_subset
  have hi : IsOpenEmbedding inc :=
    IsOpenEmbedding.inclusion interior_subset
      (isOpen_interior.preimage continuous_subtype_val)
  exact φ.isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap hi).comp
      (Homeomorph.prodComm φ.interiorTimeDomain φ.Carrier).isOpenEmbedding)

variable {A : Set (SpacetimeChart I X time)} {n : ℕ}
/-- An actual chosen product chart as a map into the covered locus. -/
def toCoveredSpacetime (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p : φ.interiorTimeDomain × φ.Carrier) : CoveredSpacetime A n :=
  ⟨φ.interiorChartMap p, by
    rw [φ.time_interiorChartMap p]
    exact interior_mono φ.times_subset p.1.2,
    φ, hφ, hn, (p.2, ⟨p.1, interior_subset p.1.2⟩), rfl⟩

@[simp] theorem val_toCoveredSpacetime (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) (p : φ.interiorTimeDomain × φ.Carrier) :
    (φ.toCoveredSpacetime hφ hn p).val = φ.interiorChartMap p := rfl

@[simp] theorem clock_toCoveredSpacetime (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) (p : φ.interiorTimeDomain × φ.Carrier) :
    CoveredSpacetime.clock (φ.toCoveredSpacetime hφ hn p) = (p.1 : ℝ) :=
  φ.time_interiorChartMap p

theorem continuous_toCoveredSpacetime (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) : Continuous (φ.toCoveredSpacetime hφ hn) :=
  φ.isOpenEmbedding_interiorChartMap.continuous.subtype_mk
    (fun p => (φ.toCoveredSpacetime hφ hn p).property)

/-- Each prescribed product chart is an open embedding into the covered locus. -/
theorem isOpenEmbedding_toCoveredSpacetime (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) : IsOpenEmbedding (φ.toCoveredSpacetime hφ hn) := by
  have he : IsEmbedding (CoveredSpacetime.val ∘ φ.toCoveredSpacetime hφ hn) :=
    φ.isOpenEmbedding_interiorChartMap.isEmbedding
  refine ⟨he.of_comp (φ.continuous_toCoveredSpacetime hφ hn)
    CoveredSpacetime.continuous_val, ?_⟩
  have ho := φ.isOpenEmbedding_interiorChartMap.isOpen_range.preimage
    (CoveredSpacetime.continuous_val (A := A) (n := n))
  convert ho using 1
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, Subtype.ext hp⟩
end SpacetimeChart

namespace CoveredSpacetime
variable {A : Set (SpacetimeChart I X time)} {n : ℕ}

/-- The specified interior chart maps cover exactly the defined locus. -/
theorem exists_eq_toCoveredSpacetime (z : CoveredSpacetime A n) :
    ∃ (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
      (p : φ.interiorTimeDomain × φ.Carrier), φ.toCoveredSpacetime hφ hn p = z := by
  obtain ⟨φ, hφ, hn, ⟨⟨y, t⟩, ht⟩⟩ := z.exists_mem_range
  have htime : time z.val = (t : ℝ) := φ.time_eq_of_apply_eq ht
  have htI : (t : ℝ) ∈ interior I := by
    rw [← htime]
    exact z.2.1
  have hfilter : 𝓝[I] (t : ℝ) = 𝓝 (t : ℝ) :=
    nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp htI)
  have hnt : φ.times ∈ 𝓝 (t : ℝ) := by
    simpa only [hfilter] using φ.times_mem_nhdsWithin t t.2
  have hti : (t : ℝ) ∈ interior φ.times := mem_interior_iff_mem_nhds.mpr hnt
  exact ⟨φ, hφ, hn, (⟨t, hti⟩, y), Subtype.ext ht⟩

/-- The covered locus is genuinely open in the actual ambient topology. -/
theorem isOpen_range_val : IsOpen (range (val : CoveredSpacetime A n → X)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, rfl⟩
  obtain ⟨φ, hφ, hn, p, hp⟩ := z.exists_eq_toCoveredSpacetime
  have hz : z.val ∈ range φ.interiorChartMap :=
    ⟨p, congrArg CoveredSpacetime.val hp⟩
  apply mem_of_superset (φ.isOpenEmbedding_interiorChartMap.isOpen_range.mem_nhds hz)
  rintro _ ⟨q, rfl⟩
  exact ⟨φ.toCoveredSpacetime hφ hn q, rfl⟩

/-- Inclusion of the chosen covered locus is an open embedding, not a change
of the native topology. -/
theorem isOpenEmbedding_val : IsOpenEmbedding (val : CoveredSpacetime A n → X) :=
  ⟨isEmbedding_val, isOpen_range_val⟩
end CoveredSpacetime
end RicciFlow.Geometry
