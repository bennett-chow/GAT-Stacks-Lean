/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeTopology

/-! # Fixed-model coordinate charts for a covered spacetime locus -/
noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Geometry
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}

/-- Time first, followed by n spatial coordinates. -/
abbrev coveredSpacetimeModel (n : ℕ) :=
  𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))

/-- A spatial dimension cast leaves the physical-time coordinate unchanged. -/
def coveredSpacetimeCast {m n : ℕ} (h : m = n) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)).toContinuousLinearEquiv

@[simp] theorem coveredSpacetimeCast_fst {m n : ℕ} (h : m = n)
    (z : ℝ × EuclideanSpace ℝ (Fin m)) : (coveredSpacetimeCast h z).1 = z.1 := rfl

theorem contMDiff_coveredSpacetimeCast {m n : ℕ} (h : m = n) :
    ContMDiff (coveredSpacetimeModel m) (coveredSpacetimeModel n) ∞
      (coveredSpacetimeCast h) :=
  (coveredSpacetimeCast h).contDiff.contMDiff

theorem contMDiff_coveredSpacetimeCast_symm {m n : ℕ} (h : m = n) :
    ContMDiff (coveredSpacetimeModel n) (coveredSpacetimeModel m) ∞
      (coveredSpacetimeCast h).symm :=
  (coveredSpacetimeCast h).symm.contDiff.contMDiff

namespace SpacetimeChart
variable {A : Set (SpacetimeChart I X time)} {n : ℕ}

/-- An actual interior product chart onto its open range in the covered locus. -/
def coveredPartialHomeomorph (φ : SpacetimeChart I X time) (hφ : φ ∈ A)
    (hn : φ.dim = n) [Nonempty (φ.interiorTimeDomain × φ.Carrier)] :
    OpenPartialHomeomorph (φ.interiorTimeDomain × φ.Carrier) (CoveredSpacetime A n) :=
  (φ.isOpenEmbedding_toCoveredSpacetime hφ hn).toOpenPartialHomeomorph _

@[simp] theorem coe_coveredPartialHomeomorph (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) [Nonempty (φ.interiorTimeDomain × φ.Carrier)] :
    ⇑(φ.coveredPartialHomeomorph hφ hn) = φ.toCoveredSpacetime hφ hn := rfl

@[simp] theorem coveredPartialHomeomorph_source (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) [Nonempty (φ.interiorTimeDomain × φ.Carrier)] :
    (φ.coveredPartialHomeomorph hφ hn).source = univ := rfl

@[simp] theorem coveredPartialHomeomorph_target (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) [Nonempty (φ.interiorTimeDomain × φ.Carrier)] :
    (φ.coveredPartialHomeomorph hφ hn).target = range (φ.toCoveredSpacetime hφ hn) :=
  IsOpenEmbedding.toOpenPartialHomeomorph_target _ _

@[simp] theorem coveredPartialHomeomorph_symm_apply_toCovered (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) [Nonempty (φ.interiorTimeDomain × φ.Carrier)]
    (p : φ.interiorTimeDomain × φ.Carrier) :
    (φ.coveredPartialHomeomorph hφ hn).symm (φ.toCoveredSpacetime hφ hn p) = p :=
  (φ.isOpenEmbedding_toCoveredSpacetime hφ hn).toOpenPartialHomeomorph_left_inv _

theorem toCovered_coveredPartialHomeomorph_symm_apply (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) [Nonempty (φ.interiorTimeDomain × φ.Carrier)]
    {z : CoveredSpacetime A n} (hz : z ∈ range (φ.toCoveredSpacetime hφ hn)) :
    φ.toCoveredSpacetime hφ hn ((φ.coveredPartialHomeomorph hφ hn).symm z) = z :=
  (φ.isOpenEmbedding_toCoveredSpacetime hφ hn).toOpenPartialHomeomorph_right_inv _ hz

/-- Fixed-model coordinates of the actual product chart. -/
def coveredSpacetimeChart (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p : φ.interiorTimeDomain × φ.Carrier) :
    OpenPartialHomeomorph (CoveredSpacetime A n) (ℝ × EuclideanSpace ℝ (Fin n)) :=
  haveI : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  (φ.coveredPartialHomeomorph hφ hn).symm ≫ₕ
    ((chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin φ.dim))) p) ≫ₕ
      (coveredSpacetimeCast hn).toHomeomorph.toOpenPartialHomeomorph)

theorem mem_coveredSpacetimeChart_source (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) (p : φ.interiorTimeDomain × φ.Carrier) :
    φ.toCoveredSpacetime hφ hn p ∈ (φ.coveredSpacetimeChart hφ hn p).source := by
  have : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  rw [coveredSpacetimeChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_source,
    coveredPartialHomeomorph_target]
  refine ⟨mem_range_self p, ?_, ?_⟩
  · rw [coveredPartialHomeomorph_symm_apply_toCovered]
    exact mem_chart_source _ p
  · simp

theorem coveredSpacetimeChart_apply_toCovered (φ : SpacetimeChart I X time)
    (hφ : φ ∈ A) (hn : φ.dim = n) (p q : φ.interiorTimeDomain × φ.Carrier) :
    φ.coveredSpacetimeChart hφ hn p (φ.toCoveredSpacetime hφ hn q) =
      coveredSpacetimeCast hn (chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin φ.dim))) p q) := by
  have : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  simp only [coveredSpacetimeChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    coveredPartialHomeomorph_symm_apply_toCovered]
  rfl
end SpacetimeChart
end RicciFlow.Geometry
