/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.FrobeniusMetric
import RicciFlow.Analysis.Matrix.PolarPath

/-! # Polar decomposition valued in the actual orthogonal Lie group

The map is smoothly defined on the invertible locus and is assigned the identity
elsewhere. Every local smoothness statement retains its invertibility hypothesis.
-/

noncomputable section
open Filter Function Manifold Set
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology

namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The canonical polar factor as a Euclidean linear isometry, on invertible
matrices; the value elsewhere is the identity. -/
def polarIsometry (A : Matrix n n ℝ) : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n := by
  classical
  exact if h : IsUnit A then orthogonalLinearIsometryEquiv ⟨polarFactor A,
    polarFactor_mem_orthogonalGroup h⟩ else 1

@[simp]
theorem polarIsometry_toCLM {A : Matrix n n ℝ} (hA : IsUnit A) :
    (polarIsometry A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      euclideanCLMEquiv (polarFactor A) := by
  simp [polarIsometry, hA]

/-- Smoothness of the polar factor in the pinned orthogonal-group manifold. -/
theorem contMDiffAt_polarIsometry {A : Matrix n n ℝ} (hA : IsUnit A) :
    ContMDiffAt 𝓘(ℝ, Matrix n n ℝ)
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      ∞ polarIsometry A := by
  apply LinearIsometryEquiv.contMDiffAt_iff.mpr
  have h := (euclideanCLMEquiv (n := n)).toContinuousLinearMap.contMDiff.contMDiffAt.comp A
    (contDiffAt_polarFactor hA).contMDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [Units.isOpen.mem_nhds hA] with B hB
  exact polarIsometry_toCLM hB

@[simp]
theorem frobeniusCoordinates_polarIsometry {A : Matrix n n ℝ} (hA : IsUnit A) :
    LinearIsometryEquiv.frobeniusCoordinates (polarIsometry A) =
      frobeniusEuclideanEquiv (polarFactor A) := by
  simp only [polarIsometry, dite_eq_left hA,
    LinearIsometryEquiv.frobeniusCoordinates_orthogonalLinearIsometryEquiv]

/-- A global isometry-valued extension of the polar-corrected segment. -/
def polarIsometrySegment (R A : Matrix n n ℝ) (t : ℝ) :
    EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
  polarIsometry (R + t • (A - R))

theorem contMDiffAt_polarIsometrySegment {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ)
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      ∞ (polarIsometrySegment R A) t :=
  (contMDiffAt_polarIsometry (isUnit_segment_of_near_orthogonal hR hδ hnear ht)).comp t
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).contMDiffAt

@[simp]
theorem polarIsometrySegment_zero {R : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    polarIsometrySegment R A 0 = orthogonalLinearIsometryEquiv ⟨R, hR⟩ := by
  rw [polarIsometrySegment, zero_smul, add_zero, polarIsometry,
    dite_eq_left (Unitary.isUnit_coe (U := ⟨R, hR⟩))]
  congr 1
  exact Subtype.ext (polarFactor_eq_self hR)

@[simp]
theorem polarIsometrySegment_one (R A : Matrix n n ℝ) :
    polarIsometrySegment R A 1 = polarIsometry A := by
  simp only [polarIsometrySegment, one_smul, add_sub_cancel]

/-- Near any unit-interval point the intrinsic path has exactly the already
estimated matrix polar-segment coordinates. -/
theorem frobeniusCoordinates_polarIsometrySegment_eventuallyEq {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (LinearIsometryEquiv.frobeniusCoordinates ∘ polarIsometrySegment R A) =ᶠ[𝓝 t]
      (frobeniusEuclideanEquiv (n := n) ∘ polarSegment R A) := by
  have hu := isUnit_segment_of_near_orthogonal hR hδ hnear ht
  have hc : ContinuousAt (fun s : ℝ => R + s • (A - R)) t := by fun_prop
  filter_upwards [hc.eventually (Units.isOpen.mem_nhds hu)] with s hs
  exact frobeniusCoordinates_polarIsometry hs

end Matrix
