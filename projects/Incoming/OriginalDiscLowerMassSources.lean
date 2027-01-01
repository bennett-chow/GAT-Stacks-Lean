/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLowerMass
import OriginalDiscNormalizedVolumeSources

/-! # Uniform mass across the whole thickened segment -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation
open scoped Matrix.Norms.Elementwise

/-- Positive patches can be different at the two endpoints.
The same mass bound works through the terminal class. -/
def nativeDiscSegmentMassContract (h : DifferentialForm II M 2) : Prop :=
  IsCompact (univ : Set M) → IsReal11 h → (∀ y, PosAt h y) →
  ∀ μ : Measure M, IsFiniteMeasure μ → μ.IsOpenPosMeasure →
    ∀ (ρ : ℝ) (A B : Form E M 2), 0 < ρ → IsReal11 A → IsReal11 B →
    (∀ y, SemiposAt A y) → (∀ y, SemiposAt B y) →
    (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt A y) →
    (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt B y) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
      let θ := (1 - s) • A + s • B + ε • h
      let L := ∫ y, volumeRatio θ h y ∂μ
      IsReal11 θ ∧ (∀ y, PosAt θ y) ∧ 0 < L ∧ 2 * δ ≤ L * ρ

/-- In each half of the segment retain half the corresponding
endpoint form. The choice is independent of the thickening. -/
theorem native_disc_segment_mass (h : Form E M 2) : nativeDiscSegmentMassContract h := by
  intro hc hh hp μ hμ ho ρ A B hρ ha hb ha' hb' hV hW
  obtain ⟨V, hVo, hVn, hv⟩ := hV
  obtain ⟨W, hWo, hWn, hw⟩ := hW
  let c := (1 / 2 : ℝ)
  have hpos : 0 < c := by norm_num [c]
  have hbase := native_disc_lower_mass h hc hh hp μ hμ ho
  obtain ⟨_, hi, hia⟩ := hbase (c • A) (isReal11_smul c ha)
    (fun x => semiposAt_smul hpos.le (ha' x))
    ⟨V, hVo, hVn, fun x hx => posAt_smul hpos (hv x hx)⟩
  obtain ⟨_, hj, hjb⟩ := hbase (c • B) (isReal11_smul c hb)
    (fun x => semiposAt_smul hpos.le (hb' x))
    ⟨W, hWo, hWn, fun x hx => posAt_smul hpos (hw x hx)⟩
  let m := min (∫ y, volumeRatio (c • A) h y ∂μ) (∫ y, volumeRatio (c • B) h y ∂μ)
  have hm : 0 < m := lt_min hi hj
  refine ⟨m * ρ / 2, half_pos (mul_pos hm hρ), ?_⟩
  intro s hs ε he θ L
  have hr := sub_nonneg.mpr hs.2
  have ht : IsReal11 θ :=
    isReal11_add (isReal11_add (isReal11_smul _ ha) (isReal11_smul _ hb)) (isReal11_smul _ hh)
  have hθ (x : M) : PosAt θ x := by
    intro v hv'
    change 0 < (1 - s) * A x ![v, J x v] + s * B x ![v, J x v] + ε * h x ![v, J x v]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg hr (ha' x v)) (mul_nonneg hs.1 (hb' x v)))
      (mul_pos he (hp x v hv'))
  have hn (x : M) : SemiposAt h x := by
    intro v
    by_cases hz : v = 0
    · subst v
      exact le_of_eq ((h x).map_coord_zero 0 rfl).symm
    exact (hp x v hz).le
  have hl : m ≤ L := by
    rcases le_total s c with hs' | hs'
    · refine (min_le_left _ _).trans (hia θ ht hθ ?_)
      intro x v
      have hd : c ≤ 1 - s := by unfold c at hs' ⊢; linarith only [hs']
      rw [form_sub_apply]
      change 0 ≤ (1 - s) * A x ![v, J x v] + s * B x ![v, J x v] +
        ε * h x ![v, J x v] - c * A x ![v, J x v]
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hd (ha' x v)).trans
        ((le_add_of_nonneg_right (mul_nonneg hs.1 (hb' x v))).trans
          (le_add_of_nonneg_right (mul_nonneg he.le (hn x v)))))
    refine (min_le_right _ _).trans (hjb θ ht hθ ?_)
    intro x v
    rw [form_sub_apply]
    change 0 ≤ (1 - s) * A x ![v, J x v] + s * B x ![v, J x v] +
      ε * h x ![v, J x v] - c * B x ![v, J x v]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hs' (hb' x v)).trans
      ((le_add_of_nonneg_left (mul_nonneg hr (ha' x v))).trans
        (le_add_of_nonneg_right (mul_nonneg he.le (hn x v)))))
  refine ⟨ht, hθ, hm.trans_le hl, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hl hρ.le]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_segment_mass))

end DifferentialGeometry.PDE.RicciFlow
end
