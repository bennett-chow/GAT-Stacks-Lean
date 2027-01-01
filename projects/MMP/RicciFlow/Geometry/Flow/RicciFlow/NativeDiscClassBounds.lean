/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLowerMass

/-! # Uniform upper class bound and exact open restriction -/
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

/-- The reference metric is recovered from its own form.
Choose the upper bound before time and the thickening. -/
def nativeDiscClassBoundsContract (h : SmoothRiemannianMetric II M) : Prop :=
  let H := canonicalFundamentalForm h
  IsCompact (univ : Set M) → CanonicalKahlerPotential.IsKahler h →
  IsReal11 H ∧ (∀ x, PosAt H x) ∧
  (∀ (h₁ : IsReal11 H) (h₂ : ∀ x, PosAt H x),
    metricOfPositiveReal11Form J H canonicalRealTangentJ_sq h₁ h₂ = h) ∧
  ∀ A B : Form E M 2, IsClosedReal11 A → IsClosedReal11 B →
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ t ∈ Icc 0 T,
    let θ := (1 - t / T) • A + (t / T) • B
    (∀ ε ∈ Icc (0 : ℝ) 1, (∀ x, SemiposAt (C • H - (θ + ε • H)) x) ∧
      DifferentialForm.exteriorDerivative (θ + ε • H) = 0) ∧
    ∀ Ω : TopologicalSpace.Opens M,
      let P := fun R : Form E M 2 => DifferentialForm.pullback (Subtype.val : Ω → M)
        contMDiff_subtype_val R
      ∀ χ : Form E Ω 2, P A + T • χ = P B → P θ = P A + t • χ

open DifferentialGeometry.DifferentialForm
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

omit [T2Space M] [SigmaCompactSpace M] in
/-- Recover the same reference metric and dominate each thickened
class by the maximum of the two endpoint constants plus one. -/
theorem native_disc_class_bounds (h : SmoothRiemannianMetric II M) :
    nativeDiscClassBoundsContract h := by
  unfold nativeDiscClassBoundsContract
  intro H hc hh
  have hH := hermitian_reference h hh.1
  refine ⟨hH.1, ?_, ?_, ?_⟩
  · intro x v hv
    rw [show H = canonicalFundamentalForm h from rfl, canonicalFundamentalForm_apply h hh.1, hh.1]
    exact h.pos x v hv
  · intro h₁ h₂
    apply SmoothRiemannianMetric.ext_inner
    intro x u w
    refine (metricOfPositiveReal11Form_inner J H canonicalRealTangentJ_sq h₁ h₂ x u w).trans ?_
    rw [show H = canonicalFundamentalForm h from rfl, canonicalFundamentalForm_apply h hh.1, hh.1]
  intro A B ha hb
  obtain ⟨c, hc', _, hu⟩ := CompactMixedSquareBound.exists_compact_real11_domination h hh.1
    A ha.2 hc (fun x hx => (hx (mem_univ x)).elim)
  obtain ⟨d, _, _, hv⟩ := CompactMixedSquareBound.exists_compact_real11_domination h hh.1
    B hb.2 hc (fun x hx => (hx (mem_univ x)).elim)
  let C := max c d + 1
  have hC : 0 < C := add_pos (hc'.trans_le (le_max_left _ _)) one_pos
  refine ⟨C, hC, ?_⟩
  intro T hT t ht θ
  have hs := div_nonneg ht.1 hT.le
  have hr := sub_nonneg.mpr ((div_le_one hT).mpr ht.2)
  constructor
  · intro ε he
    constructor
    · intro x
      have hk : 0 ≤ C - ε - ((1 - t / T) * c + t / T * d) := by
        dsimp only [C]
        linarith only [he.2, mul_le_mul_of_nonneg_left (le_max_left c d) hr,
          mul_le_mul_of_nonneg_left (le_max_right c d) hs]
      rw [show C • H - (θ + ε • H) =
          ((1 - t / T) • (c • H - A) + (t / T) • (d • H - B)) +
            (C - ε - ((1 - t / T) * c + t / T * d)) • H by
        dsimp only [θ]
        module]
      exact semiposAt_add (semiposAt_add (semiposAt_smul hr (hu.2 x))
        (semiposAt_smul hs (hv.2 x))) (semiposAt_smul hk (hH.2 x))
    simp only [θ, H, exteriorDerivative_add, exteriorDerivative_smul, ha.1, hb.1, hh.2,
      smul_zero, zero_add]
  intro Ω P χ hχ
  dsimp only [P, θ] at hχ ⊢
  rw [pullback_add, pullback_smul, pullback_smul, ← hχ, smul_add (t / T), smul_smul,
    div_mul_cancel₀ _ hT.ne']
  module

end DifferentialGeometry.PDE.RicciFlow
end
