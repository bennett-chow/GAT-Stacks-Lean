/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ComparisonSobolev
import InitialSegmentInputs

/-! # Use the midpoint of the same class segment -/

open Set Filter MeasureTheory Manifold Bundle
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


open DifferentialGeometry.DifferentialForm

/-- Move the endpoint to the midpoint, multiplying the correction by
one half and retaining the metrics and the unmodified physical times. -/
theorem initial_segment_sobolev (h : SmoothRiemannianMetric II M) :
    InitialSegmentSobolev h := by
  intro hh Ω _ hne hfull W p hp hw hwc hwpos A B ha hb hsa hsb hV
    g χ F U b T hT hinit ε hε trace hkg j R hend hω poles hdom
  let C := (1 / 2 : ℝ) • (A + B)
  have hc : IsClosedReal11 C := by
    refine ⟨?_, isReal11_smul _ (isReal11_add ha.2 hb.2)⟩
    rw [show C = _ from rfl, exteriorDerivative_smul, exteriorDerivative_add, ha.1, hb.1,
      add_zero, smul_zero]
  have hs (x : M) : SemiposAt C x :=
    semiposAt_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) (semiposAt_add (hsa x) (hsb x))
  have hpos : ∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt C y := by
    obtain ⟨V, ho, hn, hq⟩ := hV
    refine ⟨V, ho, hn, ?_⟩
    intro y hy v hv
    unfold C
    rw [form_smul_apply, form_add_apply]
    exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (hq y hy v hv) (hsb y v))
  have sub : Ioo 0 (T / 2) ⊆ Ioo 0 T := Ioo_subset_Ioo_right (half_le_self hT.le)
  let b' := (1 / 2 : ℝ) • b
  refine comparison_sobolev h hh Ω hne hfull W p hp hw hwc hwpos A C ha hc hsa hs hV hpos
    g χ F U b' (T / 2) (half_pos hT) hinit ε hε trace (fun t ht => hkg t (sub ht)) ?_
    (fun t ht => hω t (sub ht)) (fun t ht => poles t (sub ht)) hdom
  have corr : manifoldDdc J (b' ∘ j) (b'.contMDiff.comp contMDiff_subtype_val) =
      (1 / 2 : ℝ) • manifoldDdc J (b ∘ j) (b.contMDiff.comp contMDiff_subtype_val) :=
    manifoldDdc_smul J _ (b.contMDiff.comp contMDiff_subtype_val)
      (b'.contMDiff.comp contMDiff_subtype_val)
  change R C = R A + _ + _
  have pull : R C = (1 / 2 : ℝ) • (R A + R B) := by
    unfold C R
    rw [pullback_smul, pullback_add]
  rw [pull, hend, corr]
  module

end MMPCheck.Projective
