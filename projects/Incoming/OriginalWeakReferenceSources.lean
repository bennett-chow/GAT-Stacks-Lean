/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeakReference
import OriginalSignedForcingSources

/-! # Continuity of the completed conjugate row in a fixed space -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- The reference field includes the moving volume ratio. The cost
tracks the last allowed proper time explicitly. -/
def nativeReferenceConjugateContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T B K m : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    0 ≤ B → 0 ≤ K → 0 ≤ m → IsFiniteMeasure (μ a) →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) →
    nativeFixedPoleHeat a T ν P →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    (∀ t ∈ Ico a T, ν t ≤ ENNReal.ofReal (K / (T - t) ^ m) • μ t) →
    ∀ b ∈ Ioo a T, let C := K / (T - b) ^ m * Real.exp (B * (T - a))
      ∃ v : ℝ → Lp ℝ 2 (μ a),
        (∀ t ∈ Icc a b, (∀ᵐ x ∂μ a, v t x ∈ Icc 0 C) ∧ ‖v t‖ ^ 2 ≤ C ∧
          (∀ f : M → ℝ, (∫ x, v t x * f x ∂μ a) = ∫ x, f x ∂ν t)) ∧
        ∀ h : Lp ℝ 2 (μ a), ContinuousOn (fun t => ⟪v t, h⟫_ℝ) (Icc a b)

open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

/-- On each proper prefix retain both the terminal-gap loss and the
factor from changing the physical volume. -/
theorem native_reference_conjugate {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeReferenceConjugateContract S := by
  intro hS a T B K m ν P μ hB hK hm hμ hR hν hslab hcap b hb C
  have hab := hb.1
  have hbt := hb.2
  have hsub : Icc a b ⊆ Ico a T := fun _ ht => ⟨ht.1, ht.2.trans_lt hbt⟩
  have hreg := (hslab a ⟨le_rfl, hab.trans hbt⟩ b hb).1.1
  have hpos : 0 < T - b := sub_pos.mpr hbt
  refine native_weak_reference (S.family.metric a) hμ (Icc a b) ν C
    (by unfold C; positivity) ?_ ?_
  · intro t ht
    refine ⟨hν.1 t (hsub ht), (hcap t (hsub ht)).trans ?_⟩
    let V := Real.exp (B * (T - a))
    have hd : μ t ≤ ENNReal.ofReal V • μ a := by
      rcases ht.1.eq_or_lt with e | h
      · rw [← e]
        have hV : 1 ≤ V :=
          Real.one_le_exp (mul_nonneg hB (sub_nonneg.mpr (hab.trans hbt).le))
        intro U
        rw [Measure.smul_apply, smul_eq_mul]
        exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr hV)
      exact regular_volume_bound S hS hB hreg hR ⟨h, (hsub ht).2⟩
    have hle : K / (T - t) ^ m ≤ K / (T - b) ^ m :=
      div_le_div_of_nonneg_left hK (by positivity)
        (Real.rpow_le_rpow hpos.le (sub_le_sub_left ht.2 T) hm)
    intro U
    have hh := hd U
    rw [Measure.smul_apply, smul_eq_mul] at hh
    unfold C
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle) hh
  · intro f hf
    have hy : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.2)
        (D.regular ×ˢ (univ : Set M)) := (f.contMDiff.comp contMDiff_snd).contMDiffOn
    exact (native_weak_conjugate S hS a T ν P hν hslab (fun _ => f)
      (tsupport (f : M → ℝ)) hy hf (fun _ => Subset.rfl)).2.mono hsub

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_reference_conjugate))

end DifferentialGeometry.PDE.RicciFlow
end
