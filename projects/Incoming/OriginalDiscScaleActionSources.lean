/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscScaleAction
import OriginalDiscAdaptedPatchSources

/-! # Finite-cover action with arbitrary Levi constant -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SigmaCompactSpace M]

/-- Any finite Levi constant suffices. The chart comparison uses
the unscaled logarithm. Only the mixed term pays the scale loss. -/
def nativeDiscDivisorActionContract (h : SmoothRiemannianMetric II M) : Prop :=
  let B := canonicalFundamentalForm h
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler h → IsFiniteMeasure ν →
  ∀ (L : Sc) (C : ℝ), (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    0 ≤ C → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • B) →
  ∀ k : ℕ, Module.finrank ℂ E = k + 2 →
    ∀ A Z : Form E M 2, IsClosedReal11 A → IsClosedReal11 Z →
      (∀ x v, v ≠ 0 → 0 < A x ![v, J x v]) → IsSemipositive11 Z →
      ∀ H U : ℝ, 0 ≤ H → 0 ≤ U → IsSemipositive11 (H • B - (A + Z)) →
      ∀ {ι : Type*} [Fintype ι] (V : ι → Set M), (∀ p, ∃ i, p ∈ V i) →
        (∀ i, nativeDiscAdaptedPatch L h (A + Z) k (V i)) →
      ∃ K : ℝ, And (0 < K) (∀ {D : RealTimeInterval}
        (S : SolutionOn (I := II) (M := M) D) (a T : ℝ),
        IsSolutionOn S → 0 ≤ T → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
        let g := fun r => S.family.metric (a + r)
        (∀ r ∈ Icc 0 T, CanonicalKahlerPotential.IsKahler (g r) ∧
          ∃ (t : ℝ) (u : Sc), (t ∈ Ioo (0 : ℝ) 1) ∧ (∀ x, |u x| ≤ U) ∧
            canonicalFundamentalForm (g r) - ((1 - t) • A + t • Z) =
              manifoldDdc J u u.contMDiff) →
        let D₀ := 2 * ((k : ℝ) + 2) * (K + 4 * (1 + C) ^ 2 * U * ((k : ℝ) + 1) * H ^ k) *
          ν.real univ
        slabAction S a T (fun t => normGradSqFun (S.family.metric t) L) ∧
          (∫ r, ∫ x, normGradSqFun (g r) L x ∂riemannianVolumeMeasure II M (g r)
            ∂timeMeasure T) ≤ T * D₀)

open private closed_add from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence
open private eval_nonneg weak_positive from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

private lemma cancel_budget (T n C c K U V H : ℝ) (hc : (1 + C) * c = 1) :
    (1 + C) ^ 2 * (T * (2 * (n + 2) * (c ^ 2 * K + 4 * U * (n + 1) * H) * V)) =
      T * (2 * (n + 2) * (K + 4 * (1 + C) ^ 2 * U * (n + 1) * H) * V) := by
  calc
    _ = T * (2 * (n + 2) * (((1 + C) * c) ^ 2 * K +
        4 * (1 + C) ^ 2 * U * (n + 1) * H) * V) := by ring
    _ = _ := by rw [hc, one_pow, one_mul]

/-- Use the given cover on L and apply the affine action on cL.
The chart contribution cancels against the recovery factor. -/
theorem native_disc_divisor_action (h : SmoothRiemannianMetric II M) :
    nativeDiscDivisorActionContract h := by
  unfold nativeDiscDivisorActionContract
  intro B ν hh hν L C hk hc he k hd A Z ha hz hap hzs H U hH hU hm ι _ V hcov hv
  choose K hK hbound using fun i =>
    native_disc_adapted_patch L h (A + Z) k (V i) hh (closed_add _ _ ha hz) (hv i)
  have hs : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => (hK i).le
  have hbc : IsClosedReal11 B := ⟨hh.2, (hermitian_reference h hh.1).1⟩
  have hbp (x v) (h₀ : v ≠ 0) : 0 < B x ![v, J x v] := by
    rw [show B = canonicalFundamentalForm h from rfl, canonicalFundamentalForm_apply h hh.1, hh.1]
    exact h.pos x v h₀
  let c := (1 + C)⁻¹
  let f := c • L
  let R (u : Sc) : Form E M ((k + 2) * 2) := castForm (by omega)
    (wedge (formWedgePow (A + Z) (k + 1)) (differentialWedge u (manifoldDc J u u.contMDiff)))
  let P : Form E M ((k + 2) * 2) := castForm (by omega) (formWedgePow B (k + 2))
  let K₀ := 1 + ∑ i, K i
  have hk₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  obtain ⟨hp, h₁, h₂, hfk, hfe, hq, restore⟩ := native_disc_scale_action h L C hk hc he
  have bound (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E) (hb : IsComplexOriented b) (p : M) :
      let v := fun i => (b i : TangentSpace II p)
      R f p v ≤ c ^ 2 * K₀ * P p v := by
    intro v
    have eq : R f = (c ^ 2) • R L := hq (A + Z) (k + 1)
    rw [eq, mul_assoc]
    change c ^ 2 * R L p v ≤ _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    obtain ⟨i, hi⟩ := hcov p
    apply (hbound i b hb p hi).trans
    apply mul_le_mul_of_nonneg_right
    · exact (Finset.single_le_sum (f := K) (fun j _ => (hK j).le)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left one_pos.le)
    rw [formWedgePow, castForm_castForm]
    exact eval_nonneg _ b hb (weak_positive B hbc hbp)
      (PositiveCone.isStronglyPositive_formWedgePow B hbc.2 hbp (k + 1)) p
  refine ⟨K₀, hk₀, ?_⟩
  intro D S a T hS ht hr g hslice D₀
  obtain ⟨hi, hy⟩ := native_disc_affine_action h hh hν f (c * C) hfk h₁ h₂ hfe k hd
    A Z ha hz hap hzs H U (c ^ 2 * K₀) hH hU (by positivity) hm bound S a T hS ht hr hslice
  obtain ⟨hi', hy'⟩ := restore S a T _ hi hy
  refine ⟨hi', hy'.trans_eq ?_⟩
  exact cancel_budget T k C c K₀ U (ν.real univ) (H ^ k) (mul_inv_cancel₀ (by positivity))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_divisor_action))

end DifferentialGeometry.PDE.RicciFlow
end
