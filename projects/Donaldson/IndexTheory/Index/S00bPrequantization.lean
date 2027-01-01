import IndexTheory.Index.S00bTwistCurvature
import IndexTheory.Index.S00TwistReduction
import SpinCIndex.CanonicalDeterminant.Air.ProOriginalWholeChart
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Linter

/-!
# S00b (twisting) from prequantization

**Prequantization** (`Prequantization M`): every integral class `a ∈ H²(M; ℤ)` is represented by
a closed two-form `Ω` (in the sense `deRhamHom [Ω] = integralRealSmoothMap (1 ⊗ a)`, i.e. the
image of `a` in real smooth singular cohomology) that admits prequantum data
(`PrequantumData Ω κ`): a smooth circle cocycle `L` with local real one-forms `θ_k`,
`dθ_k = Ω`, `L_ab⁻¹ dL_ab = 2πi (θ_b - θ_a)`. Equivalently, `L` carries the unitary connection
`-2πi θ` with curvature `-2πi Ω`, so `c₁(L) = [(i/2π) F] = [Ω] = a` over `ℝ`. This is the classical
statement of Weil/Kostant; it mentions no spin-c object.

**Reduction.** `s00bInput_of_prequantization : Prequantization M → S00bInput o` (given a
fundamental class) and `allS00bInput_of_prequantization : AllPrequantization → AllS00bInput`.
For `C` realizing `c`, twisting by `L` gives the spin-c cocycle `L.twistedCocycle C` with the same
coframes (so matching, smoothness and positivity are unchanged), with connection forms
`twistForms P A` whose normalized determinant Chern form is `F_A + 2 Ω`
(`suppliedFirstChernForm_twist`). Air's curvature-image theorem
(`positiveDeterminantClass_curvature_image`) for `C` and for the twist, injectivity of
`integralRealSmoothMap` and torsion-freeness of `H²` give `c₁⁺(twist) = c + 2a`.

**What remains:** `AllPrequantization` itself (Čech/Weil prequantization on a good cover).
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Bundle Set DifferentialGeometry TensorProduct
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.CocycleRefinement4
open IndexTheory.SpinCIndex IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open IndexTheory.Index.S00TwistReduction
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.S00bPrequantization

local notation "I₄" => 𝓘(ℝ, IndexTheory.Euclidean4)

/-- Real scalar extension is injective on `H²(X; ℤ)` of a simply connected space
(torsion-free, hence flat over `ℤ`). -/
theorem one_tmul_injective {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] :
    Function.Injective (fun a : Donaldson.IntegralH2 X => (1 : ℝ) ⊗ₜ[ℤ] a) := by
  have := Donaldson.integralH2_isTorsionFree (X := X)
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := Donaldson.IntegralH2 X)
    (Algebra.linearMap ℤ ℝ) (fun m n h => Int.cast_injective (α := ℝ) (by simpa using h))
  intro a b hab
  have h1 : (LinearMap.rTensor (Donaldson.IntegralH2 X) (Algebra.linearMap ℤ ℝ)) ((1 : ℤ) ⊗ₜ a) =
      (LinearMap.rTensor (Donaldson.IntegralH2 X) (Algebra.linearMap ℤ ℝ)) ((1 : ℤ) ⊗ₜ b) := by
    simp only [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
    exact hab
  have h2 := congrArg (TensorProduct.lid ℤ (Donaldson.IntegralH2 X)) (hinj h1)
  simpa only [TensorProduct.lid_tmul, one_smul] using h2

/-- **Prequantization** of every integral second cohomology class of `M`. -/
def Prequantization (M : Type) [TopologicalSpace M] [ChartedSpace IndexTheory.Euclidean4 M]
    [IsManifold I₄ ∞ M] : Prop :=
  ∀ a : Donaldson.IntegralH2 M, ∃ (Ω : DifferentialForm I₄ M 2)
    (hΩ : Ω ∈ LinearMap.ker (DifferentialForm.exteriorDerivativeLinearMap (IM := I₄) (M := M) 2))
    (κ : Type), Nonempty (PrequantumData Ω κ) ∧
      IndexTheory.DeRham.deRhamHom 2 (DifferentialForm.closedFormToDeRham 2 ⟨Ω, hΩ⟩) =
        integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] a)

/-- Non-vacuity: the class `0` is prequantized by the trivial bundle with `Ω = 0`. -/
theorem prequantization_zero (M : Type) [TopologicalSpace M]
    [ChartedSpace IndexTheory.Euclidean4 M] [IsManifold I₄ ∞ M] :
    ∃ (Ω : DifferentialForm I₄ M 2)
      (hΩ : Ω ∈ LinearMap.ker (DifferentialForm.exteriorDerivativeLinearMap (IM := I₄) (M := M) 2))
      (κ : Type), Nonempty (PrequantumData Ω κ) ∧
        IndexTheory.DeRham.deRhamHom 2 (DifferentialForm.closedFormToDeRham 2 ⟨Ω, hΩ⟩) =
          integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] (0 : Donaldson.IntegralH2 M)) := by
  refine ⟨0, Submodule.zero_mem _, Unit, ⟨PrequantumData.zero⟩, ?_⟩
  rw [show (⟨0, Submodule.zero_mem _⟩ : LinearMap.ker
      (DifferentialForm.exteriorDerivativeLinearMap (IM := I₄) (M := M) 2)) = 0 from rfl,
    map_zero, map_zero, tmul_zero, map_zero]

/-- Prequantization on every closed simply connected smooth four-manifold. -/
def AllPrequantization : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace IndexTheory.Euclidean4 X] [IsManifold I₄ ∞ X] [SimplyConnectedSpace X],
    Prequantization X

variable {M : Type} [TopologicalSpace M] [ChartedSpace IndexTheory.Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]

/-- **Twisting a positive realization by prequantum data** adds `2a` to the class. -/
theorem spinCPositiveRealizes_twist
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u) {o : ManifoldOrientation I₄ M 4}
    {c : Donaldson.IntegralH2 M} (hc : SpinCPositiveRealizes o c) {a : Donaldson.IntegralH2 M}
    {Ω : DifferentialForm I₄ M 2}
    (hΩ : Ω ∈ LinearMap.ker (DifferentialForm.exteriorDerivativeLinearMap (IM := I₄) (M := M) 2))
    {κ : Type} (P : PrequantumData Ω κ)
    (ha : IndexTheory.DeRham.deRhamHom 2 (DifferentialForm.closedFormToDeRham 2 ⟨Ω, hΩ⟩) =
      integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] a)) :
    SpinCPositiveRealizes o (c + (2 : ℤ) • a) := by
  obtain ⟨g, ι, C, q, hm, hq, hclass, hvol⟩ := hc
  let A := BundleDiracComposition4.geometricForms g q hm hq
  let RA := BundleDiracComposition4.geometricForms_regularity g q hm hq
  have hm' := P.L.twistedCocycle_matchesMetricCoframes g q hm
  have hq' := P.L.twistedCocycle_smooth_metricCoframes g q hq
  refine ⟨g, ι × κ, P.L.twistedCocycle C, fun p x => q p.1 x, hm', hq', ?_, ?_⟩
  · have h1 := SpinCIndexProOriginalWholeChart.positiveDeterminantClass_curvature_image
      C A g q RA hm hq
    have h2 := SpinCIndexProOriginalWholeChart.positiveDeterminantClass_curvature_image
      (P.L.twistedCocycle C) (twistForms P A) g (fun p x => q p.1 x)
      (twistForms_regularity P RA) hm' hq'
    rw [hclass] at h1
    have hsum := suppliedFirstChernForm_twist P hm hq RA
    have h3 : integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ]
        SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass (P.L.twistedCocycle C)) =
        integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] c) +
          (2 : ℝ) • integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] a) := by
      rw [h2, h1, ← ha, ← map_smul, ← map_add, ← map_smul, ← map_add]
      congr 2
      exact Subtype.ext hsum
    have h4 : integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] (c + (2 : ℤ) • a)) =
        integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] c) +
          (2 : ℝ) • integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] a) := by
      rw [show (2 : ℤ) • a = a + a from two_zsmul a, tmul_add, tmul_add, map_add, map_add,
        two_smul]
    exact one_tmul_injective ((integralRealSmoothMap_bijective4 u hu).1 (h3.trans h4.symm))
  · intro j x hx
    exact hvol j.1 x (show x ∈ C.baseSet j.1 ∩ P.L.baseSet j.2 from hx).1

/-- **S00b from prequantization** (for every orientation). -/
theorem s00bInput_of_prequantization
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u) (hP : Prequantization M)
    (o : ManifoldOrientation I₄ M 4) : S00bInput o := by
  intro c hc a
  obtain ⟨Ω, hΩ, κ, ⟨P⟩, ha⟩ := hP a
  exact spinCPositiveRealizes_twist u hu hc hΩ P ha

/-- **`AllS00bInput` from prequantization** on closed simply connected four-manifolds. -/
theorem allS00bInput_of_prequantization (hP : AllPrequantization) : AllS00bInput :=
  fun X _ _ _ _ _ _ u hu _ => s00bInput_of_prequantization u hu (hP X) _

/-- `DonaldsonGoal` from S00a, prequantization, S02 and S03/S06. -/
theorem donaldsonGoal_of_prequantization (ha : AllS00aInput) (hP : AllPrequantization)
    (h2 : ConditionalSWBoundGoalSplit.AllS02Input)
    (h36 : ConditionalSWBoundGoalSplit.AllS03S06Input) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_twist_inputs ha (allS00bInput_of_prequantization hP) h2 h36

end IndexTheory.Index.S00bPrequantization
#lint- only unusedArguments simpNF checkType synTaut
