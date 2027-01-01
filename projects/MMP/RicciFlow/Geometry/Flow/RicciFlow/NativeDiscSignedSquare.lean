/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogAction

/-! # One-sided compact square by Stokes -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
variable [MeasurableSpace E] [BorelSpace E]
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SecondCountableTopology M]

/-- A one-sided estimate with no upper bound on the second
derivatives of the compact test. The background is already
scaled by its uniform curvature constant. -/
def nativeDiscSignedSquareContract (B : Form E M 2) : Prop :=
  IsClosedReal11 B → (∀ x v, v ≠ 0 → 0 < B x ![v, J x v]) →
  ∀ (k : ℕ) (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E), IsComplexOriented b →
    ∀ T : Form E M (2 * k), exteriorDerivative T = 0 → IsStronglyPositive T →
      ∀ (f u : Sc) (U K : ℝ), HasCompactSupport (⇑f) →
      0 ≤ U → (∀ x, u x ∈ Icc 0 U) →
      let D := manifoldDdc J f f.contMDiff
      (∀ x v, v ≠ 0 → 0 < (D + B) x ![v, J x v]) →
      nativeMassCeiling b (castForm (by omega) (wedge B (wedge B T))) K →
      -topIntegral b (u • castForm (by omega) (wedge D (wedge D T))) ≤ 2 * U * K

open private weak_positive scalar_support compact_weight compare_top from
  RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass
open private two_wedge_nonneg semipositive_of_positive from
  RicciFlow.Analysis.Complex.CompactMixedSquareBound
open private cast_assoc from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem swap_front {k n : ℕ} (d : 2 + (2 + 2 * k) = n)
    (A B : Form E M 2) (T : Form E M (2 * k)) :
    castForm d (wedge A (wedge B T)) = castForm d (wedge B (wedge A T)) := by
  have he : wedge A B = wedge B A := by
    have h := wedge_comm A B
    norm_num [castForm_rfl] at h
    exact h
  rw [← cast_assoc (by omega : 2 + 2 + 2 * k = n), he, cast_assoc]

private theorem scalar_square_cost {a b d u U : ℝ} (ha : 0 ≤ d + a + (a + b))
    (hb : 0 ≤ b) (hp : 0 ≤ a + b) (hu : u ∈ Icc 0 U) :
    -(u * d) ≤ 2 * U * (a + b) := by
  linarith only [mul_nonneg hu.1 ha, mul_nonneg hu.1 hb,
    mul_le_mul_of_nonneg_right hu.2 hp]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem pointwise_square_cost {k : ℕ} (d : 2 + (2 + 2 * k) = (k + 2) * 2)
    (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E) (hb : IsComplexOriented b)
    (B D : Form E M 2) (hc : IsClosedReal11 B)
    (hB : ∀ x v, v ≠ 0 → 0 < B x ![v, J x v])
    (hi : ∀ x v w, D x ![J x v, J x w] = D x ![v, w])
    (hp : ∀ x v, v ≠ 0 → 0 < (D + B) x ![v, J x v])
    (T : Form E M (2 * k)) (ht : IsStronglyPositive T)
    (x : M) (u U : ℝ) (hu : u ∈ Icc 0 U) :
    let Q := fun (A R : Form E M 2) => castForm d (wedge A (wedge R T)) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
    (-(u * Q D D)) ≤ 2 * U * (Q D B + Q B B) := by
  intro Q
  have hf (y : M) (v w : TangentSpace 𝓘(ℝ, E) y) :
      (D + B) y ![J y v, J y w] = (D + B) y ![v, w] := by
    change D y ![J y v, J y w] + B y ![J y v, J y w] = D y ![v, w] + B y ![v, w]
    rw [hi, hc.2]
  have hs := semipositive_of_positive (D + B) hf hp
  have h₁ := two_wedge_nonneg d b hb (D + B) (D + B) hs hf hp T ht x
  have h₂ := two_wedge_nonneg d b hb (D + B) B hs hc.2 hB T ht x
  have h₃ := two_wedge_nonneg d b hb B B (weak_positive B hc hB) hc.2 hB T ht x
  simp only [add_wedge, wedge_add, castForm_add] at h₁ h₂
  rw [swap_front d B D T] at h₁
  change 0 ≤ Q D D + Q D B + (Q D B + Q B B) at h₁
  change 0 ≤ Q D B + Q B B at h₂
  exact scalar_square_cost h₁ h₃ h₂ hu

/-- Use a compact multiplier on the reference square only.
The linear term already has compact support and its integral
vanishes by Stokes, without differentiating the multiplier. -/
theorem native_disc_signed_square (B : Form E M 2) : nativeDiscSignedSquareContract B := by
  intro hc hB k b hb T hclosed ht f u U K hf hU hu D hp hK
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let d : 2 + (2 + 2 * k) = (k + 2) * 2 := by omega
  let Q := fun (A R : Form E M 2) => castForm d (wedge A (wedge R T))
  obtain ⟨χ, hs, hw, hχ⟩ := CompactMixedLinearBound.exists_compact_cutoff (E := E) hf
  have hd := vanishesOff_formDc jPullbackSmooth hf (scalar_support f)
  rw [formDc_ofFunction] at hd
  have hD : VanishesOff D (tsupport (⇑f)) := vanishesOff_exteriorDerivative hf hd
  have hDB : VanishesOff (Q D B) (tsupport (⇑f)) :=
    vanishesOff_castForm d (vanishesOff_wedge_left hD _)
  have hDD : VanishesOff (Q D D) (tsupport (⇑f)) :=
    vanishesOff_castForm d (vanishesOff_wedge_left hD _)
  have hBB := compact_weight χ (Q B B)
  have hzero : topIntegral b (Q D B) = 0 :=
    topIntegral_castForm_exteriorDerivative_wedge_eq_zero b (manifoldDc J f f.contMDiff)
      (exteriorDerivative_wedge_eq_zero hc.1 hclosed) d hf hd
  have hi (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
      D x ![J x v, J x w] = D x ![v, w] := by
    have h := congrArg (fun A : Form E M 2 => A x ![v, w])
      (jPullback_manifoldDdc jPullbackSmooth f f.contMDiff)
    change D x (fun i => J x (![v, w] i)) = _ at h
    have h' : (fun i => J x (![v, w] i)) = ![J x v, J x w] := by
      ext i
      fin_cases i <;> rfl
    rwa [h'] at h
  have htest : VanishesOff (u • Q D D) (tsupport (⇑f)) := by
    intro x hx
    change u x • Q D D x = 0
    rw [hDD x hx, smul_zero]
  have hsum := (hDB.mono (subset_union_left (t := tsupport (⇑χ)))).add
    (hBB.mono subset_union_right)
  have hcomp : topIntegral b (-(u • Q D D)) ≤
      topIntegral b ((2 * U) • (Q D B + χ • Q B B)) := by
    apply compare_top b _ _ hf (hf.union hs) htest.neg (hsum.smul _)
    intro x
    let v := fun i => (b i : TangentSpace 𝓘(ℝ, E) x)
    change (-1 : ℝ) * (u x * Q D D x v) ≤ 2 * U * (Q D B x v + χ x * Q B B x v)
    by_cases hx : x ∈ tsupport (⇑f)
    · rw [hχ hx, one_mul, neg_one_mul]
      exact pointwise_square_cost d b hb B D hc hB hi hp T ht x (u x) U (hu x)
    · have hn : 0 ≤ Q B B x v :=
        two_wedge_nonneg d b hb B B (weak_positive B hc hB) hc.2 hB T ht x
      rw [hDD x hx, hDB x hx]
      change (-1 : ℝ) * (u x * 0) ≤ 2 * U * (0 + χ x * Q B B x v)
      rw [mul_zero, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (mul_nonneg (hw x).1 hn)
  rw [topIntegral_neg_form, topIntegral_smul, topIntegral_add b _ _ hf hs hDB hBB,
    hzero, zero_add] at hcomp
  exact hcomp.trans (mul_le_mul_of_nonneg_left (hK χ hs hw) (by positivity))

end DifferentialGeometry.PDE.RicciFlow
end
