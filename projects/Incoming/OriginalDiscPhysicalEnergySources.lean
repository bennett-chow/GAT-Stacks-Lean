/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPhysicalEnergy
import OriginalDiscMixedCeilingSources

/-! # From pointwise reference comparison to the actual Dirichlet integral -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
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

/-- A pointwise background energy bound gives a physical
energy bound, with the reference already scaled. -/
def nativeDiscReferenceEnergyContract (g h : SmoothRiemannianMetric II M) : Prop :=
  let S := canonicalFundamentalForm g
  let B := canonicalFundamentalForm h
  let μ := riemannianVolumeMeasure II M g
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler g → CanonicalKahlerPotential.IsKahler h →
  IsFiniteMeasure ν → nativeSmallLeviCutoffs B →
  ∀ k : ℕ, Module.finrank ℂ E = k + 2 →
    ∀ W : Form E M 2, IsClosedReal11 W → (∀ x v, v ≠ 0 → 0 < W x ![v, J x v]) →
      ∀ (H U A : ℝ) (u : Sc), 0 ≤ H → 0 ≤ U → 0 ≤ A →
      IsSemipositive11 (H • B - W) → (∀ x, u x ∈ Icc 0 U) →
      S - W = manifoldDdc J u u.contMDiff →
      ∀ f : Sc, HasCompactSupport (⇑f) →
      (∀ x v, v ≠ 0 → 0 < (manifoldDdc J f f.contMDiff + B) x ![v, J x v]) →
      let Q := differentialWedge f (manifoldDc J f f.contMDiff)
      let R : Form E M ((k + 2) * 2) := castForm (by omega) (wedge (formWedgePow W (k + 1)) Q)
      let P : Form E M ((k + 2) * 2) := castForm (by omega) (formWedgePow B (k + 2))
      (∀ b : Module.Basis (Fin ((k + 2) * 2)) ℝ E, IsComplexOriented b →
        ∀ x, R x (fun i => (b i : TangentSpace II x)) ≤
          A * P x (fun i => (b i : TangentSpace II x))) →
      Integrable (normGradSqFun g f) μ ∧
        (∫ x, normGradSqFun g f x ∂μ) ≤
          2 * ((k : ℝ) + 2) * (A + 2 * U * ((k : ℝ) + 1) * H ^ k) * ν.real univ

open private oriented_pair reference_mass hermitian_reference
  from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private disc_plateau from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPhysicalEnergy
open private energy_isTest from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
open private compact_weight compare_top from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private lemma strict_form (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) :
    IsClosedReal11 (canonicalFundamentalForm g) ∧
      ∀ x v, v ≠ 0 → 0 < canonicalFundamentalForm g x ![v, J x v] := by
  refine ⟨⟨hg.2, (hermitian_reference g hg.1).1⟩, ?_⟩
  intro x v hv
  rw [canonicalFundamentalForm_apply g hg.1, hg.1]
  exact g.pos x v hv

private lemma compact_compare {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (R P : Form E M N) (A V : ℝ) (hA : 0 ≤ A) (hV : nativeMassCeiling b P V)
    (ht : IsTestForm R) (h : ∀ x, R x (fun i => (b i : TangentSpace II x)) ≤
      A * P x (fun i => (b i : TangentSpace II x))) :
    topIntegral b R ≤ A * V := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨K, hK, hR⟩ := ht
  obtain ⟨χ, hc, ho, hr⟩ := disc_plateau (E := E) K hK
  have he : topIntegral b R ≤ topIntegral b (A • (χ • P)) := by
    apply compare_top b _ _ hK hc hR ((compact_weight χ P).smul A)
    intro x
    change _ ≤ A * (χ x * P x (fun i => (b i : TangentSpace II x)))
    by_cases hx : x ∈ K
    · rw [ho x hx, one_mul]
      exact h x
    · have h₀ := h x
      rw [hR x hx] at h₀ ⊢
      rw [mul_left_comm]
      exact mul_nonneg (hr x).1 h₀
  rw [topIntegral_smul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hV χ hc hr) hA)

private lemma physical_constant (k : ℕ) (A U H v : ℝ) :
    let V := ((k + 2).factorial : ℝ) * v
    2 / ((k + 1).factorial : ℝ) *
        (A * V + 2 * U * (((k : ℝ) + 1) * H ^ k * V)) =
      2 * ((k : ℝ) + 2) * (A + 2 * U * ((k : ℝ) + 1) * H ^ k) * v := by
  dsimp only
  rw [Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_add,
    Nat.cast_one]
  have hp : (0 : ℝ) < (k + 1).factorial := by positivity
  field_simp
  ring

/-- Integrate only the supported comparison against the
physical reference, then use the exact factorial ratio. -/
theorem native_disc_reference_energy (g h : SmoothRiemannianMetric II M) :
    nativeDiscReferenceEnergyContract g h := by
  unfold nativeDiscReferenceEnergyContract
  intro S B μ ν hg hh hν cut k hd W hw hwp H U A u hH hU hA hdw hu hv f hf hfB Q R P he
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨b, hb, hp⟩ := oriented_pair (k := k + 1) hd
  have hm := reference_mass (k := k + 1) hd h hh.1 hν b hp
  obtain ⟨hbc, hbp⟩ := strict_form h hh
  obtain ⟨hsc, hsp⟩ := strict_form g hg
  have ht := native_disc_uniform_transfer B hbc hbp cut k b hb H _ hH hm S W hsc hw
    hsp hwp hdw u U hU hu hv f hf hfB
  obtain ⟨hi, heq⟩ := native_disc_physical_energy g hg.1 (k + 1) _ hd _ b hp f hf
  have hR : IsTestForm R := by
    obtain ⟨K, hK, hQ⟩ := energy_isTest f hf
    exact ⟨K, hK, vanishesOff_castForm _
      (PositivityStokes.vanishesOff_wedge_right (formWedgePow W (k + 1)) hQ)⟩
  have hcomp := compact_compare b R P A _ hA hm hR (he b hb)
  refine ⟨hi, heq.le.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (ht.trans (add_le_add hcomp le_rfl)) (by positivity)).trans
    (physical_constant k A U H (ν.real univ)).le

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_reference_energy))

end DifferentialGeometry.PDE.RicciFlow
end
