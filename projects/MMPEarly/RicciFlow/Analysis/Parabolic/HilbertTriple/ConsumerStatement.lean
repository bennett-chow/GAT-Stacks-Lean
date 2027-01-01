/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.WholeTrace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! Concrete full input/output consumers. All existential witnesses must be constructed,
not assumed. The infinite-dimensional example has initial datum outside the embedding range. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple.Models
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Native real sequence Hilbert space, with its original lp topology and norm. -/
abbrev SeqH := lp (fun _ : ℕ => ℝ) 2

/-- Nonzero decaying diagonal coefficients. -/
def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

/-- The bounded diagonal inclusion. It is not the identity even though its carriers coincide. -/
def diagonal : SeqH →L[ℝ] SeqH :=
  lp.mapCLM 2 (fun n => weight n • ContinuousLinearMap.id ℝ ℝ)
    (K := 1) (by norm_num) (by
      intro n
      simp only [norm_smul, ContinuousLinearMap.norm_id, mul_one]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) n)]
      exact pow_le_one₀ (by norm_num) (by norm_num))

/-- The diagonal acts by the actual geometric decay coefficient at each index. -/
@[simp] theorem diagonal_apply (x : SeqH) (n : ℕ) :
    diagonal x n = weight n * x n := by
  rfl

/-- Injectivity follows coordinatewise; density and non-surjectivity are separate outputs. -/
theorem diagonal_injective : Function.Injective diagonal := by
  intro x y h
  apply Subtype.ext
  funext n
  have hn := congrArg (fun z : SeqH => z n) h
  have hw : weight n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hw hn

/-- Positive times regularize the actual initial datum; raw u(0) is irrelevant in timeL2. -/
def damping (t : ℝ) (n : ℕ) : ℝ := Real.exp (-((4 : ℝ) ^ n) * t)

/-- Genuine dense non-surjective embedding, with a specified obstructing L2 datum. -/
def DenseNonsurjectiveContract : Prop :=
  Function.Injective diagonal ∧ DenseRange diagonal ∧ ¬ Function.Surjective diagonal ∧
  ∃ f₀ : SeqH, (∀ n, f₀ n = weight n) ∧ ‖f₀‖ ^ 2 = 4 / 3 ∧
    f₀ ∉ Set.range diagonal

/-- The boundary orbit has no V-valued initial lift but has the produced strong W trace.
All native L2/H1 membership, the actual derivative and the energy identity are outputs. -/
def BoundaryOrbitContract : Prop :=
  ∃ (f₀ : SeqH) (u : timeL2 SeqH 1) (w : timeH1 (SeqH →L[ℝ] ℝ) 1)
    (U : ℝ → SeqH),
    (∀ n, f₀ n = weight n) ∧ f₀ ∉ Set.range diagonal ∧
    (∀ᵐ t ∂timeMeasure 1, ∀ n, u t n = damping t n) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ n, U t n = weight n * damping t n) ∧
    (∀ᵐ t ∂timeMeasure 1, ∀ z : SeqH,
      w.deriv t z = -inner ℝ (u t) z) ∧
    Compatible SeqH SeqH diagonal 1 u w ∧
    w.initial = massEmbedding SeqH SeqH diagonal f₀ ∧
    IsTrace SeqH SeqH diagonal 1 u w U ∧ U 0 = f₀ ∧
    ‖U 0‖ ^ 2 = 4 / 3 ∧
    ‖U 1‖ ^ 2 - ‖U 0‖ ^ 2 = -2 * ∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2 ∧
    0 < ∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2

/-- Finite-dimensional varying-mass comparison, retaining the extra mass derivative.
It does not claim that the main fixed-triple theorem alone is a moving-mass theorem. -/
def VariableMassContract : Prop :=
  ∃ (u : timeL2 ℝ 1) (w : timeH1 (ℝ →L[ℝ] ℝ) 1),
    (∀ᵐ t ∂timeMeasure 1, u t = 1 + t) ∧
    Compatible ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1 u w ∧
    IsTrace ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1 u w (fun t => 1 + t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => Real.exp s * (1 + s) ^ 2)
      (Real.exp t * (1 + t) ^ 2 + 2 * Real.exp t * (1 + t)) t) ∧
    4 * Real.exp 1 - 1 =
      ∫ t in (0 : ℝ)..1, Real.exp t * ((1 + t) ^ 2 + 2 * (1 + t))

/-- A wrong compatible-initial-data assertion is concretely false. -/
def IncompatibleDatumContract : Prop :=
  ∃ (u : timeL2 ℝ 1) (w : timeH1 (ℝ →L[ℝ] ℝ) 1),
    Compatible ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1 u w ∧
    IsTrace ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1 u w (fun _ => (1 : ℝ)) ∧
    w.initial = massEmbedding ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1 ∧
    w.initial ≠ massEmbedding ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 0

/-- Genuine zero-dimensional complete Hilbert space, not an impossible empty vector space. -/
abbrev ZeroH := EuclideanSpace ℝ (Fin 0)

/-- All dual and interval energy values are actually zero. -/
def ZeroDimensionalContract : Prop :=
  IsTrace ZeroH ZeroH (ContinuousLinearMap.id ℝ ZeroH) 1
    (0 : timeL2 ZeroH 1) (0 : timeH1 (ZeroH →L[ℝ] ℝ) 1) (fun _ => 0) ∧
  Pro.MovingHodge.FixedTripleTraceContract ZeroH ZeroH (ContinuousLinearMap.id ℝ ZeroH)

/-- All requested non-vacuity and boundary consumers are retained literally. -/
def ConsumerContract : Prop :=
  DenseNonsurjectiveContract ∧ BoundaryOrbitContract ∧ VariableMassContract ∧
  IncompatibleDatumContract ∧ ZeroDimensionalContract

/-- A coordinate calculation supplies an actual positive lower contribution to orbit energy. -/
theorem damping_zero (t : ℝ) : damping t 0 = Real.exp (-t) := by
  simp only [damping, pow_zero, neg_mul, one_mul]

/-- Nonzero time derivative of the varying-mass model, with the dot-M term retained. -/
theorem variable_mass_derivative (t : ℝ) :
    HasDerivAt (fun s => Real.exp s * (1 + s) ^ 2)
      (Real.exp t * (1 + t) ^ 2 + 2 * Real.exp t * (1 + t)) t := by
  convert (Real.hasDerivAt_exp t).mul (((hasDerivAt_id t).const_add 1).pow 2) using 1
  · rfl
  · dsimp
    ring
end Pro.HilbertTriple.Models
