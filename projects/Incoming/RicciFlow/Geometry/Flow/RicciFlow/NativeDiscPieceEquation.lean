/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceStrata

/-! # Principal equations across affine chart boundaries -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Local volume, small ball lower bound and compact Green before
the construction of a logarithmic exhaustion. -/
def nativeDiscPieceMeasure {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N) : Prop :=
  ∃ (μ : Measure N) (j : ℕ) (c : ℝ) (v : N → Fin j → N),
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ S) ∧ 0 < j ∧ 0 < c ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ᵐ z ∂μ, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[S] x, ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ (2 * j) ≤ μ.real (Metric.ball y t)) ∧
    nativeDiscCompactGreen μ v S K

/-- Recover the defining function of a principal open in a second
chart, including points beyond the original affine patch. -/
def nativeDiscPieceEquationContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] {n : ℕ} (K B S : Set N) (x : N)
    (d : N → ℂ) (f : Fin n → N → ℂ) (V : Set (Fin n → ℂ)) (p : MvPolynomial (Fin n) ℂ),
    B ⊆ K → IsClosed B → (∀ z ∈ K, ContDiffAt ℂ ∞ d z) →
    (∀ i, ∀ z ∈ K, ContDiffAt ℂ ∞ (f i) z) → nativeDiscPiecePrincipal V p →
    (∀ z, let w := fun i => f i z / d z
          z ∈ S ↔ z ∈ B ∧ d z ≠ 0 ∧ w ∈ V ∧ MvPolynomial.eval w p ≠ 0) →
    nativeDiscPieceMeasure S K x → nativeDiscLogGreen S K x

open MvPolynomial in
private lemma numerator {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    {n : ℕ} (K : Set N) (d : N → ℂ) (f : Fin n → N → ℂ)
    (hd : ∀ z ∈ K, ContDiffAt ℂ ∞ d z) (hf : ∀ i, ∀ z ∈ K, ContDiffAt ℂ ∞ (f i) z)
    (p : MvPolynomial (Fin n) ℂ) :
    ∃ (m : ℕ) (H : N → ℂ), (∀ z ∈ K, ContDiffAt ℂ ∞ H z) ∧
      ∀ z, d z ≠ 0 → H z = d z ^ m * eval (fun i => f i z / d z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => a, fun _ _ => contDiffAt_const, by simp⟩
  | add p q hp hq =>
    obtain ⟨l, F, hF, he⟩ := hp
    obtain ⟨m, G, hG, he'⟩ := hq
    refine ⟨l + m, fun z => d z ^ m * F z + d z ^ l * G z, ?_, ?_⟩
    · exact fun z hz => (((hd z hz).pow m).mul (hF z hz)).add
        (((hd z hz).pow l).mul (hG z hz))
    intro z hz
    dsimp only
    rw [he z hz, he' z hz, map_add, pow_add]
    ring
  | mul_X p j hp =>
    obtain ⟨l, F, hF, he⟩ := hp
    refine ⟨l + 1, fun z => F z * f j z, fun z hz => (hF z hz).mul (hf j z hz), ?_⟩
    intro z hz
    dsimp only
    rw [he z hz, map_mul, eval_X, pow_succ]
    field_simp

open MvPolynomial in
private lemma principal_closed {n : ℕ} {V : Set (Fin n → ℂ)} {p : MvPolynomial (Fin n) ℂ}
    (h : nativeDiscPiecePrincipal V p) : IsClosed V := by
  obtain ⟨_, _, _, _, _, hv, _⟩ := h
  let I := vanishingIdeal ℂ V
  have he : V = ⋂ q : I, {y | eval y q.val = 0} := by
    ext y
    rw [mem_iInter]
    constructor
    · intro h' q
      exact mem_vanishingIdeal_iff.mp q.property y h'
    intro h'
    apply (show V = zeroLocus ℂ I from hv).symm.subset
    exact mem_zeroLocus_iff.mpr fun q hq => h' ⟨q, hq⟩
  rw [he]
  exact isClosed_iInter fun q : I =>
    isClosed_eq (MvPolynomial.continuous_eval q.val) continuous_const

/-- One extra denominator factor forces vanishing at infinity.
Within the source chart, closedness recovers the affine equations. -/
theorem native_disc_piece_equation : nativeDiscPieceEquationContract := by
  intro N _ _ _ n K B S x d f V p hbk hb hd hf hv he h
  obtain ⟨μ, j, c, v, hμ, ha, hj, hc, hm, hfr, hden, hg⟩ := h
  obtain ⟨m, H, hH, heq⟩ := numerator K d f hd hf p
  let w := fun z i => f i z / d z
  refine ⟨μ, j, c, v, hμ, ha, hj, hc, hm, hfr, hden, hg, d * H,
    fun z hz => (hd z hz).mul (hH z hz), ?_, ?_⟩
  · intro z hz
    obtain ⟨_, hn, _, hp⟩ := (he z).mp hz
    rw [Pi.mul_apply, heq z hn]
    exact mul_ne_zero hn (mul_ne_zero (pow_ne_zero _ hn) hp)
  intro z hz hne
  have hs : S ⊆ B := fun y hy => ((he y).mp hy).1
  have hbz := closure_minimal hs hb hz
  have hkz := hbk hbz
  have hn : d z ≠ 0 := left_ne_zero_of_mul hne
  rw [Pi.mul_apply, heq z hn] at hne
  refine (he z).mpr ⟨hbz, hn, ?_, right_ne_zero_of_mul (right_ne_zero_of_mul hne)⟩
  have hw : ContinuousAt w z := continuousAt_pi.mpr fun i =>
    (hf i z hkz).continuousAt.div (hd z hkz).continuousAt hn
  have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  apply (principal_closed hv).mem_of_tendsto (hw.continuousWithinAt (s := S))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((he y).mp hy).2.2.1

end DifferentialGeometry.PDE.RicciFlow
end
