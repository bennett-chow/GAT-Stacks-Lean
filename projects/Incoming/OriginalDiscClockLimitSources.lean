/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLimit
import OriginalDiscClockTrialSources

/-! # Unpenalized comparison on the given affine path -/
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

/-- The incoming affine equation on the original open.
Proper bounds concern only the potential. Each initial
clock has a pole, with no uniform size required. -/
def nativeDiscAffineClockPath (h : SmoothRiemannianMetric II M)
    (f : ℝ → C^∞⟮II, M; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II M)
    (R : M → ℝ) (A χ : DifferentialForm II M 2) (T : ℝ) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ x, 0 < R x) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x)
    (2 * Real.log (riemannianVolumeDensity h (g t) x / R x)) t) ∧
  (∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
    canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff) ∧
  (∀ p q : ℝ, 0 < p → p ≤ q → q < T →
    ∃ C : ℝ, ∀ t ∈ Icc p q, ∀ x, |f t x| ≤ C) ∧
  ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, M; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
    (∀ x, L x ≤ 0) ∧ ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ A x e + r * χ x e + manifoldDdc J L L.contMDiff x e

/-- Only initial order of the affine backgrounds and initial
comparison of values are needed for the finite clock inequality. -/
def nativeDiscAffineComparisonContract (h : SmoothRiemannianMetric II M) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  ∀ (f : ℝ → C^∞⟮II, M; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II M)
    (R : M → ℝ) (A χ : DifferentialForm II M 2) (T : ℝ),
    nativeDiscAffineClockPath h f g R A χ T →
    ∀ {ι : Type*} [Fintype ι] (s a l : ι → ℝ) (r b K : ℝ),
    0 ≤ b → 0 < r → r + b < T →
    (∀ i, 0 ≤ a i) → (∀ i, 0 < l i) → (∑ i, a i * l i) = 1 →
    (∀ i, 0 < s i) → (∀ i, s i + l i * b < T) →
    (∀ x, (∑ i, a i * f (s i) x) ≤ f r x + K) →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      (∑ i, a i * (A x e + s i * χ x e)) ≤ A x e + r * χ x e) →
    let D := ∑ i, a i * l i * ((Module.finrank ℝ E : ℝ) * Real.log (l i))
    ∀ x, (∑ i, a i * f (s i + l i * b) x) ≤ f (r + b) x + (K + b * D)

private lemma compressed_order {ι : Type*} [Fintype ι] (a z : ι → ℝ)
    (X Y ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (ho : (∑ i, a i * z i) ≤ X) (hp : 0 ≤ X + Y) :
    (∑ i, ρ * a i * z i) ≤ X + (1 - ρ) * Y := by
  simp_rw [mul_assoc ρ, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ho hρ.1.le,
    mul_nonneg (sub_nonneg.mpr hρ.2.le) hp]

/-- The spatial pole and strictness disappear together.
All earlier input endpoints stay fixed during this limit. -/
theorem native_disc_affine_comparison (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineComparisonContract h := by
  intro f g R A χ T hp ι _ s a l r b K hb hr ht ha hl hw hs he hi ho D x
  obtain ⟨hf, hR, hd, hg, hu, hpole⟩ := hp
  have hrT := (le_add_of_nonneg_right hb : r ≤ r + b).trans_lt ht
  obtain ⟨C, hC⟩ := hu r r hr le_rfl hrT
  obtain ⟨L, hc, hn, hpos⟩ := hpole r ⟨hr, hrT⟩
  have hct := (hd (r + b) ⟨add_pos_of_pos_of_nonneg hr hb, ht⟩ x).continuousAt
  refine native_disc_clock_limit a l (fun i => f (s i + l i * b) x)
    (fun t => f t x) r b K C (L x) (Module.finrank ℝ E) hl hct ?_
  intro ρ hρ
  have hz := hρ.1.ne'
  have hsmall := sub_pos.mpr hρ.2
  have hend (i) : l i / ρ * (ρ * b) = l i * b := by
    rw [← mul_assoc, div_mul_cancel₀ _ hz]
  have hweight (i) : ρ * a i * (l i / ρ) = a i * l i := by
    rw [mul_comm ρ, mul_assoc, mul_div_cancel₀ _ hz]
  have hwt : (∑ i, ρ * a i * (l i / ρ)) = 1 := by simpa only [hweight] using hw
  have hrb : r + ρ * b < T := by
    exact lt_of_le_of_lt (add_le_add_right (mul_le_of_le_one_left hb hρ.2.le) r) ht
  have hin (y) : (∑ i, ρ * a i * f (s i) y) ≤ f r y + (ρ * K + (1 - ρ) * C) := by
    simp_rw [mul_assoc ρ, ← Finset.mul_sum]
    have hneg := (neg_le_abs _).trans (hC r ⟨le_rfl, le_rfl⟩ y)
    linarith only [mul_le_mul_of_nonneg_left (hi y) hρ.1.le,
      mul_le_mul_of_nonneg_left hneg hsmall.le]
  have hcomp := native_disc_affine_trial h f g R A χ L s (fun i => ρ * a i)
    (fun i => l i / ρ) T r (ρ * b) (ρ * K + (1 - ρ) * C) (1 - ρ)
    hf hR hd hg hu hc hn hsmall (mul_nonneg hρ.1.le hb) hr hrb
    (fun i => mul_nonneg hρ.1.le (ha i)) (fun i => div_pos (hl i) hρ.1)
    hwt hs (fun i => by simpa only [hend] using he i) hin
    (fun y u => compressed_order a _ _ _ ρ hρ (ho y u) (hpos y u)) x
  simpa only [hend] using hcomp

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_comparison))

end DifferentialGeometry.PDE.RicciFlow
end
