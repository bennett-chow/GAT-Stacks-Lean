/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingLocalize

/-! # Scalar projection of the partition derivative -/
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

/-- The pointwise partition identity with arbitrary tangent directions.
Use paired real derivatives for the energy and the half trace for the Levi form. -/
def nativeDiscMarkingJetContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] {l m : ℕ}
    (w U V : Fin l → N → ℝ) (x : N) (v : Fin m → N) (S : Fin l → Prop) (α : ℝ),
    (∀ z, (∑ i, w i z) = 1) → (∀ i, 0 ≤ w i x) →
    (∀ i, ContDiffAt ℝ 2 (w i) x ∧ ContDiffAt ℝ 2 (U i) x) →
    (∀ i, ¬ S i → w i =ᶠ[𝓝 x] fun _ => 0) →
    (∀ i, S i → ∀ d, (fderiv ℝ (U i) x d) ^ 2 +
      (fderiv ℝ (U i) x (Complex.I • d)) ^ 2 ≤ nativeDiscLevi (V i) x d) →
    (∀ i j, S i → S j → |V i x - V j x| ≤ α ∧ |U i x - U j x| ≤ Real.sqrt α) →
    let D := fun f : N → ℝ => ∑ k, ((fderiv ℝ f x (v k)) ^ 2 +
      (fderiv ℝ f x (Complex.I • v k)) ^ 2)
    let T := fun f : N → ℝ => ∑ k, nativeDiscLevi f x (v k)
    let W := fun z => ∑ i, w i z * U i z
    ∃ (g h : Fin l → ℝ) (u b : ℝ),
      (∑ i, h i) = 0 ∧ (∑ i, T (w i)) = 0 ∧
      D W = ((∑ i, w i x * g i) + ∑ i, U i x * h i) ^ 2 ∧
      (∑ i, |h i|) ^ 2 ≤ (∑ i, Real.sqrt (D (w i))) ^ 2 ∧
      ∀ i, (0 < w i x → g i ^ 2 ≤ T (V i)) ∧
        (h i ≠ 0 → |U i x - u| ≤ Real.sqrt α) ∧ (T (w i) ≠ 0 → |V i x - b| ≤ α)

section

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] {m l : ℕ}

private def jetSq (v : Fin m → N) (d : N →L[ℝ] ℝ) : ℝ :=
  ∑ k, ((d (v k)) ^ 2 + (d (Complex.I • v k)) ^ 2)

private lemma jetSq_nonneg (v : Fin m → N) (d : N →L[ℝ] ℝ) : 0 ≤ jetSq v d :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private def jetProjection (v : Fin m → N) (d : N →L[ℝ] ℝ) : (N →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ k, (d (v k) * f (v k) + d (Complex.I • v k) * f (Complex.I • v k))) /
    Real.sqrt (jetSq v d)
  map_add' f g := by
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [_root_.add_apply]
    ring
  map_smul' a f := by
    simp only [_root_.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

private lemma jetProjection_sq (v : Fin m → N) (d f : N →L[ℝ] ℝ) :
    (jetProjection v d f) ^ 2 ≤ jetSq v f := by
  have hc : (∑ k, (d (v k) * f (v k) + d (Complex.I • v k) * f (Complex.I • v k))) ^ 2 ≤
      jetSq v d * jetSq v f := by
    unfold jetSq
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    intro k _
    nlinarith only [sq_nonneg (d (v k) * f (Complex.I • v k) - d (Complex.I • v k) * f (v k))]
  simp only [jetProjection, LinearMap.coe_mk, AddHom.coe_mk, div_pow,
    Real.sq_sqrt (jetSq_nonneg v d)]
  rcases (jetSq_nonneg v d).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact jetSq_nonneg _ _
  exact (div_le_iff₀ h).mpr (hc.trans_eq (mul_comm _ _))

private lemma jetProjection_self (v : Fin m → N) (d : N →L[ℝ] ℝ) :
    (jetProjection v d d) ^ 2 = jetSq v d := by
  simp only [jetProjection, LinearMap.coe_mk, AddHom.coe_mk, div_pow,
    Real.sq_sqrt (jetSq_nonneg v d), ← sq]
  change (jetSq v d) ^ 2 / jetSq v d = _
  rcases (jetSq_nonneg v d).eq_or_lt with h | h
  · rw [← h, div_zero]
  rw [sq, mul_div_cancel_right₀ _ h.ne']

private lemma jet_constants (w : Fin l → N → ℝ) (x : N)
    (hs : ∀ z, (∑ i, w i z) = 1) (hw : ∀ i, ContDiffAt ℝ 2 (w i) x) :
    (∑ i, fderiv ℝ (w i) x) = 0 ∧ ∀ d, (∑ i, nativeDiscLevi (w i) x d) = 0 := by
  have hnear : (fun z => ∑ i, fderiv ℝ (w i) z) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_all.mpr fun i => (hw i).eventually (by decide)] with z hz
    rw [← fderiv_fun_sum (fun i _ => (hz i).differentiableAt (by decide))]
    simp only [hs, fderiv_fun_const, Pi.zero_apply]
  refine ⟨hnear.eq_of_nhds, ?_⟩
  have hh : (∑ i, fderiv ℝ (fderiv ℝ (w i)) x) = 0 := by
    have ht (i) : DifferentiableAt ℝ (fderiv ℝ (w i)) x :=
      ((hw i).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    rw [← fderiv_fun_sum (fun i _ => ht i), hnear.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have h (a : N) : (∑ i, fderiv ℝ (fderiv ℝ (w i)) x a a) = 0 := by
    have h₀ := congrArg (fun p : N →L[ℝ] N →L[ℝ] ℝ => p a a) hh
    simpa only [_root_.sum_apply, _root_.zero_apply] using h₀
  intro d
  simp only [nativeDiscLevi, ← Finset.sum_div, Finset.sum_add_distrib, h, add_zero, zero_div]

private lemma jet_product (w U : Fin l → N → ℝ) (x : N)
    (hw : ∀ i, ContDiffAt ℝ 2 (w i) x ∧ ContDiffAt ℝ 2 (U i) x) :
    fderiv ℝ (fun z => ∑ i, w i z * U i z) x =
      (∑ i, w i x • fderiv ℝ (U i) x) + ∑ i, U i x • fderiv ℝ (w i) x := by
  have h₁ (i) := (hw i).1.differentiableAt (by decide)
  have h₂ (i) := (hw i).2.differentiableAt (by decide)
  rw [fderiv_fun_sum (A := fun i z => w i z * U i z) (fun i _ => (h₁ i).mul (h₂ i)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => fderiv_fun_mul (h₁ i) (h₂ i)

private lemma jet_zero (f : N → ℝ) (x : N) (h : f =ᶠ[𝓝 x] fun _ => 0) :
    fderiv ℝ f x = 0 ∧ ∀ d, nativeDiscLevi f x d = 0 := by
  refine ⟨by rw [h.fderiv_eq, fderiv_fun_const, Pi.zero_apply], ?_⟩
  intro d
  unfold nativeDiscLevi
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq]
  simp

end

/-- Test against the normalized total derivative. When it vanishes,
the zero projection works. No regularity of the chosen anchor is needed. -/
theorem native_disc_marking_jet : nativeDiscMarkingJetContract := by
  intro N _ _ l m w U V x v S α hs hw hdiff hout he hclose D T W
  have ha : ∃ j, S j := by
    by_contra! hno
    have hz (i) : w i x = 0 := (hout i (hno i)).eq_of_nhds
    simpa only [hz, Finset.sum_const_zero, zero_ne_one] using hs x
  obtain ⟨j, hj⟩ := ha
  let d := fderiv ℝ W x
  let P := jetProjection v d
  let g := fun i => P (fderiv ℝ (U i) x)
  let h := fun i => P (fderiv ℝ (w i) x)
  obtain ⟨hf, ht⟩ := jet_constants w x hs (fun i => (hdiff i).1)
  have hzero (i) (hi : ¬ S i) : h i = 0 ∧ T (w i) = 0 := by
    obtain ⟨h₁, h₂⟩ := jet_zero _ _ (hout i hi)
    simp only [h, h₁, P.map_zero, T, h₂, Finset.sum_const_zero, and_self]
  refine ⟨g, h, U j x, V j x, ?_, ?_, ?_, ?_, ?_⟩
  · unfold h
    rw [← _root_.map_sum, hf, P.map_zero]
  · unfold T
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun _ _ => ht _
  · have hp : P d = (∑ i, w i x * g i) + ∑ i, U i x * h i := by
      have hd : d = (∑ i, w i x • fderiv ℝ (U i) x) + ∑ i, U i x • fderiv ℝ (w i) x :=
        jet_product w U x hdiff
      rw [hd, P.map_add]
      simp only [_root_.map_sum, map_smul, smul_eq_mul, g, h]
    rw [← hp]
    exact (jetProjection_self v d).symm
  · apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine Finset.sum_le_sum fun i _ => Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact jetProjection_sq v d _
  intro i
  refine ⟨?_, fun hi => (hclose i j (Classical.byContradiction fun hh => hi (hzero i hh).1) hj).2,
    fun hi => (hclose i j (Classical.byContradiction fun hh => hi (hzero i hh).2) hj).1⟩
  intro hi
  have hi' : S i := by
    by_contra hn
    exact hi.ne (hout i hn).eq_of_nhds.symm
  exact (jetProjection_sq v d _).trans (Finset.sum_le_sum fun _ _ => he i hi' _)

end DifferentialGeometry.PDE.RicciFlow
end
