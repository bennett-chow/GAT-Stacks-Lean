/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCount

/-! # Transverse counts in bounded projective coordinates -/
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

open MvPolynomial

/-- Count transverse points for linear projections of a normalized
tuple. Only its ratios are required to satisfy the affine equations. -/
def nativeDiscMarkingSliceContract : Prop :=
  ∀ {n k : ℕ} (P : Fin k → MvPolynomial (Fin n) ℂ), k ≤ n →
    let Q := fun y i => MvPolynomial.eval y (P i)
    ∃ N : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (S : Set E) (w : E → Fin n → ℂ) (o l : Fin n),
      let u := fun z j => w z j / w z l
      Set.InjOn u S →
      (∀ z ∈ S, DifferentiableAt ℂ w z ∧ w z o = 1 ∧ w z l ≠ 0 ∧ Q (u z) = 0 ∧
        Function.Surjective (fderiv ℂ Q (u z))) →
      ∀ (L : (Fin n → ℂ) →L[ℂ] (Fin (n - k) → ℂ)) (b : Fin (n - k) → ℂ)
        (B : Set E), B ⊆ S →
        (∀ z ∈ B, L (w z) = b ∧
          ∃ G : EuclideanSpace ℂ (Fin (n - k)) → E, G 0 = z ∧
            DifferentiableAt ℂ G 0 ∧ (∀ᶠ a in 𝓝 0, G a ∈ S) ∧
            Function.Surjective (fderiv ℂ (L ∘ w ∘ G) 0)) →
        B.Finite ∧ B.ncard ≤ N

private lemma joint_kernel {n k : ℕ} (hk : k ≤ n)
    (A : (Fin n → ℂ) →L[ℂ] (Fin k → ℂ)) (B : (Fin n → ℂ) →L[ℂ] (Fin (n - k) → ℂ))
    (ha : Function.Surjective A)
    (hb : ∀ v, ∃ w, A w = 0 ∧ B w = v) : ∀ v, A v = 0 → B v = 0 → v = 0 := by
  let T := A.toLinearMap.prod B.toLinearMap
  have ht : Function.Surjective T := by
    rintro ⟨x, y⟩
    obtain ⟨u, hu⟩ := ha x
    obtain ⟨w, hw, he⟩ := hb (y - B u)
    refine ⟨w + u, ?_⟩
    change (A (w + u), B (w + u)) = (x, y)
    rw [map_add, map_add, hw, he, hu, zero_add, sub_add_cancel]
  have hd : Module.finrank ℂ (Fin n → ℂ) =
      Module.finrank ℂ ((Fin k → ℂ) × (Fin (n - k) → ℂ)) := by
    simp [Module.finrank_prod, Nat.add_sub_of_le hk]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := T)).mpr ht
  intro v hv he
  apply hi
  rw [_root_.map_zero]
  exact Prod.ext hv he

private lemma normalized_row {n j : ℕ} (w : Fin n → ℂ) (o l : Fin n)
    (hw : w o = 1) (hl : w l ≠ 0) (L : (Fin n → ℂ) →L[ℂ] (Fin j → ℂ)) (b : Fin j → ℂ) :
    let A := L - (ContinuousLinearMap.proj o).smulRight b
    w l • A (fun i => w i / w l) = L w - b := by
  intro A
  rw [← map_smul]
  have he : w l • (fun i => w i / w l) = w := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [he]
  change L w - w o • b = L w - b
  rw [hw, one_smul]

private lemma transverse_row {n k : ℕ} (hk : k ≤ n)
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Q : (Fin n → ℂ) → Fin k → ℂ) (u : D → Fin n → ℂ) (d : D → ℂ)
    (H : D → Fin (n - k) → ℂ) (b : Fin (n - k) → ℂ)
    (A : (Fin n → ℂ) →L[ℂ] (Fin (n - k) → ℂ))
    (hq : DifferentiableAt ℂ Q (u 0)) (hu : DifferentiableAt ℂ u 0)
    (hd : DifferentiableAt ℂ d 0) (h₀ : A (u 0) = 0)
    (hQ : Function.Surjective (fderiv ℂ Q (u 0))) (hH : Function.Surjective (fderiv ℂ H 0))
    (hs : ∀ᶠ z in 𝓝 0, Q (u z) = 0) (he : ∀ᶠ z in 𝓝 0, d z • A (u z) = H z - b) :
    ∀ v, fderiv ℂ Q (u 0) v = 0 → A v = 0 → v = 0 := by
  have hz : (fderiv ℂ Q (u 0)).comp (fderiv ℂ u 0) = 0 := by
    have h : Q ∘ u =ᶠ[𝓝 0] fun _ => 0 := hs
    rw [← fderiv_comp 0 hq hu, h.fderiv_eq]
    exact (hasFDerivAt_const (𝕜 := ℂ) _ _).fderiv
  have hj : d 0 • (A.comp (fderiv ℂ u 0)) = fderiv ℂ H 0 := by
    have h : (fun z => d z • (A ∘ u) z) =ᶠ[𝓝 0] fun z => H z - b := he
    have h' := h.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_fun_smul hd (A.differentiableAt.comp _ hu), fderiv_sub_const,
      fderiv_comp _ A.differentiableAt hu, A.hasFDerivAt.fderiv, Function.comp_apply, h₀] at h'
    simpa using h'
  apply joint_kernel hk _ A hQ
  intro v
  obtain ⟨w, hw⟩ := hH v
  refine ⟨d 0 • fderiv ℂ u 0 w, ?_, ?_⟩
  · rw [map_smul, show fderiv ℂ Q (u 0) (fderiv ℂ u 0 w) = 0 from DFunLike.congr_fun hz w,
      smul_zero]
  rw [map_smul]
  exact (DFunLike.congr_fun hj w).trans hw

open private polynomial_smooth from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal

/-- The same affine count works in the normalized tuple. The
derivative of the denominator is multiplied by the zero slice equation. -/
theorem native_disc_marking_slice : nativeDiscMarkingSliceContract := by
  intro n k P hk Q
  obtain ⟨N, hN⟩ := native_disc_marking_count P hk
  refine ⟨N, ?_⟩
  intro E _ _ S w o l u hi hs L b B hB hb
  let A := L - (ContinuousLinearMap.proj o).smulRight b
  have hcount : ∀ p ∈ u '' B, Q p = 0 ∧ A p = 0 ∧
      ∀ v, fderiv ℂ Q p v = 0 → A v = 0 → v = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hw, ho, hl, hq, hsur⟩ := hs z (hB hz)
    obtain ⟨he, G, hG, hg, hS, hH⟩ := hb z hz
    have ha : A (u z) = 0 :=
      (smul_eq_zero.mp (
        (normalized_row (w z) o l ho hl L b).trans (sub_eq_zero.mpr he))).resolve_left
        hl
    refine ⟨hq, ha, ?_⟩
    have h₁ : DifferentiableAt ℂ (w ∘ G) 0 := by
      rw [← hG] at hw
      exact hw.comp _ hg
    have h₂ : DifferentiableAt ℂ (u ∘ G) 0 := by
      apply differentiableAt_pi.mpr
      intro i
      have hne : (fun a => (w ∘ G) a l) 0 ≠ 0 := by
        simpa only [Function.comp_apply, hG] using hl
      change DifferentiableAt ℂ (fun a => (w ∘ G) a i / (w ∘ G) a l) 0
      simp only [div_eq_mul_inv]
      exact (differentiableAt_pi.mp h₁ i).mul ((differentiableAt_pi.mp h₁ l).inv hne)
    have hd : ContDiff ℂ 2 Q := contDiff_pi.mpr fun i => polynomial_smooth (P i)
    rw [← hG] at ha hsur ⊢
    refine transverse_row hk Q (u ∘ G) (fun a => w (G a) l) (L ∘ w ∘ G) b A
      (hd.differentiable (by decide) _) h₂ (differentiableAt_pi.mp h₁ l) ha hsur hH ?_ ?_
    · exact hS.mono fun _ h => (hs _ h).2.2.2.1
    exact hS.mono fun _ h => normalized_row _ _ _ (hs _ h).2.1 (hs _ h).2.2.1 L b
  obtain ⟨hf, hle⟩ := hN A 0 (u '' B) hcount
  exact ⟨hf.of_finite_image (hi.mono hB), (hi.mono hB).ncard_image ▸ hle⟩

end DifferentialGeometry.PDE.RicciFlow
end
