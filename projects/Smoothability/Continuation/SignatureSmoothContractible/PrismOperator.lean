import Continuation.SignatureSmoothContractible.PrismSigns
import Continuation.SignatureSmoothContractible.PrismSimplex
import Continuation.SignatureSmoothNaturality.CohomologyMap

/-! The signed cochain prism on the original cochain pullbacks. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F)

/-- The prism operator `(P c) σ = ∑ᵢ (-1)^i c (F ∘ (id × σ) ∘ ρᵢ)`. -/
def prismOperator (n : ℕ) : SmoothCochain I' N (n + 1) →ₗ[ℝ] SmoothCochain I M n where
  toFun c σ := ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * c (prismSimplex hF σ i)
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem prismOperator_apply (n : ℕ) (c : SmoothCochain I' N (n + 1)) (σ : SmoothSimplex I M n) :
    prismOperator hF n c σ = ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * c (prismSimplex hF σ i) :=
  rfl

/-- The chain homotopy identity in degree `0`: `P δ = F₁^# - F₀^#`. -/
theorem prismOperator_smoothCoboundary_zero (c : SmoothCochain I' N 0) :
    prismOperator hF 0 (smoothCoboundary 0 c) =
      homCochainPullback (fun x => F (1, x)) (contMDiff_slice hF 1) 0 c -
        homCochainPullback (fun x => F (0, x)) (contMDiff_slice hF 0) 0 c := by
  funext σ
  have h := prism_double_sum (n := 0) (fun i p => c ((prismSimplex hF σ i).face p))
    (fun j _ => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  simp only [Fin.sum_univ_zero, mul_zero, Finset.sum_const_zero, add_zero] at h
  rw [prismSimplex_face_zero, prismSimplex_face_last] at h
  exact h

/-- The chain homotopy identity in positive degree: `δ P + P δ = F₁^# - F₀^#`. -/
theorem smoothCoboundary_prismOperator_add (m : ℕ) (c : SmoothCochain I' N (m + 1)) :
    smoothCoboundary m (prismOperator hF m c) +
        prismOperator hF (m + 1) (smoothCoboundary (m + 1) c) =
      homCochainPullback (fun x => F (1, x)) (contMDiff_slice hF 1) (m + 1) c -
        homCochainPullback (fun x => F (0, x)) (contMDiff_slice hF 0) (m + 1) c := by
  funext σ
  have h := prism_double_sum (n := m + 1) (fun i p => c ((prismSimplex hF σ i).face p))
    (fun j q => c (prismSimplex hF (σ.face q) j))
    (fun j q hq => congrArg c (prismSimplex_face_low hF σ hq))
    (fun j q hq => congrArg c (prismSimplex_face_high hF σ hq))
    (fun j => congrArg c (prismSimplex_face_diag hF σ j))
  rw [prismSimplex_face_zero, prismSimplex_face_last] at h
  rw [Pi.add_apply, add_comm]
  exact h

end IndexTheory.DeRham
