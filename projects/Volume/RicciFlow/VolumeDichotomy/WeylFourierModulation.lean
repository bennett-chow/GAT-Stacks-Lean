/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WeylFourierSymbol
import RicciFlow.VolumeDichotomy.WeylFourierAdjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Conjugation of the transpose heat operator by an oscillatory test -/

noncomputable section
open Set Filter Function Matrix DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.ParabolicFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => ℝ × E
local notation "Idx" => Fin (Module.finrank ℝ E)
private abbrev e (i : Idx) : X := (0, chartModelBasis E i)

/-- Real phase as a linear functional, with parabolic dilation of frequencies. -/
def phase (h τ : ℝ) (ξ : E →L[ℝ] ℝ) : X →L[ℝ] ℝ :=
  (τ / h^2) • ContinuousLinearMap.fst ℝ ℝ E +
    h⁻¹ • (ξ.comp (ContinuousLinearMap.snd ℝ ℝ E))

/-- The negative Fourier character of a prescribed real covector. -/
def wave {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (l : Z →L[ℝ] ℝ) (z : Z) : ℂ := Complex.exp (-Complex.I * (l z : ℂ))

section Wave
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem wave_smooth (l : Z →L[ℝ] ℝ) : ContDiff ℝ ∞ (wave l) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp l.contDiff)).cexp

theorem norm_wave (l : Z →L[ℝ] ℝ) (z : Z) : ‖wave l z‖ = 1 := by
  simp [wave, Complex.norm_exp]

private theorem dir_wave (l : Z →L[ℝ] ℝ) (v z : Z) :
    dir v (wave l) z = wave l z * (-Complex.I * (l v : ℂ)) := by
  let F := (-Complex.I) • Complex.ofRealCLM.comp l
  have hh : HasFDerivAt (wave l) ((Complex.exp (F z)) • F) z := F.hasFDerivAt.cexp
  exact DFunLike.congr_fun hh.fderiv v

private theorem wave_first (l : Z →L[ℝ] ℝ) {b : Z → ℂ} {z : Z}
    (hb : DifferentiableAt ℝ b z) (v : Z) :
    dir v (fun y => wave l y * b y) z =
      wave l z * (dir v b z + (-Complex.I * (l v : ℂ)) * b z) := by
  rw [dir_mul ((wave_smooth l).differentiable (by simp) z) hb, dir_wave]
  ring

private theorem wave_second (l : Z →L[ℝ] ℝ) {b : Z → ℂ} {Ω : Set Z}
    (hΩ : IsOpen Ω) {z : Z} (hz : z ∈ Ω) (hb : ContDiffOn ℝ ∞ b Ω) (v w : Z) :
    dir v (dir w (fun y => wave l y * b y)) z =
      wave l z * (dir v (dir w b) z + (-Complex.I * (l w : ℂ)) * dir v b z +
        (-Complex.I * (l v : ℂ)) * dir w b z +
        (-Complex.I * (l v : ℂ)) * (-Complex.I * (l w : ℂ)) * b z) := by
  let c := -Complex.I * (l w : ℂ)
  let a := fun y => dir w b y + c * b y
  have he : dir w (fun y => wave l y * b y) =ᶠ[𝓝 z] fun y => wave l y * a y := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact wave_first l ((hb.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)) w
  have hd := (hb.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hwd := ((dir_smoothOn hΩ hb w).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ a z := hwd.add (hd.const_mul c)
  change fderiv ℝ _ z v = _
  rw [he.fderiv_eq]
  change dir v (fun y => wave l y * a y) z = _
  rw [wave_first l ha]
  have hev : dir v a z = dir v (dir w b) z + c * dir v b z := by
    change fderiv ℝ (fun y => dir w b y + c * b y) z v = _
    rw [fderiv_fun_add hwd (hd.const_mul c), fderiv_const_mul hd c]
    rfl
  rw [hev]
  dsimp [a,c]
  ring
end Wave

/-- First-order term in the amplitude after parabolic dilation. -/
def transport (ξ : E →L[ℝ] ℝ) (A : X → Matrix Idx Idx ℝ) (β : X → Idx → ℝ)
    (a : X → ℂ) (z : X) : ℂ :=
  Complex.I * ((∑ i, ∑ j, ((ξ (chartModelBasis E i) : ℂ) *
    dir (e j) (fun y => (A y i j : ℂ)*a y) z +
    (ξ (chartModelBasis E j) : ℂ) * dir (e i) (fun y => (A y i j : ℂ)*a y) z)) +
    ∑ k, (ξ (chartModelBasis E k) : ℂ) * (β z k : ℂ) * a z)

/-- Exact conjugation identity at every nonzero scale. The remainder uses only first powers
of the normalized frequency and a second term independent of frequency. -/
theorem adjoint_wave {Ω : Set X} (hΩ : IsOpen Ω) {z : X} (hz : z ∈ Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {a : X → ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun p => β p i) Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (h τ : ℝ) (hh : h ≠ 0) (ξ : E →L[ℝ] ℝ) :
    (h : ℂ)^2 * adjoint A β (fun y => wave (phase h τ ξ) y * a y) z =
      wave (phase h τ ξ) z * (parabolicPrincipalSymbol (A z) τ ξ * a z +
      (h : ℂ) * transport ξ A β a z + (h : ℂ)^2 * adjoint A β a z) := by
  let l := phase h τ ξ
  let W := wave l z
  let F := fun i j (y : X) => (A y i j : ℂ) * a y
  let B := fun k (y : X) => (β y k : ℂ) * a y
  let U := fun i => (ξ (chartModelBasis E i) : ℂ)
  have hi : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hp (i : Idx) : (l (e i) : ℂ) = U i / (h : ℂ) := by
    simp [l,phase,e,U,div_eq_inv_mul]
  have ht : (l (1,0) : ℂ) = (τ : ℂ) / (h : ℂ)^2 := by simp [l,phase]
  have hsec (i j : Idx) :
      -(h : ℂ)^2 * dir (e j) (dir (e i) (fun y => (A y i j : ℂ) * (wave l y * a y))) z =
        W * ((A z i j : ℂ)*U i*U j*a z) +
        W*(h : ℂ)*Complex.I*(U i*dir (e j) (F i j) z + U j*dir (e i) (F i j) z) -
        W*(h : ℂ)^2*dir (e j) (dir (e i) (F i j)) z := by
    have he : (fun y => (A y i j : ℂ) * (wave l y * a y)) = fun y => wave l y * F i j y := by
      funext y; dsimp only [F]; ring
    have hF : ContDiffOn ℝ ∞ (F i j) Ω :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hA i j)).mul ha
    rw [he, wave_second l hΩ hz hF]
    rw [hp i, hp j]
    dsimp only [W,F]
    field_simp [hi]
    ring_nf
    simp [Complex.I_sq]
  have hfirst (k : Idx) :
      -(h : ℂ)^2 * dir (e k) (fun y => (β y k : ℂ) * (wave l y * a y)) z =
        W*(h : ℂ)*Complex.I*(U k*(β z k : ℂ)*a z) -
          W*(h : ℂ)^2*dir (e k) (B k) z := by
    have he : (fun y => (β y k : ℂ) * (wave l y * a y)) = fun y => wave l y * B k y := by
      funext y; dsimp only [B]; ring
    have hB : ContDiffOn ℝ ∞ (B k) Ω := (Complex.ofRealCLM.contDiff.comp_contDiffOn (hβ k)).mul ha
    rw [he, wave_first l ((hB.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)), hp]
    dsimp only [W,B]
    field_simp [hi]; ring
  have htime :
      -(h : ℂ)^2 * dir (1,0) (fun y => wave l y * a y) z =
        W*(Complex.I*(τ : ℂ)*a z) - W*(h : ℂ)^2 * dir (1,0) a z := by
    rw [wave_first l ((ha.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)), ht]
    dsimp only [W]
    field_simp [hi]; ring
  have hmain :
      parabolicPrincipalSymbol (A z) τ ξ =
        (∑ i, ∑ j, (A z i j : ℂ)*U i*U j) + Complex.I*(τ : ℂ) := by
    simp only [parabolicPrincipalSymbol, dotProduct, mulVec, Finset.mul_sum, Complex.ofReal_sum,
      Complex.ofReal_mul, U]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  change (h : ℂ)^2 * adjoint A β (fun y => wave l y * a y) z = W * _
  rw [hmain]
  change (h : ℂ)^2 * (-(∑ i : Idx, ∑ j : Idx, dir (e j) (dir (e i)
      (fun y => (A y i j : ℂ) * (wave l y * a y))) z) -
    (∑ k : Idx, dir (e k) (fun y => (β y k : ℂ) * (wave l y * a y)) z) -
    dir (1,0) (fun y => wave l y * a y) z) = _
  rw [show ∀ x y t : ℂ, (h : ℂ)^2 * (-x-y-t) =
    (-(h : ℂ)^2)*x + (-(h : ℂ)^2)*y + (-(h : ℂ)^2)*t by intros; ring]
  simp only [Finset.mul_sum]
  simp_rw [hsec, hfirst, htime]
  simp only [transport, adjoint, U, F, B, e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    add_mul, mul_sub, mul_add, mul_neg, Finset.mul_sum, Finset.sum_mul]
  ring_nf
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

end RicciFlow.VolumeDichotomy.ParabolicFourier
