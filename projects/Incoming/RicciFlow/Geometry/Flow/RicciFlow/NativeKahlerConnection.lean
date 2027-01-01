/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerSwap

/-! # Real connection coefficients in holomorphic coordinates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "J" => (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : E →L[ℝ] E)
local notation "B" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- A smooth positive chart metric with the derivative identity
of a closed form, in the given complex coordinates. -/
def nativePositiveChart (U : Set E) (G : E → B) : Prop :=
  nativeClosedChart U (fun z a b => G z a b) ∧
    ∀ z ∈ U, ContDiffAt ℝ ∞ G z ∧ ∀ v : E, v ≠ 0 → 0 < G z v v

/-- Raise the differentiated metric after projection onto the
complex linear part. The value off the chart is immaterial. -/
def nativeKahlerGamma (G : E → B) (z a : E) : E →L[ℝ] E :=
  (G z).inverse.comp ((2 : ℝ)⁻¹ •
    (fderiv ℝ G z a - (fderiv ℝ G z (Complex.I • a)).comp J))

/-- First-slot smooth dependence, symmetry, complex linearity,
compatibility and the exact lowered formula on the chart. -/
def nativeConnectionData (U : Set E) (G : E → B) : Prop :=
  let Γ := nativeKahlerGamma G
  ∀ z ∈ U, (G z).IsInvertible ∧
    (∀ a, ContDiffAt ℝ ∞ (fun y => Γ y a) z) ∧
    (∀ a b, Γ z a b = Γ z b a) ∧
    (∀ a b, Γ z a (Complex.I • b) = Complex.I • Γ z a b) ∧
    (∀ a b u, fderiv ℝ G z a b u = G z (Γ z a b) u + G z b (Γ z a u)) ∧
    ∀ a b u, 2 * G z (Γ z a b) u =
      fderiv ℝ G z a b u - fderiv ℝ G z (Complex.I • a) (Complex.I • b) u

/-- Construct the coordinate connection directly from G. -/
def nativeKahlerConnectionContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ),
    nativePositiveChart U G → nativeConnectionData U G

private theorem metric_invertible [FiniteDimensional ℂ E] (g : B)
    (hp : ∀ v : E, v ≠ 0 → 0 < g v v) : g.IsInvertible := by
  have hi : Function.Injective g.toLinearMap := by
    intro a b hab
    by_contra hn
    have h₁ := hp (a - b) (sub_ne_zero.mpr hn)
    change g a = g b at hab
    rw [map_sub g, hab, sub_self] at h₁
    exact lt_irrefl (0 : ℝ) h₁
  have hf : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    let e : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hb : Function.Bijective g.toLinearMap :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective g.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

private theorem gamma_regular [FiniteDimensional ℂ E] (G : E → B) (z : E)
    (hd : ContDiffAt ℝ ∞ G z) (hi : (G z).IsInvertible) (a : E) :
    ContDiffAt ℝ ∞ (fun y => nativeKahlerGamma G y a) z := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hinv : ContDiffAt ℝ ∞ (fun y => (G y).inverse) z :=
    hi.contDiffAt_map_inverse.comp z hd
  have hf (b : E) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ G y b) z :=
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact hinv.clm_comp (ContDiffAt.const_smul (2 : ℝ)⁻¹ ((hf a).sub
    ((hf (Complex.I • a)).clm_comp (contDiffAt_const (c := J)))))

private theorem gamma_lower (G : E → B) (z : E) (hi : (G z).IsInvertible) (a b u : E) :
    2 * G z (nativeKahlerGamma G z a b) u =
      fderiv ℝ G z a b u - fderiv ℝ G z (Complex.I • a) (Complex.I • b) u := by
  unfold nativeKahlerGamma
  rw [ContinuousLinearMap.comp_apply, hi.self_apply_inverse]
  change 2 * ((2 : ℝ)⁻¹ * (fderiv ℝ G z a b u -
    fderiv ℝ G z (Complex.I • a) (Complex.I • b) u)) = _
  ring

private theorem metric_derivative (G : E → B) (z : E) (hd : DifferentiableAt ℝ G z)
    (a b u : E) : fderiv ℝ (fun p => G p b u) z a = fderiv ℝ G z a b u := by
  have h := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) b z)).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) u z)).fderiv
  simpa using congrArg (fun L => L a) h

private theorem metric_skew (g : B)
    (h : ∀ a b, g (Complex.I • a) (Complex.I • b) = g a b) (a b : E) :
    g (Complex.I • a) b = -g a (Complex.I • b) := by
  have h₁ := h a (Complex.I • b)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h₁
  linarith only [h₁]

/-- Raise the projected derivative. The antisymmetric part of
the ordinary derivative cancels that of its J-translate by
closedness. Hermitian skew symmetry gives compatibility. -/
theorem native_kahler_connection : nativeKahlerConnectionContract := by
  intro V _ _ _ U G h
  unfold nativeConnectionData
  intro Γ z hz
  obtain ⟨⟨hu, _, hs, hj, hc⟩, hpos⟩ := h
  obtain ⟨hd, hp⟩ := hpos z hz
  have hi := metric_invertible (G z) hp
  let T := fderiv ℝ G z
  have he := metric_derivative G z (hd.differentiableAt (by simp))
  have ts (a b u : V) : T a b u = T a u b := by
    have h₁ : (fun p => G p b u) =ᶠ[𝓝 z] (fun p => G p u b) := by
      filter_upwards [hu.mem_nhds hz] with p h₀ using hs p h₀ b u
    dsimp only [T]
    rw [← he, ← he a u b, h₁.fderiv_eq]
  have tj (a b u : V) : T a (Complex.I • b) (Complex.I • u) = T a b u := by
    have h₁ : (fun p => G p (Complex.I • b) (Complex.I • u)) =ᶠ[𝓝 z]
        (fun p => G p b u) := by
      filter_upwards [hu.mem_nhds hz] with p h₀ using hj p h₀ b u
    dsimp only [T]
    rw [← he, ← he a b u, h₁.fderiv_eq]
  have tc (a b u : V) : T a b u = T b a u + T (Complex.I • u) a (Complex.I • b) := by
    simpa only [he] using hc z hz a b u
  have hl (a b u : V) : 2 * G z (Γ z a b) u = T a b u -
      T (Complex.I • a) (Complex.I • b) u := gamma_lower G z hi a b u
  refine ⟨hi, gamma_regular G z hd hi, ?_, ?_, ?_, hl⟩
  · intro a b
    apply hi.injective
    ext u
    have h₁ := tc (Complex.I • a) (Complex.I • b) u
    rw [tj (Complex.I • u)] at h₁
    linarith only [hl a b u, hl b a u, tc a b u, h₁]
  · intro a b
    apply hi.injective
    ext u
    have h₁ := hl a (Complex.I • b) u
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg (T _), neg_apply,
      metric_skew (T a) (tj a)] at h₁
    have h₂ := hl a b (Complex.I • u)
    rw [tj (Complex.I • a)] at h₂
    rw [metric_skew (G z) (hj z hz)]
    linarith only [h₁, h₂]
  · intro a b u
    have h₁ := hl a u b
    rw [ts a u b, metric_skew (T _) (tj _), ts _ u (Complex.I • b)] at h₁
    have h₂ : G z b (Γ z a u) = G z (Γ z a u) b := hs z hz b (Γ z a u)
    rw [h₂]
    change T a b u = _
    linarith only [h₁, hl a b u]

end DifferentialGeometry.PDE.RicciFlow
end
