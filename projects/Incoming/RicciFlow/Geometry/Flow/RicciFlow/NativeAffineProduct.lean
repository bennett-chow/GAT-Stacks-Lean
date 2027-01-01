/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace

/-! # Affine product identity for the stationary metric -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A chart field with constant real derivative commuting with J. -/
def nativeAffineJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E → E) (A : E →L[ℝ] E) : Prop :=
  (∀ p, HasFDerivAt u A p) ∧ ∀ v, A (Complex.I • v) = Complex.I • A v

/-- The zeroth-order identity on constant vectors gives the
identity on arbitrary affine holomorphic fields. -/
def nativeAffineProductContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
    ∀ z ∈ U, ∀ {m : ℕ} (e : Module.Basis (Fin m) ℝ E) (L : E → ℝ),
    Matrix.of (fun i j => G z (e i) (e j)) = 1 →
    let Γ := nativeKahlerGamma G
    (∀ v w, nativeMetricTrace e z (fun p => G p v w) =
      nativeKahlerForcing L v w z - 2 * ∑ i, G z (Γ z v (e i)) (Γ z w (e i))) →
    ∀ (u w : E → E) (A D : E →L[ℝ] E), nativeAffineJet u A → nativeAffineJet w D →
      nativeMetricTrace e z (fun p => G p (u p) (w p)) =
        nativeKahlerForcing L (u z) (w z) z -
          2 * ∑ i, G z (A (e i) + Γ z (u z) (e i)) (D (e i) + Γ z (w z) (e i))

open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection
open private trace_rotation from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
local notation "Frame" => Module.Basis (Fin m) ℝ E
local notation "B" => (E →L[ℝ] E →L[ℝ] ℝ)

private theorem affine_regular (u : E → E) (A : E →L[ℝ] E) (hu : ∀ p, HasFDerivAt u A p) :
    ContDiff ℝ ∞ u := by
  refine contDiff_infty_iff_fderiv.mpr ⟨fun z => (hu z).differentiableAt, ?_⟩
  have he : fderiv ℝ u = fun _ => A := funext fun p => (hu p).fderiv
  rw [he]
  exact contDiff_const

private theorem affine_hessian (G : E → B) (z : E) (hd : ContDiffAt ℝ ∞ G z)
    (u w : E → E) (A D : E →L[ℝ] E)
    (hu : ∀ p, HasFDerivAt u A p) (hw : ∀ p, HasFDerivAt w D p) (v : E) :
    fderiv ℝ (fderiv ℝ (fun p => G p (u p) (w p))) z v v =
      fderiv ℝ (fderiv ℝ G) z v v (u z) (w z) +
      2 * (fderiv ℝ G z v (A v) (w z) + fderiv ℝ G z v (u z) (D v) + G z (A v) (D v)) := by
  let f := fun p => G p (u p) (w p)
  have eq : (fun p => fderiv ℝ f p v) =ᶠ[𝓝 z]
      fun p => G p (u p) (D v) + G p (A v) (w p) + fderiv ℝ G p v (u p) (w p) := by
    filter_upwards [(hd.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
    have h := (hp.differentiableAt_one.hasFDerivAt.clm_apply (hu p)).clm_apply (hw p)
    unfold f
    rw [h.fderiv]
    simp [add_assoc]
  have df : DifferentiableAt ℝ (fderiv ℝ f) z := by
    have hs : ContDiffAt ℝ ∞ f z :=
      (hd.clm_apply (affine_regular u A hu).contDiffAt).clm_apply (affine_regular w D hw).contDiffAt
    exact (hs.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have d := (hd.differentiableAt (by simp)).hasFDerivAt
  have d₂ := (hd.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have h₁ := (d.clm_apply (hu z)).clm_apply (hasFDerivAt_const (𝕜 := ℝ) (D v) z)
  have h₂ := (d.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (A v) z)).clm_apply (hw z)
  have h₃ := ((d₂.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v z)).clm_apply (hu z)).clm_apply (hw z)
  have h₄ := ((h₁.fun_add h₂).fun_add h₃).fderiv
  have hv := congrArg (fun L => L v) (eq.fderiv_eq.trans h₄)
  rw [fderiv_clm_apply df (differentiableAt_const v)] at hv
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, zero_add] at hv
  unfold f at hv
  linarith only [hv]

private theorem metric_hessian (G : E → B) (z : E) (hd : ContDiffAt ℝ ∞ G z)
    (u w v : E) :
    fderiv ℝ (fderiv ℝ (fun p => G p u w)) z v v =
      fderiv ℝ (fderiv ℝ G) z v v u w := by
  simpa using affine_hessian G z hd (fun _ => u) (fun _ => w) 0 0
    (hasFDerivAt_const u) (hasFDerivAt_const w) v

private theorem jet_symmetry (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (z : E) (hz : z ∈ U) (v a b : E) :
    fderiv ℝ G z v a b = fderiv ℝ G z v b a := by
  have he : (fun p => G p a b) =ᶠ[𝓝 z] (fun p => G p b a) := by
    filter_upwards [h.1.1.mem_nhds hz] with p hp using h.1.2.2.1 p hp a b
  have ht := metric_derivative G z ((h.2 z hz).1.differentiableAt (by simp)) v
  rw [← ht, ← ht b a, he.fderiv_eq]

variable [FiniteDimensional ℂ E]

private theorem derivative_sum (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (z : E) (hz : z ∈ U) (e : Frame) (he : Matrix.of (fun i j => G z (e i) (e j)) = 1)
    (A : E →L[ℝ] E) (ha : ∀ v, A (Complex.I • v) = Complex.I • A v) (w : E) :
    ∑ i, fderiv ℝ G z (e i) (A (e i)) w =
      ∑ i, G z (A (e i)) (nativeKahlerGamma G z w (e i)) := by
  obtain ⟨_, _, hs, _, hm, hl⟩ := native_kahler_connection E U G h z hz
  let T := fderiv ℝ G z
  let q : B := (T.flip w).flip.comp A
  have hrot := trace_rotation (G z) e he (h.1.2.2.1 z hz) (h.1.2.2.2.1 z hz) q
  have h₁ (u : E) : q u u = T u (A u) w := jet_symmetry G U h z hz u w (A u)
  have h₂ (u : E) : 2 * G z (A u) (nativeKahlerGamma G z w u) =
      q u u + q (Complex.I • u) (Complex.I • u) := by
    have hc := hm u (A u) w
    rw [hs u w] at hc
    rw [h₁, h₁, ha]
    unfold T
    linarith only [hc, hl u (A u) w]
  have h₃ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h₂ (e i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrot] at h₃
  simp only [h₁, T] at h₃
  linarith only [h₃]

end Chart

/-- Apply the real product rule twice. The two single-derivative
terms are converted by rotating the whole orthonormal trace. -/
theorem native_affine_product : nativeAffineProductContract := by
  intro E _ _ _ U G h z hz m e L he Γ h₀ u w A D hu hw
  have hd := (h.2 z hz).1
  have h₁ := derivative_sum G U h z hz e he A hu.2 (w z)
  have h₂ := derivative_sum G U h z hz e he D hw.2 (u z)
  have hd₂ (i : Fin m) :
      fderiv ℝ G z (e i) (u z) (D (e i)) = fderiv ℝ G z (e i) (D (e i)) (u z) :=
    jet_symmetry G U h z hz _ _ _
  have hs (i : Fin m) :
      G z (Γ z (u z) (e i)) (D (e i)) = G z (D (e i)) (Γ z (u z) (e i)) :=
    h.1.2.2.1 z hz _ _
  have h₃ := h₀ (u z) (w z)
  unfold nativeMetricTrace at h₃ ⊢
  simp only [metric_hessian G z hd] at h₃
  simp only [affine_hessian G z hd u w A D hu.1 hw.1, hd₂,
    map_add, add_apply, hs, Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
  dsimp only [Γ] at *
  linarith only [h₃]

end DifferentialGeometry.PDE.RicciFlow
end
