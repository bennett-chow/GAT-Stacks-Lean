/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogHessian

/-! # The stationary Kähler metric equation in a real frame -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Negative real trace of the ordinary Hessian in a pointwise
orthonormal frame frozen at z. -/
def nativeMetricTrace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (e : Module.Basis (Fin m) ℝ E) (z : E) (f : E → ℝ) : ℝ :=
  -(∑ i, fderiv ℝ (fderiv ℝ f) z (e i) (e i))

/-- Combine the log volume calculation with the chart identities.
The given log volume may have been computed in a different basis. -/
def nativeKahlerTraceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
    ∀ z ∈ U, ∀ {m : ℕ} (e : Module.Basis (Fin m) ℝ E) (L : E → ℝ),
    Matrix.of (fun i j => G z (e i) (e j)) = 1 → ContDiffAt ℝ ∞ L z →
    (∀ v, 2 * fderiv ℝ (fderiv ℝ L) z v v =
      (∑ i, fderiv ℝ (fderiv ℝ (fun p => G p (e i) (e i))) z v v) -
        ∑ i, ∑ j, fderiv ℝ (fun p => G p (e i) (e j)) z v *
          fderiv ℝ (fun p => G p (e j) (e i)) z v) →
    let Γ := nativeKahlerGamma G
    ∀ v w, nativeMetricTrace e z (fun p => G p v w) =
      nativeKahlerForcing L v w z - 2 * ∑ i, G z (Γ z v (e i)) (Γ z w (e i))

open private metric_derivative metric_skew from
  RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
local notation "Frame" => Module.Basis (Fin m) ℝ E
local notation "J" => (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : E →L[ℝ] E)
local notation "B" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- An orthonormal basis for the pointwise metric resolves the
identity, regardless of the norm used on the model space. -/
theorem native_frame_resolve (g : B) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1) (x : E) :
    ∑ i, g (e i) x • e i = x := by
  have h (i j : Fin m) : g (e i) (e j) = if i = j then 1 else 0 := by
    simpa only [Matrix.of_apply, Matrix.one_apply] using
      congrArg (fun A => A i j) he
  have hc (i : Fin m) : g (e i) x = e.repr x i := by
    conv_lhs => rw [← e.sum_repr x]
    rw [map_sum]
    simp [h]
  simp only [hc, e.sum_repr]

private theorem trace_rotation (g : B) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1)
    (hs : ∀ a b, g a b = g b a)
    (hj : ∀ a b, g (Complex.I • a) (Complex.I • b) = g a b) (q : B) :
    ∑ i, q (Complex.I • e i) (Complex.I • e i) = ∑ i, q (e i) (e i) := by
  have he₁ (i : Fin m) : q (J (e i)) (J (e i)) =
      ∑ j, g (e j) (J (e i)) * q (J (e i)) (e j) := by
    have h := congrArg (q (J (e i))) (native_frame_resolve g e he (J (e i)))
    simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
  have he₂ (j : Fin m) : ∑ i, g (e j) (J (e i)) • J (e i) = e j := by
    have h := congrArg J (native_frame_resolve g e he (J (e j)))
    have h₁ (i) : g (e i) (J (e j)) = -g (e j) (J (e i)) := by
      rw [hs]
      exact metric_skew g hj _ _
    rw [map_sum] at h
    simp only [map_smul] at h
    simp only [h₁, neg_smul, Finset.sum_neg_distrib] at h
    have h₂ : J (J (e j)) = -e j := by simp [smul_smul]
    rw [h₂] at h
    exact neg_injective h
  change ∑ i, q (J (e i)) (J (e i)) = _
  simp_rw [he₁]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (q.flip (e j)) (he₂ j)
  simpa only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply] using h

private theorem symmetric_product (A : Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, (A i j + A j i) * (A j i + A i j) =
    2 * ∑ i, ∑ j, (A i j * A i j + A i j * A j i) := by
  have h (i j) : (A i j + A j i) * (A j i + A i j) =
      (A i j * A i j + A i j * A j i) + (A j i * A j i + A j i * A i j) := by ring
  let f := fun i j => A i j * A i j + A i j * A j i
  simp_rw [h]
  change ∑ i, ∑ j, (f i j + f j i) = 2 * ∑ i, ∑ j, f i j
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i), two_mul]

private theorem square_row (g : B) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1) (hs : ∀ a b, g a b = g b a)
    (C : E →L[ℝ] E) (i : Fin m) :
    ∑ j, (g (C (e i)) (e j) * g (C (e i)) (e j) +
      g (C (e i)) (e j) * g (C (e j)) (e i)) =
      g (C (e i)) (C (e i)) + g (C (C (e i))) (e i) := by
  have h (x : E) (l : E →L[ℝ] ℝ) : ∑ j, g x (e j) * l (e j) = l x := by
    have h₁ := congrArg l (native_frame_resolve g e he x)
    simp only [map_sum, map_smul, smul_eq_mul] at h₁
    simpa only [hs x] using h₁
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (h _ (g (C (e i)))) (h _ ((g.flip (e i)).comp C))

private theorem square_sum (g : B) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1) (hs : ∀ a b, g a b = g b a)
    (C : E →L[ℝ] E) :
    ∑ i, ∑ j, (g (C (e i)) (e j) + g (e i) (C (e j))) *
      (g (C (e j)) (e i) + g (e j) (C (e i))) =
      2 * ∑ i, (g (C (e i)) (C (e i)) + g (C (C (e i))) (e i)) := by
  have h (i j : Fin m) : g (e i) (C (e j)) = g (C (e j)) (e i) := hs _ _
  simp_rw [h]
  have h₁ := symmetric_product (fun i j => g (C (e i)) (e j))
  simp only [square_row g e he hs C] at h₁
  exact h₁

variable [FiniteDimensional ℂ E]

private def quadratic (G : E → B) (e : Frame) (z v : E) : ℝ :=
  ∑ i, ∑ j, fderiv ℝ (fun p => G p (e i) (e j)) z v *
    fderiv ℝ (fun p => G p (e j) (e i)) z v

private theorem product_trace (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (z : E) (hz : z ∈ U) (e : Frame) (he : Matrix.of (fun i j => G z (e i) (e j)) = 1)
    (v : E) :
    quadratic G e z v + quadratic G e z (Complex.I • v) =
      4 * ∑ i, G z (nativeKahlerGamma G z v (e i)) (nativeKahlerGamma G z v (e i)) := by
  let Γ := nativeKahlerGamma G z
  obtain ⟨_, _, hs, hj, hm, _⟩ := native_kahler_connection E U G h z hz
  have hsym : ∀ a b, G z a b = G z b a := h.1.2.2.1 z hz
  have hrot : ∀ a b, G z (J a) (J b) = G z a b := h.1.2.2.2.1 z hz
  have hc (a b : E) : Γ (J a) b = J (Γ a b) := by
    change nativeKahlerGamma G z (Complex.I • a) b =
      Complex.I • nativeKahlerGamma G z a b
    rw [hs, hj, hs b a]
  have h₁ (a : E) : quadratic G e z a =
      2 * ∑ i, (G z (Γ a (e i)) (Γ a (e i)) + G z (Γ a (Γ a (e i))) (e i)) := by
    unfold quadratic
    have hd := metric_derivative G z ((h.2 z hz).1.differentiableAt (by simp))
    simp only [hd, hm]
    exact square_sum (G z) e he hsym (Γ a)
  have h₂ (u : E) : Γ (J v) (Γ (J v) u) = -Γ v (Γ v u) := by
    rw [hc, hc]
    have h₃ : Γ v (J (Γ v u)) = J (Γ v (Γ v u)) := hj _ _
    rw [h₃]
    simp [smul_smul]
  change quadratic G e z v + quadratic G e z (J v) = _
  rw [h₁ v, h₁ (J v), ← mul_add, ← Finset.sum_add_distrib, show (4 : ℝ) = 2 * 2 by norm_num,
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₂, hc, hrot, map_neg (G z), neg_apply]
  dsimp only [Γ]
  ring

omit [FiniteDimensional ℂ E] in
private theorem derivative_trace (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (z : E) (hz : z ∈ U) (e : Frame) (he : Matrix.of (fun i j => G z (e i) (e j)) = 1)
    (v : E) :
    (∑ i, fderiv ℝ (fderiv ℝ (fun p => G p (e i) (e i))) z v v) +
    (∑ i, fderiv ℝ (fderiv ℝ (fun p => G p (e i) (e i))) z (J v) (J v)) =
      -2 * nativeMetricTrace e z (fun p => G p v v) := by
  let q := fderiv ℝ (fderiv ℝ (fun p => G p v v)) z
  have hs (i : Fin m) :
      fderiv ℝ (fderiv ℝ (fun p => G p (e i) (e i))) z v v +
      fderiv ℝ (fderiv ℝ (fun p => G p (e i) (e i))) z (J v) (J v) =
        q (e i) (e i) + q (J (e i)) (J (e i)) :=
    neg_injective (native_kahler_swap E U _ h.1 z hz v (e i))
  have h₁ := trace_rotation (G z) e he (h.1.2.2.1 z hz) (h.1.2.2.2.1 z hz) q
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hs i),
    Finset.sum_add_distrib]
  change (∑ i, q (e i) (e i)) + (∑ i, q (Complex.I • e i) (Complex.I • e i)) =
    -2 * -(∑ i, q (e i) (e i))
  rw [h₁]
  ring

omit [FiniteDimensional ℂ E] in
private theorem trace_add (e : Frame) (z : E) {f k : E → ℝ}
    (hf : ContDiffAt ℝ ∞ f z) (hk : ContDiffAt ℝ ∞ k z) :
    nativeMetricTrace e z (f + k) = nativeMetricTrace e z f + nativeMetricTrace e z k := by
  have he : fderiv ℝ (f + k) =ᶠ[𝓝 z] fderiv ℝ f + fderiv ℝ k := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hk.of_le (m := 1) (by simp)).eventually (by simp)] with p hp hq
    exact fderiv_add hp.differentiableAt_one hq.differentiableAt_one
  unfold nativeMetricTrace
  rw [he.fderiv_eq, fderiv_add
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt_one)
    ((hk.fderiv_right (m := 1) (by simp)).differentiableAt_one)]
  simp only [add_apply, Finset.sum_add_distrib, neg_add]

omit [FiniteDimensional ℂ E] in
private theorem trace_polar (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (z : E) (hz : z ∈ U) (e : Frame) (v w : E) :
    nativeMetricTrace e z (fun p => G p (v + w) (v + w)) =
      nativeMetricTrace e z (fun p => G p v v) + nativeMetricTrace e z (fun p => G p w w) +
      2 * nativeMetricTrace e z (fun p => G p v w) := by
  let f := fun a b p => G p a b
  have hd (a b) : ContDiffAt ℝ ∞ (f a b) z := h.1.2.1 z hz a b
  have he : f (v + w) (v + w) =ᶠ[𝓝 z] (f v v + f w w) + (f v w + f v w) := by
    filter_upwards [h.1.1.mem_nhds hz] with p hp
    have hs : G p w v = G p v w := h.1.2.2.1 p hp w v
    simp only [f, map_add, add_apply, Pi.add_apply, hs]
    ring
  have he₁ : nativeMetricTrace e z (f (v + w) (v + w)) =
      nativeMetricTrace e z ((f v v + f w w) + (f v w + f v w)) := by
    unfold nativeMetricTrace
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  erw [trace_add e z ((hd v v).add (hd w w)) ((hd v w).add (hd v w)),
    trace_add e z (hd v v) (hd w w), trace_add e z (hd v w) (hd v w),
    ← two_mul] at he₁
  exact he₁

omit [FiniteDimensional ℂ E] in
private theorem force_polar (L : E → ℝ) (z : E) (h : ContDiffAt ℝ ∞ L z) (v w : E) :
    nativeKahlerForcing L (v + w) (v + w) z = nativeKahlerForcing L v v z +
      nativeKahlerForcing L w w z + 2 * nativeKahlerForcing L v w z := by
  have hs := h.isSymmSndFDerivAt (by simp)
  unfold nativeKahlerForcing
  simp only [smul_add, map_add, add_apply]
  rw [hs w v, hs (Complex.I • v) (Complex.I • w)]
  ring

private theorem connection_polar (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (z : E) (hz : z ∈ U) (e : Frame) (v w : E) :
    let Γ := nativeKahlerGamma G z
    let Q := fun a b => ∑ i, G z (Γ a (e i)) (Γ b (e i))
    Q (v + w) (v + w) = Q v v + Q w w + 2 * Q v w := by
  intro Γ Q
  have hs : ∀ a b, Γ a b = Γ b a :=
    (native_kahler_connection E U G h z hz).2.2.1
  have ha (u : E) : Γ (v + w) u = Γ v u + Γ w u := by
    rw [hs, map_add, hs u v, hs u w]
  unfold Q
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg : G z (Γ w (e i)) (Γ v (e i)) = G z (Γ v (e i)) (Γ w (e i)) :=
    h.1.2.2.1 z hz _ _
  simp only [ha, map_add, add_apply, hg]
  ring

end Frames

/-- The two complex-line directions combine to twice the real
trace. Their transposed connection products cancel, leaving the
two connection squares before polarization. -/
theorem native_kahler_trace : nativeKahlerTraceContract := by
  intro E _ _ _ U G h z hz m e L he hl hh Γ v w
  let P := fun a b => nativeMetricTrace e z (fun p => G p a b)
  let F := fun a b => nativeKahlerForcing L a b z
  let Q := fun a b => ∑ i, G z (Γ z a (e i)) (Γ z b (e i))
  have diag (a : E) : P a a = F a a - 2 * Q a a := by
    let D := fun b => ∑ i, fderiv ℝ (fderiv ℝ (fun p => G p (e i) (e i))) z b b
    let H := fun b => fderiv ℝ (fderiv ℝ L) z b b
    have ht : D a + D (Complex.I • a) = -2 * P a a :=
      derivative_trace G U h z hz e he a
    have hq : quadratic G e z a + quadratic G e z (Complex.I • a) = 4 * Q a a :=
      product_trace G U h z hz e he a
    have hs (b : E) : 2 * H b = D b - quadratic G e z b := hh b
    change P a a = -(H a + H (Complex.I • a)) - 2 * Q a a
    linarith only [hs a, hs (Complex.I • a), ht, hq]
  have ht : P (v + w) (v + w) = P v v + P w w + 2 * P v w :=
    trace_polar G U h z hz e v w
  have hf : F (v + w) (v + w) = F v v + F w w + 2 * F v w :=
    force_polar L z hl v w
  have hq : Q (v + w) (v + w) = Q v v + Q w w + 2 * Q v w :=
    connection_polar G U h z hz e v w
  change P v w = F v w - 2 * Q v w
  linarith only [ht, hf, hq, diag v, diag w, diag (v + w)]

end DifferentialGeometry.PDE.RicciFlow
end
