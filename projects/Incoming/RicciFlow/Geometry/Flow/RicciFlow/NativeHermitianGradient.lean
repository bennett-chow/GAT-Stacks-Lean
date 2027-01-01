/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowBochner

/-! # Hermitian control of the full gradient action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- Squared real norm of the J-invariant part of the Hessian, in the actual metric. -/
def rowHermitianSquare (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M)
    (J : TangentSpace I x →ₗ[ℝ] TangentSpace I x) : ℝ :=
  let D := (LeviCivita g).toFun (fun y => gradFun g u y) x
  ∑ i : Fin (Module.finrank ℝ E),
    let e := smoothOrthoFrame g x i x
    let b := (2 : ℝ)⁻¹ • (D e - J (D (J e)))
    g.inner x b b

/-- Tunable refined Kato bound, including the critical set. -/
def nativeHermitianGradientContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (u : C^∞⟮I, M; ℝ⟯) (x : M),
    ∀ (J : TangentSpace I x →ₗ[ℝ] TangentSpace I x),
    (∀ v, J (J v) = -v) → (∀ v w, g.inner x (J v) (J w) = g.inner x v w) →
    ∀ l : ℝ, 0 ≤ l →
    let Q := normGradSqFun g u
    let A := frobeniusSqGradVector g (fun y => gradFun g u y)
    let B := rowHermitianSquare g u x J
    l * normGradSqFun g Q x ≤
      Q x * ((2 * l + 1 / 2) * A x + 32 * l ^ 2 * B)

/-- Pointwise estimate after applying the logarithmic multiplier and one cutoff. -/
def nativeLogGradientBudgetContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (u χ : C^∞⟮I, M; ℝ⟯) (x : M),
    ∀ (J : TangentSpace I x →ₗ[ℝ] TangentSpace I x),
    (∀ v, J (J v) = -v) → (∀ v w, g.inner x (J v) (J w) = g.inner x v w) →
    ∀ N : ℝ, 0 < N →
    let Q := normGradSqFun g u
    let A := frobeniusSqGradVector g (fun y => gradFun g u y)
    let B := rowHermitianSquare g u x J
    let y := 1 + Q x / N
    let l := Real.log y
    let F := (1 + l) / y
    χ x ^ 2 * (-2 * F * A x + l / (N * y ^ 2) * normGradSqFun g Q x + A x / y) -
      2 * χ x * F * g.inner x (gradFun g Q x) (gradFun g χ x) ≤
      128 * χ x ^ 2 * B + 8 * N * (1 + l) ^ 2 * normGradSqFun g χ x

open DifferentialGeometry.Analysis
open private rowQ_bound rowH_nn from RicciFlow.Geometry.Flow.RicciFlow.NativeRowBochner
open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma skewJ (g : SmoothRiemannianMetric I M) (x : M)
    (J : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hj : ∀ v, J (J v) = -v) (hi : ∀ v w, g.inner x (J v) (J w) = g.inner x v w)
    (v w : TangentSpace I x) : g.inner x v (J w) = -g.inner x (J v) w := by
  rw [← hi v (J w), hj, map_neg]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma plane_bound (g : SmoothRiemannianMetric I M) (x : M)
    (J : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hj : ∀ v, J (J v) = -v) (hi : ∀ v w, g.inner x (J v) (J w) = g.inner x v w)
    (v w : TangentSpace I x) :
    (g.inner x v w) ^ 2 + (g.inner x (J v) w) ^ 2 ≤ g.inner x v v * g.inner x w w := by
  let a := g.inner x v w
  let b := g.inner x (J v) w
  have ho : g.inner x v (J v) = 0 := by
    linarith only [skewJ g x J hj hi v v, g.symm x v (J v)]
  have ho' : g.inner x (J v) v = 0 := (g.symm x (J v) v).trans ho
  have h := g.metric_inner_cauchy_schwarz_sq x (a • v + b • J v) w
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, ho, ho', hi] at h
  change a ^ 2 + b ^ 2 ≤ _
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (metric_inner_self_nonneg g x _) (metric_inner_self_nonneg g x _)
  apply le_of_mul_le_mul_left _ hz
  dsimp only [a, b] at h ⊢
  linarith only [h]

private lemma tune {t s d a b l q : ℝ} (hl : 0 ≤ l) (hp : t ^ 2 + d ^ 2 ≤ q * a)
    (hb : (t + s) ^ 2 ≤ 4 * q * b) :
    4 * l * t ^ 2 ≤ q * ((2 * l + 1 / 2) * a + 32 * l ^ 2 * b) +
      2 * l * (s ^ 2 - d ^ 2) := by
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * l + 1 / 2 by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 8 * l ^ 2 by positivity), sq_nonneg d,
    mul_nonneg hl (sq_nonneg (t + s)), sq_nonneg (t - 4 * l * (t + s))]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma component (g : SmoothRiemannianMetric I M) (x : M)
    (J : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hj : ∀ v, J (J v) = -v) (hi : ∀ v w, g.inner x (J v) (J w) = g.inner x v w)
    (v w z : TangentSpace I x) (l : ℝ) (hl : 0 ≤ l) :
    let b := (2 : ℝ)⁻¹ • (w - J z)
    4 * l * (g.inner x v w) ^ 2 ≤ g.inner x v v *
      ((2 * l + 1 / 2) * g.inner x w w + 32 * l ^ 2 * g.inner x b b) +
      2 * l * ((g.inner x (J v) z) ^ 2 - (g.inner x (J v) w) ^ 2) := by
  intro b
  apply tune hl (plane_bound g x J hj hi v w)
  have he : g.inner x v w + g.inner x (J v) z = 2 * g.inner x v b := by
    rw [show b = (2 : ℝ)⁻¹ • (w - J z) from rfl, map_smul, smul_eq_mul, map_sub,
      skewJ g x J hj hi]
    ring
  rw [he]
  linarith only [g.metric_inner_cauchy_schwarz_sq x v b]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma rotate_sum [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M)
    (J : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hi : ∀ v w, g.inner x (J v) (J w) = g.inner x v w)
    (D : TangentSpace I x →L[ℝ] TangentSpace I x) (v : TangentSpace I x) :
    let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
    ∑ i, (g.inner x v (D (J (e i)))) ^ 2 = ∑ i, (g.inner x v (D (e i))) ^ 2 := by
  intro e
  let a := (g.inner x v).toLinearMap.comp D.toLinearMap
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) :=
    Fintype.card_fin _
  have hn : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 :=
    smoothOrthoFrame_orthonormal_at_center g x
  have hn' : ∀ i j, g.inner x (J (e i)) (J (e j)) = if i = j then 1 else 0 :=
    fun i j => (hi _ _).trans (hn i j)
  have h := (Geometry.Riemannian.inner_self_eq_sum_sq g x hc
    (fun i => J (e i)) hn' (metricSharp g x a)).symm.trans
      (Geometry.Riemannian.inner_self_eq_sum_sq g x hc e hn (metricSharp g x a))
  simp only [inner_metricSharp_right] at h
  exact h

omit [SigmaCompactSpace M] in
private lemma frame_gradient [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    let V := fun y => gradFun g u y
    let D := (LeviCivita g).toFun V x
    normGradSqFun g (normGradSqFun g u) x =
      ∑ i : Fin (Module.finrank ℝ E), (2 * g.inner x (V x) (D (smoothOrthoFrame g x i x))) ^ 2 := by
  intro V D
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  have hn : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 :=
    smoothOrthoFrame_orthonormal_at_center g x
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) :=
    Fintype.card_fin _
  have hv := gradFun_contMDiff_total g u.contMDiff
  rw [normGradSqFun_def, Geometry.Riemannian.inner_self_eq_sum_sq g x hc e hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_gradFun_right]
  apply congrArg (fun z : ℝ => z ^ 2)
  change mfderiv I 𝓘(ℝ) (fun y => g.inner y (V y) (V y)) x (e i) = _
  rw [leibniz_inner g (V := V) (W := V) hv hv, two_mul]
  exact congrArg (fun z => z + g.inner x (V x) (D (e i))) (g.symm x (D (e i)) (V x))

omit [SigmaCompactSpace M] in
/-- Pair the two orthogonal directions before summing the real derivatives. -/
theorem native_hermitian_gradient (g : SmoothRiemannianMetric I M) :
    nativeHermitianGradientContract g := by
  intro u x J hj hi l hl Q A B
  by_cases he : Module.finrank ℝ E = 0
  · have : Subsingleton (TangentSpace I x) :=
      show Subsingleton E from Module.finrank_zero_iff.mp he
    dsimp only [Q, normGradSqFun]
    rw [Subsingleton.elim (gradFun g u x) 0, Subsingleton.elim (gradFun g _ x) 0]
    simp
  have : NeZero (Module.finrank ℝ E) := ⟨he⟩
  let v := gradFun g u x
  let D := (LeviCivita g).toFun (fun y => gradFun g u y) x
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    component g x J hj hi v (D (e i)) (D (J (e i))) l hl
  have hr : ∑ i, (g.inner x (J v) (D (J (e i)))) ^ 2 =
      ∑ i, (g.inner x (J v) (D (e i))) ^ 2 := rotate_sum g x J hi D (J v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hr, sub_self, mul_zero, add_zero] at h
  have hd : normGradSqFun g Q x = 4 * ∑ i, (g.inner x v (D (e i))) ^ 2 := by
    rw [show normGradSqFun g Q x = ∑ i, (2 * g.inner x v (D (e i))) ^ 2 from
      frame_gradient g u x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd, ← mul_assoc, mul_comm l]
  exact h

private lemma logarithm_sq {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have hp := Real.sqrt_pos.mpr (show 0 < y by linarith)
  have h : Real.log y ≤ 2 * Real.sqrt y := by
    linarith only [Real.log_sqrt (show 0 ≤ y by linarith),
      Real.log_le_sub_one_of_pos hp]
  have hh := pow_le_pow_left₀ (Real.log_nonneg hy) h 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hh
  linarith only [hh]

private lemma reaction {q a b d l y N : ℝ} (hn : 0 < N) (hy : 0 < y)
    (hq : q ≤ N * y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hs : l ^ 2 ≤ 4 * y)
    (hd : l * d ≤ q * ((2 * l + 1 / 2) * a + 32 * l ^ 2 * b)) :
    -2 * ((1 + l) / y) * a + l / (N * y ^ 2) * d + a / y + a / (2 * y) ≤ 128 * b := by
  have h₁ := hd.trans (mul_le_mul_of_nonneg_right hq
    (show 0 ≤ (2 * l + 1 / 2) * a + 32 * l ^ 2 * b by positivity))
  have h₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ N * y * b by positivity)
  field_simp
  linarith only [h₁, h₂]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorb (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (z l : ℝ) {a y N : ℝ} (hn : 0 < N) (hy : 0 < y)
    (hv : g.inner x v v ≤ 4 * (N * y) * a) :
    -(2 * z * ((1 + l) / y) * g.inner x v w) ≤
      z ^ 2 * (a / (2 * y)) + 8 * N * (1 + l) ^ 2 * g.inner x w w := by
  have h := pointwise_quadratic g x v ((8 * (1 + l) * (N * y)) • w) 1 z one_pos
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  have he := mul_le_mul_of_nonneg_left hv (sq_nonneg z)
  field_simp
  apply le_of_mul_le_mul_left _ (mul_pos hn hy)
  linarith only [h, he]

omit [SigmaCompactSpace M] in
/-- Absorb the compact-test cross term, keeping one full Hessian weight. -/
theorem native_log_gradient_budget (g : SmoothRiemannianMetric I M) :
    nativeLogGradientBudgetContract g := by
  intro u χ x J hj hi N hn Q A B y l F
  have hq : 0 ≤ Q x := metric_inner_self_nonneg g x _
  have hy : 1 ≤ y := le_add_of_nonneg_right (div_nonneg hq hn.le)
  have hp : 0 < y := zero_lt_one.trans_le hy
  have hl : 0 ≤ l := Real.log_nonneg hy
  have hm : Q x ≤ N * y := by
    dsimp only [y]
    rw [mul_add, mul_div_cancel₀ _ hn.ne']
    linarith only [hn]
  have ha : 0 ≤ A x := rowH_nn g u x
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg g x _
  have h := reaction hn hp hm ha hb hl (logarithm_sq hy)
    (native_hermitian_gradient g u x J hj hi l hl)
  have hd : normGradSqFun g Q x ≤ 4 * (N * y) * A x := by
    by_cases he : Module.finrank ℝ E = 0
    · have : Subsingleton (TangentSpace I x) :=
        show Subsingleton E from Module.finrank_zero_iff.mp he
      rw [normGradSqFun_def, Subsingleton.elim (gradFun g Q x) 0]
      simp only [map_zero]
      positivity
    have : NeZero (Module.finrank ℝ E) := ⟨he⟩
    apply (rowQ_bound g u x).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) ha
  have ht := absorb g x (gradFun g Q x) (gradFun g χ x) (χ x) l hn hp hd
  change χ x ^ 2 * (-2 * ((1 + l) / y) * A x + l / (N * y ^ 2) *
    normGradSqFun g Q x + A x / y) - 2 * χ x * ((1 + l) / y) *
    g.inner x (gradFun g Q x) (gradFun g χ x) ≤ 128 * χ x ^ 2 * B +
      8 * N * (1 + l) ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (χ x)), ht]

end DifferentialGeometry.PDE.RicciFlow
end
