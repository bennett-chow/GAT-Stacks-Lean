/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Strong
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Curvature.ConformalScalar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.LinearCombination

/-! # The intrinsic comparison in the Chan–Lai theorem

The potential increases outwards. Qin's gradient soliton uses its negative.
We apply the scalar equation to the model potential at equal curvature. The
calculation needs no adapted frame and holds on the critical set.
The Ricci contraction, strong principle, translated slopes and Hessian sign
adapt Bennett Chow’s Geometrization4D code in Rigidity/Comparison and Rigidity/Profile
at d2cf8def64128fac1dc408f1a7f600daf797689c.
-/

noncomputable section

open Bundle Manifold Filter Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.BryantPhase

/-- The radial Ricci eigenvalue in the potential variable. -/
def radial (F : ℝ → ℝ) (t : ℝ) : ℝ := -deriv F t / 2

/-- The common tangential Ricci eigenvalue in dimension n. -/
def angular (n : ℕ) (F : ℝ → ℝ) (t : ℝ) : ℝ := (F t - radial F t) / (n - 1 : ℝ)

/-- Extend the coefficient of df ⊗ df by divided differences at zero. -/
def anisotropy (n : ℕ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  dslope (fun s => angular n F s - radial F s) 0 t / dslope F 0 t

/-- Scalar inputs from the normalized rotational model. Only values and
derivatives at nonnegative potential are used. Smoothness refers to an extension.
The last equation is the model's drift scalar equation divided by -2. -/
structure Profile (n : ℕ) (F : ℝ → ℝ) : Prop where
  dim : 1 < n
  smooth : ContDiff ℝ ∞ F
  tip : F 0 = 1
  slope : ∀ t ≥ 0, deriv F t < 0
  infinity : Tendsto F atTop (𝓝 0)
  isotropic : angular n F 0 = radial F 0
  equation : ∀ t ≥ 0, radial F t =
    radial F t ^ 2 + (n - 1 : ℝ) * angular n F t ^ 2 +
      deriv (deriv F) t / 2 * (1 - F t)

namespace Profile

variable {n : ℕ} {F : ℝ → ℝ} (p : Profile n F)

include p

/-- Strict decrease holds on the closed half-line, including the tip. -/
theorem decreasing : StrictAntiOn F (Ici 0) := by
  exact strictAntiOn_of_deriv_neg (convex_Ici _) p.smooth.continuous.continuousOn
    (fun t ht => p.slope t (interior_subset ht))

private theorem first : ContDiff ℝ ∞ (deriv F) :=
  (p.smooth.of_le (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv'

private theorem pos {s : ℝ} (hs : 0 ≤ s) : 0 < radial F s :=
  div_pos (neg_pos.mpr (p.slope s hs)) (by norm_num)

private theorem slope_ne {s : ℝ} (hs : 0 ≤ s) : dslope F 0 s ≠ 0 := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, dslope_same]
    exact (p.slope 0 le_rfl).ne
  intro hz
  have e := sub_smul_dslope F 0 s
  rw [hz, smul_zero] at e
  exact (p.decreasing (mem_Ici.mpr le_rfl) hs h).ne (sub_eq_zero.mp e.symm)

private theorem contK {s : ℝ} (hs : 0 ≤ s) : ContinuousAt (anisotropy n F) s := by
  have cont (f : ℝ → ℝ) (hf : Differentiable ℝ f) : ContinuousAt (dslope f 0) s := by
    by_cases he : s = 0
    · rw [he, continuousAt_dslope_same]
      exact hf 0
    exact (continuousAt_dslope_of_ne he).mpr (hf.continuous.continuousAt)
  have d := p.first.differentiable (by simp)
  have a := p.smooth.differentiable (by simp)
  have b : Differentiable ℝ (radial F) := d.neg.div_const 2
  exact (cont _ (((a.sub b).div_const (n - 1 : ℝ)).sub b)).div (cont _ a) (p.slope_ne hs)

/-- Radial eigenvalue relation at every level, including critical points. -/
theorem radial_eq {t : ℝ} (ht : 0 ≤ t) :
    angular n F t + anisotropy n F t * (1 - F t) = radial F t := by
  have den := p.slope_ne ht
  have e := sub_smul_dslope F 0 t
  rw [sub_zero, smul_eq_mul, p.tip] at e
  have s := sub_smul_dslope (fun u => angular n F u - radial F u) 0 t
  rw [sub_zero, smul_eq_mul, p.isotropic, sub_self, sub_zero] at s
  unfold anisotropy
  rw [show 1 - F t = -(t * dslope F 0 t) by linarith]
  field_simp
  linarith

private theorem trace (t : ℝ) : angular n F t * (n - 1 : ℝ) = F t - radial F t := by
  have h : (1 : ℝ) < n := by exact_mod_cast p.dim
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')

end Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : ℝ → ℝ} {n : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- Lift a smooth scalar in (0,1] to nonnegative potential. Even when the
scalar attains one, the chosen branch agrees locally with a smooth inverse. -/
theorem lift_profile (p : Profile n F) (R : C^∞⟮I, M; ℝ⟯) (hR : ∀ x, R x ∈ Ioc 0 1) :
    ∃ T : C^∞⟮I, M; ℝ⟯, ∀ x, 0 ≤ T x ∧ F (T x) = R x := by
  have ex (x : M) : ∃ t : ℝ, 0 ≤ t ∧ F t = R x := by
    obtain ⟨b, hb, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (p.infinity.eventually (gt_mem_nhds (hR x).1))).exists
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hb p.smooth.continuous.continuousOn
      (show R x ∈ Icc (F b) (F 0) from ⟨h.le, p.tip.symm ▸ (hR x).2⟩)
    exact ⟨t, ht.1, e⟩
  choose T hT eq using ex
  have cont : Continuous T := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      by_cases h : 0 ≤ a
      · have hx : R x < F a := (eq x) ▸ p.decreasing h (hT x) ha
        filter_upwards [R.contMDiff.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
        exact (p.decreasing.lt_iff_gt (hT y) h).mp ((eq y).symm ▸ hy)
      exact Eventually.of_forall fun y => (lt_of_not_ge h).trans_le (hT y)
    · intro b hb
      have h : 0 ≤ b := (hT x).trans hb.le
      have hx : F b < R x := (eq x) ▸ p.decreasing (hT x) h hb
      filter_upwards [R.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact (p.decreasing.lt_iff_gt h (hT y)).mp ((eq y).symm ▸ hy)
  have smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ T := by
    intro x
    have d := ((p.smooth.differentiable (by simp) (T x)).hasDerivAt).hasFDerivAt_equiv
      (p.slope _ (hT x)).ne
    have hx := p.smooth.contDiffAt (x := T x)
    have inv := hx.to_localInverse d (by simp)
    have left := (hx.hasStrictFDerivAt' d (by simp)).eventually_left_inverse
    rw [eq x] at inv
    apply (inv.comp_contMDiffAt (R.contMDiff x)).congr_of_eventuallyEq
    filter_upwards [cont.continuousAt.eventually left] with y hy
    rw [Function.comp_apply, ← eq y]
    exact hy.symm
  exact ⟨⟨T, smooth⟩, fun x => ⟨hT x, eq x⟩⟩

private theorem sum_error (A : Fin n → Fin n → ℝ) (z : Fin n → ℝ) (a k : ℝ) :
    (∑ i, ∑ j, (A i j - (a * (if i = j then 1 else 0) + k * z i * z j)) ^ 2) =
      (∑ i, ∑ j, A i j ^ 2) - 2 * a * (∑ i, A i i) -
      2 * k * (∑ i, ∑ j, A i j * z i * z j) +
      (n : ℝ) * a ^ 2 + 2 * a * k * (∑ i, z i ^ 2) + k ^ 2 * (∑ i, z i ^ 2) ^ 2 := by
  have row (i : Fin n) :
      (∑ j, (A i j - (a * (if i = j then 1 else 0) + k * z i * z j)) ^ 2) =
        (∑ j, A i j ^ 2) - 2 * a * A i i - 2 * k * (∑ j, A i j * z i * z j) +
        a ^ 2 + 2 * a * k * z i ^ 2 + k ^ 2 * z i ^ 2 * (∑ j, z j ^ 2) := by
    calc
      _ = ∑ j, (A i j ^ 2 - (if i = j then 2 * a * A i j else 0) -
          2 * k * (A i j * z i * z j) + (if i = j then a ^ 2 else 0) +
          (if i = j then 2 * a * k * z i ^ 2 else 0) + k ^ 2 * z i ^ 2 * z j ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with h
        · subst j
          ring
        · ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [row]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem norm_frame (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    (∑ i, ∑ j, ricciTensor g x (e i) (e j) ^ 2) =
      normSq0S g x 2 (metricRicciAt g x) := by
  rw [normSq0S_identity_eq_sum_sq g x 2 e (metricInverseInBasis_of_orthonormal g e he),
    sum_fin_succ_fun 1]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro j _
  have slots : (fun a : Fin 2 => e (Fin.cons (α := fun _ => Fin n) i (fun _ : Fin 1 => j) a)) =
      vec2 (e i) (e j) := by
    funext a
    fin_cases a <;> rfl
  rw [component0S_apply, slots, metricRicciAt_apply_eq_ricciTensor]

private theorem contraction (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (X : TangentSpace I x) :
    (∑ i, ∑ j, ricciTensor g x (e i) (e j) * g.inner x X (e i) * g.inner x X (e j)) =
      ricciTensor g x X X := by
  have repr (i : Fin n) : e.repr X i = g.inner x X (e i) := by
    rw [basis_repr_eq_sum_inv_inner g x e _ (metricInverseInBasis_of_orthonormal g e he) X i]
    simp [identityInvMetric, diagonalInvMetric]
  conv_rhs => rw [← e.sum_repr X]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, repr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ricciTensor_symm g x (e j) (e i)]
  ring

variable {g : SmoothRiemannianMetric I M} {f T : C^∞⟮I, M; ℝ⟯}

omit [I.Boundaryless] [T2Space M] in
private theorem grad_neg (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    gradFun g (⇑(-f)) x = -gradFun g f x :=
  Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) x)

/-- In the normalized outward convention Ric(X,·) is the differential of
the matched model potential times its radial eigenvalue. -/
theorem radial_ricci (p : Profile n F) (sol : gradientRicciSoliton g (-f) 0)
    (matchR : ∀ y, F (T y) = metricScalarAt g y) (x : M) (v : TangentSpace I x) :
    ricciTensor g x (gradFun g f x) v = radial F (T x) * g.inner x (gradFun g T x) v := by
  have h := gradientRicciSoliton_differential_scalar sol x v
  rw [differential1FormFun_apply_eq_mvfderiv, grad_neg, map_neg] at h
  change mvfderiv I (metricScalarAt g) x v = 2 * -ricciTensor g x (gradFun g f x) v at h
  have hi := inner_gradFun g (metricScalarAt g) x v
  change _ = mvfderiv I (metricScalarAt g) x v at hi
  rw [← hi, ← show (fun y => F (T y)) = metricScalarAt g from funext matchR,
    gradFun_comp g (p.smooth.differentiable (by simp) _) (T.contMDiff.mdifferentiable (by simp) _),
    map_smul, smul_apply, smul_eq_mul] at h
  unfold radial
  linear_combination h / 2

private theorem chain (g : SmoothRiemannianMetric I M) (f T : C^∞⟮I, M; ℝ⟯)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (x : M) :
    weightedLaplacian g (-f) ⟨fun y => u (T y), hu.contMDiff.comp T.contMDiff⟩ x =
      deriv u (T x) * weightedLaplacian g (-f) T x +
      deriv (deriv u) (T x) * g.inner x (gradFun g T x) (gradFun g T x) := by
  let U : C^∞⟮I, M; ℝ⟯ := ⟨fun y => u (T y), hu.contMDiff.comp T.contMDiff⟩
  have hd := hu.differentiable (by simp)
  have hd' := (hu.of_le (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv'.differentiable
    (by simp)
  have h := laplacian_comp (I := I) (LeviCivita g) g hd (hd' (T x))
    (fun y => T.contMDiff.mdifferentiable (by simp) y) ((gradG g T).mdifferentiable x)
  have huL : ΔG g U x = laplacian (LeviCivita g) g (fun y => u (T y)) x :=
    (laplacian_levi_eq g U.contMDiff x).symm
  have huG : gradFun g U x = deriv u (T x) • gradFun g T x :=
    gradFun_comp g (hd _) (T.contMDiff.mdifferentiable (by simp) _)
  change weightedLaplacian g (-f) U x = _
  rw [weightedLaplacian_apply, weightedLaplacian_apply, huL, h, laplacian_levi_eq g T.contMDiff x,
    huG, map_smul, smul_eq_mul]
  change deriv u (T x) * ΔG g T x +
    deriv (deriv u) (T x) * g.inner x (gradFun g T x) (gradFun g T x) - _ = _
  ring

private theorem weighted_neg (sol : gradientRicciSoliton g (-f) 0) (x : M)
    (ham : metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = 1) :
    weightedLaplacian g (-f) (-f) x = -1 := by
  have h := gradientRicciSoliton_trace sol x
  rw [weightedLaplacian_apply, grad_neg, map_neg]
  change ΔG g (-f) x - -g.inner x (-gradFun g f x) (gradFun g f x) = _
  rw [map_neg, neg_apply]
  linarith

omit [I.Boundaryless] [T2Space M] in
private theorem shifted_grad (g : SmoothRiemannianMetric I M) (f T : C^∞⟮I, M; ℝ⟯) (x : M) :
    gradFun g (⇑(T - f)) x = gradFun g T x - gradFun g f x := by
  have h := Operator.gradFun_add g (T.contMDiff.mdifferentiable (by simp) x)
    ((-f).contMDiff.mdifferentiable (by simp) x)
  rw [grad_neg] at h
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h

private theorem algebra (a b k r z d q c l L N : ℝ) (hb : 0 < b)
    (tr : a * (d - 1) = r - b) (rad : a + k * z = b)
    (model : b = b ^ 2 + (d - 1) * a ^ 2 + l * z)
    (scalar : b * L = N + l * q) :
    b * (L - 1 - 2 * k * (c - z) - l / b * (q - z)) =
      N - 2 * a * r - 2 * k * (b * c) + d * a ^ 2 + 2 * a * k * z + k ^ 2 * z ^ 2 := by
  have hd : b * (l / b * (q - z)) = l * (q - z) := by field_simp
  rw [mul_sub, hd]
  linear_combination scalar - model - 2 * a * tr + (b - a - k * z) * rad

/-- The first-order part once the phase equation is divided by its positive
leading coefficient. It contains no inverse power of the gradient length. -/
def drift (g : SmoothRiemannianMetric I M) (f T : C^∞⟮I, M; ℝ⟯) (F : ℝ → ℝ)
    (x : M) : TangentSpace I x :=
  (1 - 2 * anisotropy (Module.finrank ℝ E) F (T x)) • gradFun g f x -
    (deriv (deriv F) (T x) / 2 / radial F (T x)) • (gradFun g T x + gradFun g f x)

/-- Actual Ricci tensor minus the model prescription at T. -/
def defect (g : SmoothRiemannianMetric I M) (f T : C^∞⟮I, M; ℝ⟯) (F : ℝ → ℝ)
    (x : M) (v w : TangentSpace I x) : ℝ :=
  ricciTensor g x v w - (angular (Module.finrank ℝ E) F (T x) * g.inner x v w +
    anisotropy (Module.finrank ℝ E) F (T x) * g.inner x (gradFun g f x) v *
      g.inner x (gradFun g f x) w)

omit [T2Space M] in
private theorem tilted (g : SmoothRiemannianMetric I M) (f T : C^∞⟮I, M; ℝ⟯)
    (F : ℝ → ℝ) (x : M) :
    ΔG g (T - f) x + g.inner x (drift g f T F x) (gradFun g (⇑(T - f)) x) =
    weightedLaplacian g (-f) T x + weightedLaplacian g (-f) (-f) x -
      2 * anisotropy (Module.finrank ℝ E) F (T x) *
        (g.inner x (gradFun g T x) (gradFun g f x) -
          g.inner x (gradFun g f x) (gradFun g f x)) -
      deriv (deriv F) (T x) / 2 / radial F (T x) *
        (g.inner x (gradFun g T x) (gradFun g T x) -
          g.inner x (gradFun g f x) (gradFun g f x)) := by
  rw [← weightedLaplacian_add, ← sub_eq_add_neg, weightedLaplacian_apply, grad_neg, shifted_grad]
  simp only [drift, map_sub, map_smul, map_add, sub_apply, smul_apply, smul_eq_mul, add_apply,
    map_neg, neg_apply]
  rw [g.symm x (gradFun g f x) (gradFun g T x)]
  ring

/-- The phase equation on an actual steady gradient Ricci soliton in any
orthonormal basis, also at X = 0. The only model input is the scalar profile.
In particular, no frame derivatives or differential soliton identities are assumed. -/
theorem phase_square (p : Profile (Module.finrank ℝ E) F)
    (sol : gradientRicciSoliton g (-f) 0)
    (ham : ∀ y, metricScalarAt g y + g.inner y (gradFun g f y) (gradFun g f y) = 1)
    (ht : ∀ y, 0 ≤ T y) (matchR : ∀ y, F (T y) = metricScalarAt g y)
    (x : M) (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    radial F (T x) * (ΔG g (T - f) x +
      g.inner x (drift g f T F x) (gradFun g (⇑(T - f)) x)) =
        ∑ i, ∑ j, defect g f T F x (e i) (e j) ^ 2 := by
  have comp := chain g f T p.smooth x
  have funEq : (⟨fun y => F (T y), p.smooth.contMDiff.comp T.contMDiff⟩ : C^∞⟮I, M; ℝ⟯) =
      ⟨metricScalarAt g, metricScalar_smooth g⟩ := by
    ext y
    exact matchR y
  rw [funEq, gradientRicciSoliton_weightedLaplacian_scalar sol] at comp
  have scalar : radial F (T x) * weightedLaplacian g (-f) T x =
      normSq0S g x 2 (metricRicciAt g x) +
        deriv (deriv F) (T x) / 2 * g.inner x (gradFun g T x) (gradFun g T x) := by
    unfold radial
    linear_combination comp / 2
  have len : g.inner x (gradFun g f x) (gradFun g f x) = 1 - F (T x) := by
    rw [matchR]
    linarith only [ham x]
  rw [tilted, weighted_neg sol x (ham x), len]
  simp only [defect, he]
  rw [sum_error (fun i j => ricciTensor g x (e i) (e j))
    (fun i => g.inner x (gradFun g f x) (e i)), norm_frame g x e he,
    ← metricScalarAt_eq_orthonormal_trace g x e he,
    contraction g x e he, ← inner_self_eq_sum_sq_of_orthonormalBasis g x e he,
    len, radial_ricci p sol matchR, ← matchR x, ← sub_eq_add_neg]
  exact algebra _ _ _ _ _ _ _ _ _ _ _ (p.pos (ht x)) (p.trace _) (p.radial_eq (ht x))
    (p.equation _ (ht x)) scalar

omit [T2Space M] in
private theorem lap_neg (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    ΔG g (-u) x = -ΔG g u x := by
  have h := Δ_g_add g u (-u) x
  have e : u + -u = ContMDiffMap.const (0 : ℝ) := by ext; simp; rfl
  rw [e, Δ_g_const] at h
  linarith

private theorem stationary [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I, M; ℝ⟯) (Z : (x : M) → TangentSpace I x)
    (hz : Continuous fun x => g.inner x (Z x) (Z x))
    (sub : ∀ x, 0 ≤ ΔG g u x + g.inner x (Z x) (gradFun g u x))
    (q : M) (hq : ∀ x, u x ≤ u q) (y : M) : u y = u q := by
  let w : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const (u q) + -u
  have val (x : M) : w x = u q - u x := by simp [w, sub_eq_add_neg]; rfl
  have lap (x : M) : ΔG g w x = -ΔG g u x := by
    unfold w
    rw [Δ_g_add, Δ_g_const, lap_neg, zero_add]
  have grad (x : M) : gradFun g w x = -gradFun g u x := by
    have h := Operator.gradFun_add g (f := fun _ : M => u q)
      (mdifferentiableAt_const) ((-u).contMDiff.mdifferentiable (by simp) x)
    rw [Operator.gradFun_const, grad_neg, zero_add] at h
    exact h
  refine le_antisymm (hq y) (le_of_not_gt fun hy => ?_)
  have wy : 0 < w y := (val y).symm ▸ sub_pos.mpr hy
  have h := scalar_strong_maximum_principle_fixed_metric_with_locally_bounded_drift_spatial
    (I := I) g (T := 1) zero_lt_one (fun _ x => Z x) (fun K hK => by
      obtain ⟨C, hc⟩ := hK.bddAbove_image hz.continuousOn
      exact ⟨max C 0, le_max_right .., fun _ _ x hx =>
        (hc (mem_image_of_mem _ hx)).trans (le_max_left ..)⟩)
    (fun _ => ⇑w) (w.contMDiff.continuous.comp continuous_snd).continuousOn
    (fun _ _ x => (val x).symm ▸ sub_nonneg.mpr (hq x))
    (fun _ _ _ _ => differentiableWithinAt_const _)
    (fun _ _ _ => w.contMDiff)
    (fun t ht _ x => by
      rw [(hasDerivAt_const t (w x)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)]
      change 0 ≤ 0 - (ΔG g w x + g.inner x (Z x) (gradFun g w x))
      rw [lap, grad, map_neg]
      linarith only [sub x]) wy q
  change 0 < w q at h
  rw [val, sub_self] at h
  exact lt_irrefl _ h

private theorem drift_cont (g : SmoothRiemannianMetric I M) (f T : C^∞⟮I, M; ℝ⟯)
    (p : Profile (Module.finrank ℝ E) F) (ht : ∀ x, 0 ≤ T x) :
    Continuous fun x => g.inner x (drift g f T F x) (drift g f T F x) := by
  have prod (u v : C^∞⟮I, M; ℝ⟯) :
      Continuous fun x => g.inner x (gradFun g u x) (gradFun g v x) := by
    have h := (Δ_g_contMDiff g v).continuous.sub (weightedLaplacian_contMDiff g u v).continuous
    change Continuous (fun x => ΔG g v x - weightedLaplacian g u v x) at h
    simpa only [weightedLaplacian_apply, sub_sub_cancel] using h
  have tk : Continuous fun x => anisotropy (Module.finrank ℝ E) F (T x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (p.contK (ht x)).comp (T.contMDiff.continuous.continuousAt)
  have tb : Continuous fun x => radial F (T x) :=
    (p.first.continuous.neg.div_const 2).comp T.contMDiff.continuous
  have sec : Continuous (deriv (deriv F)) :=
    (p.first.of_le (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv'.continuous
  have rat : Continuous fun x => deriv (deriv F) (T x) / 2 / radial F (T x) :=
    ((sec.comp T.contMDiff.continuous).div_const 2).div tb (fun x => (p.pos (ht x)).ne')
  simp only [drift, map_sub, map_smul, map_add, sub_apply, smul_apply, smul_eq_mul, add_apply]
  repeat' first
    | exact rat
    | exact tk
    | exact continuous_const
    | exact prod f f
    | exact prod f T
    | exact prod T f
    | exact prod T T
    | apply Continuous.sub
    | apply Continuous.add
    | apply Continuous.mul

/-- Matching without translation forces equality as tensors, including at the tip. -/
theorem tensor_equality (p : Profile (Module.finrank ℝ E) F)
    (sol : gradientRicciSoliton g (-f) 0)
    (ham : ∀ y, metricScalarAt g y + g.inner y (gradFun g f y) (gradFun g f y) = 1)
    (hf : ∀ y, 0 ≤ f y) (matchR : ∀ y, F (f y) = metricScalarAt g y)
    (x : M) (v w : TangentSpace I x) : defect g f f F x v w = 0 := by
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 :=
    exists_orthonormal_basis g x
  have sq := phase_square p sol ham hf matchR x e he
  have zero : f - f = ContMDiffMap.const (0 : ℝ) := by ext; simp; rfl
  rw [zero, Δ_g_const] at sq
  have gc : gradFun g (⇑(ContMDiffMap.const (n := ∞) (I := I) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ))) x = 0 :=
    Operator.gradFun_const g 0 x
  rw [gc, map_zero, add_zero, mul_zero] at sq
  have row (i) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (defect g f f F x (e i) (e j)))).mp
    sq.symm i (Finset.mem_univ i)
  have ent (i j) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (defect g f f F x (e i) (e j)))).mp (row i) j (Finset.mem_univ j)
  simp only [sq_eq_zero_iff, defect, sub_eq_zero] at ent ⊢
  conv_lhs => rw [← e.sum_repr v, ← e.sum_repr w]
  conv_rhs => rw [← e.sum_repr v, ← e.sum_repr w]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, ent, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

-- Adapted from Geometrization4D, Rigidity/Profile/Translations. The whole-line
-- extension allows us to use an ordinary mean value theorem with no cutoff.
private theorem translate {c d a : ℝ} (hcd : c < d) (p : Profile n F)
    (hs : Tendsto (fun s => s ^ 2 * deriv F s) atTop (𝓝 (-a))) :
    Tendsto (fun s => s ^ 2 * (F (s + c) - F (s + d))) atTop (𝓝 ((d - c) * a)) := by
  have ratio (u : ℝ) : Tendsto (fun s : ℝ => (s + u) / s) atTop (𝓝 1) := by
    have ht := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul u).const_add 1
    rw [mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h
    change 1 + u * s⁻¹ = _
    field_simp
  have mean (s : ℝ) : ∃ t ∈ Ioo (s + c) (s + d),
      F (s + d) - F (s + c) = (d - c) * deriv F t := by
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F (deriv F) (add_lt_add_right hcd s)
      p.smooth.continuous.continuousOn (fun x _ => (p.smooth.differentiable (by simp) x).hasDerivAt)
    rw [eq_div_iff (sub_ne_zero.mpr (add_lt_add_right hcd s).ne')] at he
    exact ⟨t, ht, by linarith⟩
  choose m hm eq using mean
  have top : Tendsto m atTop atTop := tendsto_atTop_mono
    (f := fun s : ℝ => s + c) (fun s => (hm s).1.le) (tendsto_atTop_add_const_right _ c tendsto_id)
  have hmdiv : Tendsto (fun s => m s / s) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ratio c) (ratio d)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h
      exact div_le_div_of_nonneg_right (hm s).1.le h.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h
      exact div_le_div_of_nonneg_right (hm s).2.le h.le
  have hr : Tendsto (fun s => s / m s) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one, Pi.inv_apply] using hmdiv.inv₀ one_ne_zero
  have lim := ((hr.pow 2).mul (hs.comp top)).const_mul (c - d)
  rw [one_pow, one_mul, show (c - d) * -a = (d - c) * a by ring] at lim
  apply lim.congr'
  filter_upwards [top.eventually_gt_atTop 0] with s h
  change (c - d) * ((s / m s) ^ 2 * (m s ^ 2 * deriv F (m s))) = _
  rw [show (s / m s) ^ 2 * (m s ^ 2 * deriv F (m s)) = s ^ 2 * deriv F (m s) by field_simp]
  linear_combination s ^ 2 * eq s

/-- No derivative control of the actual curvature is needed for the phase limit.
A scalar error little-o of f⁻² detects the translation. -/
theorem phase_limit {α : Type*} {l : Filter α} {u v : α → ℝ} {a c : ℝ}
    (p : Profile n F) (ha : 0 < a)
    (hs : Tendsto (fun s => s ^ 2 * deriv F s) atTop (𝓝 (-a)))
    (hu : Tendsto u l atTop) (hv : ∀ x, 0 ≤ v x)
    (err : Tendsto (fun x => u x ^ 2 * (F (v x) - F (u x + c))) l (𝓝 0)) :
    Tendsto (fun x => v x - u x) l (𝓝 c) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    have h := err.eventually_lt ((translate hb p hs).comp hu)
      (mul_pos (sub_pos.mpr hb) ha)
    filter_upwards [h, hu.eventually_gt_atTop (-b)] with x hx hux
    change _ < u x ^ 2 * (F (u x + b) - F (u x + c)) at hx
    have e := lt_of_mul_lt_mul_left hx (sq_nonneg (u x))
    have h' : 0 ≤ u x + b := by linarith
    have t := (p.decreasing.lt_iff_gt (hv x) h').mp (by linarith only [e])
    linarith
  · intro b hb
    have h := err.neg.eventually_lt ((translate hb p hs).comp hu)
      (by rw [neg_zero]; exact mul_pos (sub_pos.mpr hb) ha)
    filter_upwards [h, hu.eventually_gt_atTop (-b)] with x hx hux
    change -(u x ^ 2 * (F (v x) - F (u x + c))) < u x ^ 2 * (F (u x + c) - F (u x + b)) at hx
    rw [← mul_neg, neg_sub] at hx
    have e := lt_of_mul_lt_mul_left hx (sq_nonneg (u x))
    have h' : 0 ≤ u x + b := by linarith
    have t := (p.decreasing.lt_iff_gt h' (hv x)).mp (by linarith only [e])
    linarith

private theorem alternative [ConnectedSpace M] [NoncompactSpace M] {c : ℝ}
    (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (Z : (x : M) → TangentSpace I x)
    (hz : Continuous fun x => g.inner x (Z x) (Z x))
    (sub : ∀ x, 0 ≤ ΔG g u x + g.inner x (Z x) (gradFun g u x))
    (lim : Tendsto u (cocompact M) (𝓝 c)) (o : M) (ho : u o = 0) :
    (c = 0 ∧ ∀ y, u y = 0) ∨ (0 < c ∧ ∀ y, u y < c) := by
  have le (x : M) : u x ≤ c := by
    by_contra! h
    obtain ⟨K, hK, hK'⟩ := mem_cocompact.mp (lim.eventually (gt_mem_nhds h))
    have out (y) (hy : y ∉ K) : u y < u x := hK' hy
    have hx : x ∈ K := by_contra fun hn => (lt_irrefl _ (out x hn))
    obtain ⟨q, _, hq⟩ := hK.exists_isMaxOn ⟨x, hx⟩ u.contMDiff.continuous.continuousOn
    have top (y) : u y ≤ u q := by
      by_cases hy : y ∈ K
      · exact hq hy
      exact (out y hy).le.trans (hq hx)
    have hconst : (⇑u) = fun _ => u q := funext (stationary g u Z hz sub q top)
    rw [hconst] at lim
    exact (h.trans_le (top x)).ne (tendsto_nhds_unique lim tendsto_const_nhds)
  by_cases strict : ∀ y, u y < c
  · exact Or.inr ⟨ho ▸ strict o, strict⟩
  push Not at strict
  obtain ⟨q, hq⟩ := strict
  have all := stationary g u Z hz sub q (fun y => (le y).trans hq)
  have z : u q = 0 := (all o).symm.trans ho
  exact Or.inl ⟨(le_antisymm hq (le q)).trans z, fun y => (all y).trans z⟩

/-- Normalization and end hypotheses for the intrinsic comparison. The
translation c is a single real number. No sign or pointwise comparison with
a translate is imposed. -/
structure Matched (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (F : ℝ → ℝ) (c : ℝ) : Prop where
  sol : gradientRicciSoliton g (-f) 0
  ham : ∀ y, metricScalarAt g y + g.inner y (gradFun g f y) (gradFun g f y) = 1
  positive : ∀ y, 0 < metricScalarAt g y
  nonneg : ∀ y, 0 ≤ f y
  minimum : ∃ o, f o = 0
  proper : Tendsto f (cocompact M) atTop
  slope : ∃ a : ℝ, 0 < a ∧ Tendsto (fun s => s ^ 2 * deriv F s) atTop (𝓝 (-a))
  error : Tendsto (fun x => f x ^ 2 * (metricScalarAt g x - F (f x + c))) (cocompact M) (𝓝 0)

variable {c : ℝ}

/-- The global phase alternative. A zero shift determines the full Ricci
tensor. Every nonzero shift is positive and gives strict scalar comparison. -/
theorem comparison [ConnectedSpace M] [NoncompactSpace M]
    (p : Profile (Module.finrank ℝ E) F) (h : Matched g f F c) :
    (c = 0 ∧ (∀ x, F (f x) = metricScalarAt g x) ∧
      ∀ x v w, defect g f f F x v w = 0) ∨
    (0 < c ∧ ∀ x, F (f x + c) < metricScalarAt g x) := by
  have range (x : M) : metricScalarAt g x ∈ Ioc 0 1 := by
    have grad : 0 ≤ g.inner x (gradFun g f x) (gradFun g f x) := by
      by_cases e : gradFun g f x = 0
      · rw [e, map_zero]
      exact (g.pos x _ e).le
    exact ⟨h.positive x, by linarith only [h.ham x, grad]⟩
  obtain ⟨T, hT⟩ := lift_profile p (⟨metricScalarAt g, metricScalar_smooth g⟩ : C^∞⟮I, M; ℝ⟯) range
  have ht (x) := (hT x).1
  have eq (x) : F (T x) = metricScalarAt g x := (hT x).2
  obtain ⟨a, ha, hs⟩ := h.slope
  have lim : Tendsto (⇑(T - f)) (cocompact M) (𝓝 c) :=
    phase_limit (v := T) p ha hs h.proper ht (by simp only [eq]; exact h.error)
  have sub (x : M) :
      0 ≤ ΔG g (T - f) x + g.inner x (drift g f T F x) (gradFun g (⇑(T - f)) x) := by
    obtain ⟨e, he⟩ := exists_orthonormal_basis g x
    apply nonneg_of_mul_nonneg_right _ (p.pos (ht x))
    rw [phase_square p h.sol h.ham ht eq x e he]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨o, ho⟩ := h.minimum
  have hmin : IsLocalMin (⇑f) o := Eventually.of_forall fun y =>
    show f o ≤ f y from ho.symm ▸ h.nonneg y
  have crit : gradFun g f o = 0 := gradFun_eq_zero_of_mfderiv_eq_zero g f
    (mfderiv_eq_zero_at_spatial_min hmin (f.contMDiff.mdifferentiable (by simp) o))
  have tip := h.ham o
  rw [crit, map_zero, add_zero] at tip
  have zero : (T - f) o = 0 := by
    change T o - f o = 0
    rw [ho, sub_zero]
    exact p.decreasing.injOn (ht o) (mem_Ici.mpr le_rfl) ((eq o).trans (tip.trans p.tip.symm))
  rcases alternative g (T - f) _ (drift_cont g f T p ht) sub lim o zero with
    ⟨hc, he⟩ | ⟨hc, hl⟩
  · have same (x) : T x = f x := sub_eq_zero.mp (he x)
    have matchR (x) : F (f x) = metricScalarAt g x := (same x) ▸ eq x
    exact Or.inl ⟨hc, matchR, tensor_equality p h.sol h.ham h.nonneg matchR⟩
  refine Or.inr ⟨hc, fun x => ?_⟩
  rw [← eq x]
  have gap : T x - f x < c := hl x
  exact p.decreasing (ht x) (add_nonneg (h.nonneg x) hc.le) (by linarith)

/-- Logarithmic length convention: exp(2w) multiplies the metric. -/
def coefficient (n : ℕ) (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 - 2 * (n - 1 : ℝ) * deriv w s

/-- One-variable data of the flattening. The last equation says exactly
that the model conformal scalar curvature is zero. -/
structure Flattening (n : ℕ) (F w : ℝ → ℝ) : Prop where
  dim : 2 < n
  smooth : ContDiff ℝ ∞ w
  grows : ∀ s > 0, 0 < deriv w s
  flat : ∀ s ≥ 0, F s * coefficient n w s =
    (1 - F s) * (2 * (n - 1 : ℝ) * deriv (deriv w) s +
      (n - 1 : ℝ) * (n - 2 : ℝ) * deriv w s ^ 2)

variable {w : ℝ → ℝ}

private theorem model_range (p : Profile n F) {t : ℝ} (ht : 0 < t) : F t ∈ Ioo 0 1 := by
  have h := p.decreasing (mem_Ici.mpr le_rfl) ht.le ht
  rw [p.tip] at h
  refine ⟨?_, h⟩
  have h' : t < t + 1 := by linarith
  refine lt_of_le_of_lt ?_ (p.decreasing ht.le (ht.trans h').le h')
  exact le_of_tendsto p.infinity ((eventually_gt_atTop (t + 1)).mono fun x hx =>
    (p.decreasing (ht.trans h').le ((ht.trans h').trans hx).le hx).le)

/-- Positivity of J/U in the power convention, without integrating the singular
damping coefficient at zero. -/
theorem coefficient_pos (p : Profile n F) (r : Flattening n F w) {t : ℝ} (ht : 0 < t) :
    0 < coefficient n w t := by
  have hd : ContDiff ℝ ∞ (deriv w) :=
    (r.smooth.of_le (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv'
  have hc : Continuous (coefficient n w) :=
    continuous_const.sub (continuous_const.mul hd.continuous)
  have hz := r.flat 0 le_rfl
  rw [p.tip, one_mul, sub_self, zero_mul] at hz
  by_contra! h
  obtain ⟨z, zmem, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hc.continuousOn
  have ex : ∃ x ∈ Ioc 0 t, IsMinOn (coefficient n w) (Icc 0 t) x := by
    rcases zmem.1.eq_or_lt with heq | hpos
    · refine ⟨t, ⟨ht, le_rfl⟩, fun y hy => ?_⟩
      exact (h.trans (by rw [← heq, hz])).trans (hmin hy)
    · exact ⟨z, ⟨hpos, zmem.2⟩, hmin⟩
  obtain ⟨x, hx, hm⟩ := ex
  have hj := (hm (show t ∈ Icc 0 t from ⟨ht.le, le_rfl⟩)).trans h
  have range := model_range p hx.1
  have hn : (2 : ℝ) < n := by exact_mod_cast r.dim
  have d : 0 < (n - 1 : ℝ) * (n - 2 : ℝ) * deriv w x ^ 2 :=
    mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos (r.grows x hx.1) _)
  have prod := mul_nonpos_of_nonneg_of_nonpos range.1.le hj
  rw [r.flat x hx.1.le] at prod
  have hpos : 0 < -(2 * (n - 1 : ℝ) * deriv (deriv w) x) := by
    linarith only [nonpos_of_mul_nonpos_right prod (sub_pos.mpr range.2), d]
  have diff : HasDerivAt (coefficient n w) (-(2 * (n - 1 : ℝ) * deriv (deriv w) x)) x :=
    (((hd.differentiable (by simp) x).hasDerivAt.const_mul (2 * (n - 1 : ℝ)))).const_sub 1
  have hs := (hasDerivAt_iff_tendsto_slope.mp diff).mono_left (nhdsLT_le_nhdsNE x)
  obtain ⟨y, hy, hslope⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx.1)).and
    (hs.eventually (lt_mem_nhds hpos))).exists
  rw [slope_def_field] at hslope
  have hxy := hm (show y ∈ Icc 0 t from ⟨hy.1.le, hy.2.le.trans hx.2⟩)
  exact hslope.not_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy)
    (sub_nonpos.mpr hy.2.le))

/-- The physical conformal metric on the original manifold, evaluated at
the shifted potential, which need not be constant on model spheres. -/
def Flattening.metric (r : Flattening n F w) (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (c : ℝ) : SmoothRiemannianMetric I M :=
  conformalMetricOfContDiff g (fun x => w (f x + c))
    (r.smooth.contMDiff.comp (f.contMDiff.add contMDiff_const))

private theorem conformal_comp (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g (fun y => φ (u y))
      (hφ.contMDiff.comp u.contMDiff)) x = Real.exp (-(2 * φ (u x))) *
      (metricScalarAt g x - 2 * (Module.finrank ℝ E - 1 : ℝ) *
        (deriv φ (u x) * ΔG g u x +
          deriv (deriv φ) (u x) * g.inner x (gradFun g u x) (gradFun g u x)) -
       (Module.finrank ℝ E - 1 : ℝ) * (Module.finrank ℝ E - 2 : ℝ) *
         deriv φ (u x) ^ 2 * g.inner x (gradFun g u x) (gradFun g u x)) := by
  have hd := hφ.differentiable (by simp)
  have hd' := (hφ.of_le (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv'.differentiable (by simp)
  have h := laplacian_comp (I := I) (LeviCivita g) g hd (hd' (u x))
    (fun y => u.contMDiff.mdifferentiable (by simp) y) ((gradG g u).mdifferentiable x)
  rw [metricScalarAt_conformalMetric, h, laplacian_levi_eq g u.contMDiff,
    gradFun_comp g (hd _) (u.contMDiff.mdifferentiable (by simp) _)]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change Real.exp _ * (metricScalarAt g x - 2 * _ *
    (deriv φ (u x) * ΔG g u x + deriv (deriv φ) (u x) *
    g.inner x (gradFun g u x) (gradFun g u x)) - _) = _
  ring

private theorem cancel_model (R y d q N : ℝ)
    (model : y * (1 - 2 * (N - 1) * d) =
      (1 - y) * (2 * (N - 1) * q + (N - 1) * (N - 2) * d ^ 2)) :
    (1 - y) * (R - 2 * (N - 1) * (d * R + q * (1 - R)) -
        (N - 1) * (N - 2) * d ^ 2 * (1 - R)) =
      (1 - 2 * (N - 1) * d) * (R - y) := by
  linear_combination (1 - R) * model

/-- Strict scalar comparison implies positive scalar curvature of the
actual conformal metric, by Qin's conformal transformation law. -/
theorem conformal_positive (p : Profile (Module.finrank ℝ E) F)
    (r : Flattening (Module.finrank ℝ E) F w) (h : Matched g f F c)
    (hc : 0 < c) (x : M) (gap : F (f x + c) < metricScalarAt g x) :
    0 < metricScalarAt (r.metric g f c) x := by
  have ht := add_pos_of_nonneg_of_pos (h.nonneg x) hc
  have hj := coefficient_pos p r ht
  have dim : 0 < 1 - F (f x + c) := sub_pos.mpr (model_range p ht).2
  have lap : ΔG g f x = metricScalarAt g x := by
    have tr := gradientRicciSoliton_trace h.sol x
    rw [lap_neg] at tr
    linarith
  have len : g.inner x (gradFun g f x) (gradFun g f x) = 1 - metricScalarAt g x := by
    linarith only [h.ham x]
  have sh : ContDiff ℝ ∞ (fun z => w (z + c)) := r.smooth.comp (contDiff_id.add contDiff_const)
  have e := conformal_comp g f sh x
  rw [show deriv (fun z => w (z + c)) = fun z => deriv w (z + c) from
    funext (deriv_comp_add_const w c), deriv_comp_add_const, lap, len] at e
  unfold Flattening.metric
  rw [e]
  apply mul_pos (Real.exp_pos _)
  apply pos_of_mul_pos_right _ dim.le
  rw [cancel_model _ _ _ _ _ (r.flat _ ht.le)]
  exact mul_pos hj (sub_pos.mpr gap)

-- Write the power factor as exp(d W) so that the chain rule is applied
-- only to globally smooth functions, even when the power is nonintegral.
private theorem power_lap (g : SmoothRiemannianMetric I M) (W : C^∞⟮I, M; ℝ⟯)
    (d : ℝ) (x : M) :
    laplacian (LeviCivita g) g (fun y => Real.exp (d * W y)) x =
      Real.exp (d * W x) * (d * ΔG g W x +
        d ^ 2 * g.inner x (gradFun g W x) (gradFun g W x)) := by
  let u := fun z : ℝ => Real.exp (d * z)
  have hd (s : ℝ) : HasDerivAt u (Real.exp (d * s) * d) s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul d).exp
  have dh : deriv u = fun s => Real.exp (d * s) * d := funext fun s => (hd s).deriv
  have dd (s : ℝ) : HasDerivAt (deriv u) (Real.exp (d * s) * d * d) s := by
    rw [dh]
    exact (hd s).mul_const d
  have h := laplacian_comp (I := I) (LeviCivita g) g
    (fun s => (hd s).differentiableAt) (dd (W x)).differentiableAt
    (fun y => W.contMDiff.mdifferentiable (by simp) y) ((gradG g W).mdifferentiable x)
  rw [(dd _).deriv, (hd _).deriv, laplacian_levi_eq g W.contMDiff] at h
  change laplacian _ _ (fun y => u (W y)) x = _
  rw [h]
  change Real.exp (d * W x) * d * ΔG g W x + Real.exp (d * W x) * d * d *
    g.inner x (gradFun g W x) (gradFun g W x) = _
  ring

private theorem power_identity (g : SmoothRiemannianMetric I M) (φ W : C^∞⟮I, M; ℝ⟯)
    (N ε : ℝ) (hn : N = Module.finrank ℝ E) (hd : 2 < N)
    (he : ∀ x, Real.exp ((N - 2) / 2 * W x) = 1 - ε * φ x) (x : M) :
    (1 - ε * φ x) * (Real.exp (2 * W x) *
      metricScalarAt (conformalMetricOfContDiff g W W.contMDiff) x) =
    (1 - ε * φ x) * metricScalarAt g x + (4 * (N - 1) / (N - 2)) * ε * ΔG g φ x := by
  let v : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const (1 : ℝ) + (-ε) • φ
  have eq : (fun y => Real.exp ((N - 2) / 2 * W y)) = ⇑v := by
    funext y
    rw [he, sub_eq_add_neg, ← neg_mul]
    rfl
  have ll := power_lap g W ((N - 2) / 2) x
  have ls := laplacian_const_smul (I := I) (LeviCivita g) g (-ε)
    (fun y => φ.contMDiff.mdifferentiable (by simp) y) ((gradG g φ).mdifferentiable x)
  have mm : ΔG g ((-ε) • φ) x = -ε * ΔG g φ x := by
    change laplacian (LeviCivita g) g (⇑((-ε) • φ)) x = _ at ls
    rw [laplacian_levi_eq g φ.contMDiff,
      laplacian_levi_eq g ((-ε) • φ).contMDiff] at ls
    exact ls
  rw [eq, he, laplacian_levi_eq g v.contMDiff] at ll
  change ΔG g v x = _ at ll
  unfold v at ll
  rw [Δ_g_add, Δ_g_const, mm, zero_add] at ll
  rw [metricScalarAt_conformalMetric, ← mul_assoc (Real.exp _), ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul, ← hn, laplacian_levi_eq g W.contMDiff]
  have hne : N - 2 ≠ 0 := (sub_pos.mpr hd).ne'
  change (1 - ε * φ x) * (metricScalarAt g x - 2 * (N - 1) * ΔG g W x - _) = _
  field_simp
  linear_combination 4 * (N - 1) * ll

/-- Log length of the perturbation, for a power factor above one half. -/
def logChange (φ : C^∞⟮I, M; ℝ⟯) (ε : ℝ) (hv : ∀ x, 1 / 2 < 1 - ε * φ x) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => (2 / (Module.finrank ℝ E - 2 : ℝ)) * Real.log (1 - ε * φ x), by
    have smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => 1 - ε * φ x) :=
      contMDiff_const.sub (contMDiff_const.mul φ.contMDiff)
    exact contMDiff_const.mul (fun x =>
      (Real.contDiffAt_log.mpr (show 1 - ε * φ x ≠ 0 by linarith [hv x])).comp_contMDiffAt
        (f := fun y => 1 - ε * φ y) (smooth x))⟩

/-- The actual metric after the small conformal perturbation. -/
def perturbed (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (ε : ℝ)
    (hv : ∀ x, 1 / 2 < 1 - ε * φ x) : SmoothRiemannianMetric I M :=
  conformalMetricOfContDiff g (logChange φ ε hv) (logChange φ ε hv).contMDiff

/-- For a bounded cutoff subharmonic off a compact set, every sufficiently
small positive perturbation preserves strict positivity everywhere. -/
theorem perturb_positive (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (hd : 2 < Module.finrank ℝ E) (pos : ∀ x, 0 < metricScalarAt g x)
    (bound : ∃ b, ∀ x, φ x ≤ b) (tail : ∀ᶠ x in cocompact M, 0 ≤ ΔG g φ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hv : ∀ x, 1 / 2 < 1 - ε * φ x,
      ∀ x, 0 < metricScalarAt (perturbed g φ ε hv) x := by
  let N : ℝ := Module.finrank ℝ E
  have hn : 2 < N := by unfold N; exact_mod_cast hd
  let A := 4 * (N - 1) / (N - 2)
  have ha : 0 < A := div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  obtain ⟨b, hb⟩ := bound
  obtain ⟨K, hK, out⟩ := mem_cocompact.mp tail
  let loss (x : M) := -(A * ΔG g φ x) / metricScalarAt g x
  have hl : Continuous loss :=
    (continuous_const.mul (Δ_g_contMDiff g φ).continuous).neg.div
      (metricScalar_smooth g).continuous (fun x => (pos x).ne')
  obtain ⟨C, hC⟩ := hK.bddAbove_image hl.continuousOn
  have le (x : M) : loss x ≤ max C 0 := by
    by_cases hx : x ∈ K
    · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left ..)
    exact (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg ha.le (out hx))) (pos x).le).trans (le_max_right ..)
  have small (a : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * a < 1 / 2 :=
    (continuousAt_id.mul continuousAt_const).continuousWithinAt.eventually
      (gt_mem_nhds (show id (0 : ℝ) * a < 1 / 2 by norm_num))
  filter_upwards [self_mem_nhdsWithin, small b, small (max C 0)] with ε hε hb' hc
  have ep : 0 < ε := hε
  have hv (x) : 1 / 2 < 1 - ε * φ x := by
    linarith only [hb', mul_le_mul_of_nonneg_left (hb x) ep.le]
  refine ⟨hv, fun x => ?_⟩
  let W := logChange φ ε hv
  have he (y) : Real.exp ((N - 2) / 2 * W y) = 1 - ε * φ y := by
    change Real.exp ((N - 2) / 2 * (2 / (N - 2) * Real.log _)) = _
    rw [← mul_assoc, show (N - 2) / 2 * (2 / (N - 2)) = 1 by
      have : N - 2 ≠ 0 := by linarith
      field_simp, one_mul, Real.exp_log (by linarith [hv y])]
  have hloss := (mul_le_mul_of_nonneg_left (le x) ep.le).trans_lt hc
  unfold loss at hloss
  rw [← mul_div_assoc, div_lt_iff₀ (pos x)] at hloss
  apply pos_of_mul_pos_right _ (Real.exp_pos (2 * W x)).le
  apply pos_of_mul_pos_right _ (show 0 ≤ 1 - ε * φ x by linarith [hv x])
  unfold perturbed
  rw [power_identity g φ W N ε rfl hn he]
  unfold A at hloss
  linarith only [hloss, mul_lt_mul_of_pos_right (hv x) (pos x)]

/-- The cutoff on the Euclidean tail, and the corresponding radial multiple
of the Euclidean metric. Only large positive radii enter the limit. -/
def radialFactor (N ε ρ : ℝ) : ℝ :=
  (1 - ε * (ρ ^ (-(N - 2)) + ρ ^ (-(N - 1)))) ^ (4 / (N - 2))

/-- The ADM normalization after contracting a radial multiple of δ with
the Euclidean unit normal and integrating over the coordinate sphere. -/
def radialFlux (N ε ρ : ℝ) : ℝ :=
  -(ρ ^ (N - 1) * deriv (radialFactor N ε) ρ) / 2

/-- Direct differentiation of the radial tail and the limiting flux.
The lower-order term does not contribute to the mass. -/
theorem radial_flux_limit {N : ℝ} (hn : 2 < N) (ε : ℝ) :
    Tendsto (radialFlux N ε) atTop (𝓝 (-2 * ε)) := by
  let v (s : ℝ) := 1 - ε * (s ^ (-(N - 2)) + s ^ (-(N - 1)))
  have hv : Tendsto v atTop (𝓝 1) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hn)).add
      (tendsto_rpow_neg_atTop (show 0 < N - 1 by linarith))
    simpa only [add_zero, mul_zero, sub_zero] using (h.const_mul ε).const_sub 1
  have lim : Tendsto (fun s : ℝ => N - 2 + (N - 1) * s⁻¹) atTop (𝓝 (N - 2)) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (N - 1)).const_add (N - 2)
  have h := ((lim.const_mul ε).mul_const (4 / (N - 2))).mul
    (hv.rpow_const (p := 4 / (N - 2) - 1) (Or.inl one_ne_zero))
  have h' := h.neg.div_const 2
  rw [Real.one_rpow, show -(ε * (N - 2) * (4 / (N - 2)) * 1) / 2 = -2 * ε by
    have := (sub_pos.mpr hn).ne'
    field_simp
    ring] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hv.eventually (lt_mem_nhds zero_lt_one)]
    with s hs hs'
  have dv : HasDerivAt v (-(ε * (-(N - 2) * s ^ (-(N - 2) - 1) +
      -(N - 1) * s ^ (-(N - 1) - 1)))) s :=
    ((((Real.hasDerivAt_rpow_const (p := -(N - 2)) (Or.inl hs.ne')).add
      (Real.hasDerivAt_rpow_const (p := -(N - 1)) (Or.inl hs.ne'))).const_mul ε).const_sub 1)
  have dw := (dv.rpow_const (p := 4 / (N - 2)) (Or.inl hs'.ne')).deriv
  have e1 : s ^ (N - 1) * s ^ (-(N - 2) - 1) = 1 := by
    rw [← Real.rpow_add hs, show N - 1 + (-(N - 2) - 1) = 0 by ring, Real.rpow_zero]
  have e2 : s ^ (N - 1) * s ^ (-(N - 1) - 1) = s⁻¹ := by
    rw [← Real.rpow_add hs, show N - 1 + (-(N - 1) - 1) = -1 by ring, Real.rpow_neg_one]
  have e : s ^ (N - 1) * (-(ε * (-(N - 2) * s ^ (-(N - 2) - 1) +
      -(N - 1) * s ^ (-(N - 1) - 1)))) = ε * (N - 2 + (N - 1) * s⁻¹) := by
    linear_combination ε * (N - 2) * e1 + ε * (N - 1) * e2
  unfold radialFlux radialFactor
  change _ = -(s ^ (N - 1) * deriv (fun z => v z ^ (4 / (N - 2))) s) / 2
  rw [dw, ← mul_assoc, ← mul_assoc, e]

/-- What must still be obtained in an end chart. The caller supplies the
admissibility predicate for the mass inequality and the actual sphere flux.
The flux error tends to zero; its main term is differentiated in this file. -/
structure EndData (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (eligible : SmoothRiemannianMetric I M → Prop)
    (flux : SmoothRiemannianMetric I M → ℝ → ℝ) : Prop where
  bound : ∃ b, ∀ x, φ x ≤ b
  tail : ∀ᶠ x in cocompact M, 0 ≤ ΔG g φ x
  decay : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hv : ∀ x, 1 / 2 < 1 - ε * φ x,
    eligible (perturbed g φ ε hv) ∧
    Tendsto (fun ρ => flux (perturbed g φ ε hv) ρ -
      radialFlux (Module.finrank ℝ E) ε ρ) atTop (𝓝 0)

/-- Conditional reduction to the inequality alone. The input about the end
is needed only for a positive shift. No equality clause for mass is assumed. -/
theorem rigidity_of_mass_inequality [ConnectedSpace M] [NoncompactSpace M]
    (p : Profile (Module.finrank ℝ E) F) (r : Flattening (Module.finrank ℝ E) F w)
    (h : Matched g f F c) (eligible : SmoothRiemannianMetric I M → Prop)
    (flux : SmoothRiemannianMetric I M → ℝ → ℝ)
    (chart : 0 < c → ∃ φ, EndData (r.metric g f c) φ eligible flux)
    (mass : ∀ G, eligible G → (∀ x, 0 ≤ metricScalarAt G x) →
      ∀ m, Tendsto (flux G) atTop (𝓝 m) → 0 ≤ m) :
    c = 0 ∧ (∀ x, F (f x) = metricScalarAt g x) ∧
      ∀ x v w, defect g f f F x v w = 0 := by
  rcases comparison p h with done | ⟨hc, gap⟩
  · exact done
  obtain ⟨φ, e⟩ := chart hc
  have pos (x) := conformal_positive p r h hc x (gap x)
  have small := perturb_positive _ φ r.dim pos e.bound e.tail
  have ep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, ⟨hv, hpos⟩, good⟩ := (ep.and (small.and e.decay)).exists
  obtain ⟨adm, err⟩ := good hv
  have hn : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast r.dim
  have lim := err.add (radial_flux_limit hn ε)
  simp only [sub_add_cancel, zero_add] at lim
  have ge := mass _ adm (fun x => (hpos x).le) _ lim
  exact (ge.not_gt (mul_neg_of_neg_of_pos (by norm_num) hε)).elim

private theorem hess_eq (h : Matched g f F c) (x : M) (v z : TangentSpace I x) :
    hessFun g f x v z = ricciTensor g x v z := by
  have s := h.sol x v z
  have e : (⇑(-f)) = (-1 : ℝ) • (⇑f) := by funext y; simp
  rw [e, hessFun_smul] at s
  change _ + (-1 : ℝ) * hessFun g f x v z = _ at s
  linarith

/-- At every critical point the matched potential is zero and the Hessian
is g/n. In particular this conclusion does not require an angular chart. -/
theorem critical_hessian (p : Profile (Module.finrank ℝ E) F) (h : Matched g f F c)
    (eq : ∀ x, F (f x) = metricScalarAt g x) (x : M) (crit : gradFun g f x = 0) :
    f x = 0 ∧ ∀ v z, hessFun g f x v z = g.inner x v z / (Module.finrank ℝ E : ℝ) := by
  have tip := h.ham x
  rw [crit, map_zero, add_zero] at tip
  have zero : f x = 0 :=
    p.decreasing.injOn (h.nonneg x) (mem_Ici.mpr le_rfl) ((eq x).trans (tip.trans p.tip.symm))
  refine ⟨zero, fun v z => ?_⟩
  have he := tensor_equality p h.sol h.ham h.nonneg eq x v z
  unfold defect at he
  rw [zero, crit, map_zero, zero_apply, mul_zero, zero_mul, add_zero, sub_eq_zero] at he
  have hn : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast p.dim
  have tr := p.trace 0
  rw [p.tip, ← p.isotropic] at tr
  rw [hess_eq h, he, eq_div_iff (by linarith : (Module.finrank ℝ E : ℝ) ≠ 0)]
  linear_combination g.inner x v z * tr

/-- On a transported pair of tangent vectors, the first variation and the
small sphere limit fix the inner product at every radius. The transport,
its first variation and its pole limit are explicit geometric inputs. -/
theorem angular_transport (p : Profile (Module.finrank ℝ E) F) (h : Matched g f F c)
    (eq : ∀ x, F (f x) = metricScalarAt g x)
    (y : ℝ → M) (v z : (t : ℝ) → TangentSpace I (y t)) (speed B : ℝ → ℝ)
    (tan : ∀ t > 0, g.inner (y t) (gradFun g f (y t)) (v t) = 0)
    (variation : ∀ t > 0, HasDerivAt (fun s => g.inner (y s) (v s) (z s))
      (speed t * hessFun g f (y t) (v t) (z t)) t)
    (model : ∀ t > 0, HasDerivAt B
      (speed t * angular (Module.finrank ℝ E) F (f (y t)) * B t) t)
    (hb : ∀ t > 0, 0 < B t) {γ : ℝ}
    (pole : Tendsto (fun t => g.inner (y t) (v t) (z t) / B t) (𝓝[>] 0) (𝓝 γ))
    (r : ℝ) (hr : 0 < r) : g.inner (y r) (v r) (z r) = B r * γ := by
  let a (s : ℝ) := g.inner (y s) (v s) (z s) / B s
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt a 0 t := by
    have e := tensor_equality p h.sol h.ham h.nonneg eq (y t) (v t) (z t)
    unfold defect at e
    rw [tan t ht, mul_zero, zero_mul, add_zero, sub_eq_zero] at e
    have da := (variation t ht).div (model t ht) (hb t ht).ne'
    rw [hess_eq h, e] at da
    convert da using 1
    ring
  have same (t : ℝ) (ht : 0 < t) : a t = a r :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun s hs => (d s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (d s hs).deriv) ht hr
  have lim : Tendsto a (𝓝[>] 0) (𝓝 (a r)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (same t ht).symm)
  have er : a r = γ := tendsto_nhds_unique lim pole
  rw [mul_comm]
  exact (div_eq_iff (hb r hr).ne').mp er

end RicciFlow.Geometry.BryantPhase
