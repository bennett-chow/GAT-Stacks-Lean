/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import Mathlib.Tactic.FinCases
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # From moving-frame projector coefficients to the ambient covariant jet

The lowered projector is an actual smooth covariant two-tensor. Its ambient
covariant derivative differs from derivatives of its moving-frame matrix by
one connection term in each tensor slot. For a horizontal frame whose
connection is radial at the point, these two terms vanish on horizontal slots
when the projector annihilates the normal line. Scaling the lowered projector
by `Q` while scaling the metric by `Q` gives the intrinsic `Q^(-1/2)` law.
-/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
/-- A self-adjoint idempotent has norm at most one in the actual metric. This
bounds the radial frame errors for the canonical orthogonal projector. -/
theorem metric_projection_contraction
    (g : SmoothRiemannianMetric I M) (x : M)
    (P : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hid : ∀ v, P (P v) = P v)
    (hsym : ∀ v w, g.inner x (P v) w = g.inner x v (P w))
    (v w : TangentSpace I x) :
    |g.inner x (P v) w| ≤
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  have hcross : g.inner x (P v) (P v) = g.inner x v (P v) := by
    rw [hsym, hid]
  have hnorm : g.inner x (P v) (P v) ≤ g.inner x v v := by
    have hnonneg := metric_inner_self_nonneg g x (v - P v)
    simp only [map_sub, sub_apply] at hnonneg
    rw [g.symm x (P v) v, ← hcross] at hnonneg
    linarith
  exact (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x (P v) w).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnorm) (Real.sqrt_nonneg _))

omit [CompleteSpace E] [T2Space M] in
/-- Lowering the same ambient endomorphism with the rescaled metric multiplies
the covariant tensor by `Q`. This ties the scaling convention to the projector. -/
theorem loweredProjection_scale_apply
    (g : SmoothRiemannianMetric I M) (Q : ℝ) (hQ : 0 < Q)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (P : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ x v w, A x ![v, w] = g.inner x (P x v) w)
    (x : M) (v w : TangentSpace I x) :
    (Q • A) x ![v, w] = (scaleMetric Q hQ g).inner x (P x v) w := by
  change (Q • A x) ![v, w] = _
  rw [Tensor0SSpace.smul_apply, hA, scaleMetric_inner]
  rfl

/-- Exact moving-frame formula, with the actual metric connection and all
connection errors exposed. It applies to the lowered spectral projector. -/
theorem metricNabla_twoTensor_moving_frame
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (X U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    metricNabla0S g A x ![X x, U x, V x] =
      mvfderiv (I := I) (fun y => A y ![U y, V y]) x (X x) -
        A x ![(metricCov g (fun y => U y) x) (X x), V x] -
        A x ![U x, (metricCov g (fun y => V y) x) (X x)] := by
  rw [metricNabla0S_apply]
  have h := totalNabla0SFun_apply_section 2 (metricCov g) X A x ![U x, V x]
  change totalNabla0SFun 2 (metricCov g) A x (Fin.cons (X x) ![U x, V x]) = _
  rw [h]
  have hv := nabla0SFun_eval_smooth_slots (metricCov g) X ![U, V] A x
  have hs (y : M) : (fun a : Fin 2 => (![U, V] a) y) = ![U y, V y] := by
    ext i
    fin_cases i <;> rfl
  simp_rw [hs] at hv
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
  have h0 : Function.update ![U x, V x] 0
      ((metricCov g (fun y => U y) x) (X x)) =
        ![(metricCov g (fun y => U y) x) (X x), V x] := by
    ext i
    fin_cases i <;> simp
  have h1 : Function.update ![U x, V x] 1
      ((metricCov g (fun y => V y) x) (X x)) =
        ![U x, (metricCov g (fun y => V y) x) (X x)] := by
    ext i
    fin_cases i <;> simp
  rw [h0, h1] at hv
  linarith only [hv]

/-- On two horizontal slots a radial frame connection contributes nothing:
the projector extended by zero on the normal line annihilates both errors. -/
theorem metricNabla_horizontal_slots_eq_coefficient_derivative
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (X U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (ν : TangentSpace I x) (a b : ℝ)
    (hU : (metricCov g (fun y => U y) x) (X x) = a • ν)
    (hV : (metricCov g (fun y => V y) x) (X x) = b • ν)
    (hleft : ∀ v, A x ![ν, v] = 0) (hright : ∀ v, A x ![v, ν] = 0) :
    metricNabla0S g A x ![X x, U x, V x] =
      mvfderiv (I := I) (fun y => A y ![U y, V y]) x (X x) := by
  rw [metricNabla_twoTensor_moving_frame, hU, hV]
  have hl : A x ![a • ν, V x] = 0 := by
    have hm := (A x).map_update_smul ![ν, V x] (0 : Fin 2) a ν
    have hs1 : Function.update ![ν, V x] 0 (a • ν) = ![a • ν, V x] := by
      ext i
      fin_cases i <;> simp
    have hs2 : Function.update ![ν, V x] 0 ν = ![ν, V x] := by
      ext i
      fin_cases i <;> simp
    rw [hs1, hs2, hleft] at hm
    simpa only [smul_eq_mul, mul_zero] using hm
  have hr : A x ![U x, b • ν] = 0 := by
    have hm := (A x).map_update_smul ![U x, ν] (1 : Fin 2) b ν
    have hs1 : Function.update ![U x, ν] 1 (b • ν) = ![U x, b • ν] := by
      ext i
      fin_cases i <;> simp
    have hs2 : Function.update ![U x, ν] 1 ν = ![U x, ν] := by
      ext i
      fin_cases i <;> simp
    rw [hs1, hs2, hright] at hm
    simpa only [smul_eq_mul, mul_zero] using hm
  rw [hl, hr, sub_zero, sub_zero]

/-- A derivative on a normal slot is the actual normal-frame connection error.
Vanishing normal components locally is differentiated, not silently assumed to
force a vanishing ambient covariant derivative. -/
theorem metricNabla_normal_slot
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (X N V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (hnormal : ∀ y v, A y ![N y, v] = 0) :
    metricNabla0S g A x ![X x, N x, V x] =
      -A x ![(metricCov g (fun y => N y) x) (X x), V x] := by
  rw [metricNabla_twoTensor_moving_frame]
  have heq : (fun y => A y ![N y, V y]) = fun _ => (0 : ℝ) :=
    funext fun y => hnormal y (V y)
  rw [heq, mvfderiv_const]
  simp only [zero_apply, hnormal, sub_zero, zero_sub]

/-- Moving-frame coefficient derivatives control the actual ambient tensor jet,
with both frame-connection errors retained. In dimension four the component
count gives the explicit factor eight for a covariant three-tensor. -/
theorem metricNabla_norm_le_moving_frame
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (frame : Fin 4 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hframe : ∀ i, basis i = frame i x)
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    {D E₀ : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E₀)
    (hcoeff : ∀ d i j, |mvfderiv (I := I)
      (fun y => A y ![frame i y, frame j y]) x (frame d x)| ≤ D)
    (hleft : ∀ d i j, |A x
      ![(metricCov g (fun y => frame i y) x) (frame d x), frame j x]| ≤ E₀)
    (hright : ∀ d i j, |A x
      ![frame i x, (metricCov g (fun y => frame j y) x) (frame d x)]| ≤ E₀) :
    Real.sqrt (normSq0S g x 3 (metricNabla0S g A x)) ≤ 8 * (D + 2 * E₀) := by
  have hinv : MetricInverseInBasis g x basis (identityInvMetric (Idx := Fin 4)) := by
    intro i j
    constructor <;> simp [identityInvMetric, diagonalInvMetric, horth]
  have hbound (d i j : Fin 4) :
      |metricNabla0S g A x ![frame d x, frame i x, frame j x]| ≤ D + 2 * E₀ := by
    rw [metricNabla_twoTensor_moving_frame]
    apply (abs_sub _ _).trans
    calc
      _ ≤ (|mvfderiv (I := I) (fun y => A y ![frame i y, frame j y]) x (frame d x)| +
          |A x ![(metricCov g (fun y => frame i y) x) (frame d x), frame j x]|) +
          |A x ![frame i x, (metricCov g (fun y => frame j y) x) (frame d x)]| := by
        exact add_le_add (abs_sub _ _) le_rfl
      _ ≤ D + 2 * E₀ := by linarith [hcoeff d i j, hleft d i j, hright d i j]
  have hn := sqrt_normSq0S_le_card_of_component_bound g x 3 basis hinv
    (metricNabla0S g A x) (D + 2 * E₀) (by positivity) (fun slots => by
      have hs : (fun i : Fin 3 => basis (slots i)) =
          ![frame (slots 0) x, frame (slots 1) x, frame (slots 2) x] := by
        ext i
        fin_cases i <;> simp [hframe]
      change |(metricNabla0S g A x) (fun i => basis (slots i))| ≤ _
      rw [hs]
      exact hbound _ _ _)
  have hcard : (Fintype.card (Fin 3 → Fin 4) : ℝ) = 64 := by norm_num
  rw [hcard, show Real.sqrt 64 = 8 by norm_num] at hn
  exact hn

omit [CompleteSpace E] in
/-- The metric connection does not change under constant rescaling. -/
theorem metricNabla0S_scaleMetric
    (g : SmoothRiemannianMetric I M) (Q : ℝ) (hQ : 0 < Q)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    metricNabla0S (scaleMetric Q hQ g) A = metricNabla0S g A := by
  ext x
  simp only [metricNabla0S_apply, metricCov, lcConn_scaleMetric]

omit [CompleteSpace E] in
/-- Scaling the lowered projector by `Q` is essential: its first covariant
jet then scales by exactly `Q^(-1/2)` in norm. This is the tensorial scaling
used for `Q_i^(-1/2) |∇P|` in Proposition `prop:jets`. -/
theorem loweredProjection_nabla_norm_scale
    (g : SmoothRiemannianMetric I M) (Q : ℝ) (hQ : 0 < Q)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) (x : M) :
    Real.sqrt (normSq0S (scaleMetric Q hQ g) x 3
      (metricNabla0S (scaleMetric Q hQ g) (Q • A) x)) =
        Real.sqrt (normSq0S g x 3 (metricNabla0S g A x)) / Real.sqrt Q := by
  rw [metricNabla0S_scaleMetric, metricNabla0S_smul]
  change Real.sqrt (normSq0S (scaleMetric Q hQ g) x 3 (Q • metricNabla0S g A x)) = _
  rw [normSq0S_scale, normSq0S_smul]
  have hc : Q⁻¹ ^ 3 * Q ^ 2 = Q⁻¹ := by field_simp [hQ.ne']
  rw [← mul_assoc, hc, Real.sqrt_mul (inv_nonneg.mpr hQ.le), Real.sqrt_inv]
  ring

/-- Vanishing matrix-coefficient jets and frame-connection contractions imply
vanishing normalized ambient projector jets. The metric and lowered tensor are
both rescaled, so this is a statement about the original intrinsic norm divided
by `sqrt Q`, rather than a coordinate matrix norm. -/
theorem normalized_loweredProjection_nabla_norm_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (A : ℕ → Tensor0SField (I := I) (M := M) ∞ 2) (Q : ℕ → ℝ)
    (hQ : ∀ n, 0 < Q n) (x : ℕ → M)
    (frame : ℕ → Fin 4 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (basis : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
    (hframe : ∀ n i, basis n i = frame n i (x n))
    (horth : ∀ n i j,
      (scaleMetric (Q n) (hQ n) (g n)).inner (x n) (basis n i) (basis n j) =
        if i = j then 1 else 0)
    (D E₀ : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) (hE : ∀ n, 0 ≤ E₀ n)
    (hcoeff : ∀ n d i j, |mvfderiv (I := I)
      (fun y => (Q n • A n) y ![frame n i y, frame n j y])
      (x n) (frame n d (x n))| ≤ D n)
    (hleft : ∀ n d i j, |(Q n • A n) (x n)
      ![(metricCov (scaleMetric (Q n) (hQ n) (g n))
        (fun y => frame n i y) (x n)) (frame n d (x n)), frame n j (x n)]| ≤ E₀ n)
    (hright : ∀ n d i j, |(Q n • A n) (x n)
      ![frame n i (x n), (metricCov (scaleMetric (Q n) (hQ n) (g n))
        (fun y => frame n j y) (x n)) (frame n d (x n))]| ≤ E₀ n)
    (hDlim : Tendsto D atTop (𝓝 0)) (hElim : Tendsto E₀ atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (normSq0S (g n) (x n) 3
      (metricNabla0S (g n) (A n) (x n))) / Real.sqrt (Q n)) atTop (𝓝 0) := by
  have hb (n : ℕ) : Real.sqrt (normSq0S (g n) (x n) 3
      (metricNabla0S (g n) (A n) (x n))) / Real.sqrt (Q n) ≤ 8 * (D n + 2 * E₀ n) := by
    rw [← loweredProjection_nabla_norm_scale (g n) (Q n) (hQ n) (A n) (x n)]
    exact metricNabla_norm_le_moving_frame (scaleMetric (Q n) (hQ n) (g n))
      (Q n • A n) (frame n) (x n) (basis n) (hframe n) (horth n) (hD n) (hE n)
      (hcoeff n) (hleft n) (hright n)
  have hlim : Tendsto (fun n => 8 * (D n + 2 * E₀ n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hDlim.add (hElim.const_mul 2)).const_mul 8
  exact squeeze_zero (fun n => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hb hlim

end RicciFlow.VolumeDichotomy
