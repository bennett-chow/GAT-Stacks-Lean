/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenOscWeighted
import RicciFlow.Geometry.Operator.Gradient.FiniteCombinations

/-! # The Gram floor on the fiber ball, over the pointwise Gram child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_almost_eucl_slice_loc` (b),
lines 6493–6506.

This file proves the frozen `SplitFiberGramFloorStatementGen E n`
(`Prop173FloorSelectionGenOscWeighted`) from one named child
(`splitFiberGramFloorGen_of_gramPoint`):

* `SplitFiberGramPointStatementGen`: `Lem_almost_eucl_slice_loc` (b) itself. For every
  `β > 0`, once `η ≤ η̄(Y, β)`, the time-`t` gradients of `y' = B(y - y(x))` satisfy
  `|∇y'_i · ∇y'_j - δ_ij| ≤ β` along the intrinsic fiber ball `B^Σ(x, .9h)`.

Proved here:

* **Gram identity.** `Gram(y') = B Gram(y) Bᵀ` pointwise (`inner_gradient_linearAction_eq`),
  hence `|det B| |ω_k| = √det Gram(y')` (`abs_det_mul_jacobian_eq`).
* **Determinant window.** By continuity of `det` at `1` there is `β(k) > 0` such that entries
  within `β` of `δ_ij` force `1/4 < det < 4` (`exists_det_window`).
* **The open set.** `U = {z | 1/2 < |det B| |ω_k|(z) < 2}` is open, since `y(t, ·)` is smooth
  (`IsStrongSplittingMap.smooth`, `t` in the band of `y`), and it contains `B^Σ(x, .9h)` by
  the child applied with `β(k)/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child -/

/-- **Child: pointwise Gram closeness on the fiber ball.** Bamler III,
`Lem_almost_eucl_slice_loc` (b), lines 6493–6506. For an entropy floor `Y` and `β > 0` there
is `η₁ > 0` such that for every `η ≤ η₁`, under the hypotheses of
`SplitFiberGramFloorStatementGen`, for every matrix `B` such that `y' = B(y - y(x))` is a
strong `(k, η, h)`-splitting map at `(x, t)` with `(η, h)`-staticity, the time-`t` gradients
satisfy `|∇y'_i · ∇y'_j - δ_ij| ≤ β` at every point of the intrinsic fiber ball
`B^Σ(x, .9h)`.

Why true: this is the source's part (b), with `ε = η`, `r = h`, `(x₀, t₀) = (x, t)`. The
source hypotheses hold: `y'` is a heat solution on `[t - η⁻¹h², t + h²]` (it is a constant
matrix applied to `y - y(x)`, and `y` solves the heat equation on `[-δ⁻¹, -δ]`, which
contains that interval by the two window hypotheses), it is a strong splitting map on
`[t - η⁻¹h², t - ηh²]`, `h ≤ r_Rm(x, t)`, `N_{x,t}(η⁻¹h²) ≥ -Y`, and `y'(x, t) = 0`. A
`C¹` curve in the fiber from `x` of length `< .9h` stays in `B(x, t, .9h)`, so
`B^Σ(x, .9h)` lies in the source's `Σ' = B^Σ(x₀, t₀, .9r)`. The source proves (b) by
contradiction and smooth compactness (`Lem_splitting_map_HE_control_beyond` bounds `y'` on
`P*(x, t; h)`, interior estimates give `C^∞` subconvergence, and the limit has identity
Gram matrix). Extra hypotheses (staticity, the fiber regularity) are unused by the source.

Size: 800–1500 lines (the dimension-four `SliceChartGramPointStatement` family, with its
oscillation and kernel-mass children, is the model; plus intrinsic-in-ambient balls). -/
def SplitFiberGramPointStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y β : ℝ, 0 < β →
  ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc (0 : ℝ) η₁,
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    X.time = 0 → δ ∈ Ioc (0 : ℝ) (1 / 4) → X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    X.almostStatic δ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber X y t a →
    ∀ x ∈ splitFiber y t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    X.kernelStart ≤ splittingStart t η h →
    splittingStart 0 δ 1 ≤ splittingStart t η h →
    t + h ^ 2 ≤ splittingEnd 0 δ 1 →
    h ≤ (curvatureRadius X.data.S x t).toReal →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x →
    ∀ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
    IsStrongSplittingMap X.data.S.base.metric X.kernel t η h x
      (splittingLinearAction B (poleShiftedCoordinates y t x)) →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel t η h x →
    ∀ z ∈ splitFiberIntrinsicBallGen X y t a x (9 * h / 10), ∀ i j : Fin (n - 2),
      |(X.data.S.base.metric t).inner z
        (gradientFun (X.data.S.base.metric t)
          (splittingLinearAction B (poleShiftedCoordinates y t x) i t) z)
        (gradientFun (X.data.S.base.metric t)
          (splittingLinearAction B (poleShiftedCoordinates y t x) j t) z) -
        (if i = j then 1 else 0)| ≤ β

/-! ## Algebra -/

/-- **The determinant window.** There is `β > 0` such that every `k × k` matrix whose entries
lie within `β` of those of the identity has `1/4 < det < 4`. -/
theorem exists_det_window (k : ℕ) : ∃ β : ℝ, 0 < β ∧ ∀ A : Matrix (Fin k) (Fin k) ℝ,
    (∀ i j, |A i j - (if i = j then 1 else 0)| ≤ β) → 1 / 4 < A.det ∧ A.det < 4 := by
  have hc : Continuous (fun f : Fin k → Fin k → ℝ => (Matrix.of f).det) :=
    (continuous_matrixOf.mpr continuous_id).matrix_det
  let b : Fin k → Fin k → ℝ := fun i j => if i = j then 1 else 0
  have hb : (Matrix.of b).det = 1 := by
    have : Matrix.of b = 1 := by
      ext i j
      simp [b, Matrix.one_apply]
    rw [this, Matrix.det_one]
  obtain ⟨β, hβ, hball⟩ := Metric.continuous_iff.mp hc b (1 / 2) (by norm_num)
  refine ⟨β / 2, by positivity, fun A hA => ?_⟩
  have hd : dist (fun i j => A i j) b < β := by
    rw [dist_pi_lt_iff hβ]
    intro i
    rw [dist_pi_lt_iff hβ]
    intro j
    rw [Real.dist_eq]
    linarith [hA i j]
  have h1 := hball (fun i j => A i j) hd
  rw [Real.dist_eq, hb] at h1
  have h2 : (Matrix.of fun i j => A i j).det = A.det := rfl
  rw [h2] at h1
  constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]

/-- **The Gram identity** `Gram(y') = B Gram(y) Bᵀ` for `y' = B(y - y(x))` at time `t`. -/
theorem inner_gradient_linearAction_eq {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (x z : X.data.M)
    (hy : ∀ j, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y j t) z) (i i' : Fin k) :
    (X.data.S.base.metric t).inner z
      (gradientFun (X.data.S.base.metric t)
        (splittingLinearAction B (poleShiftedCoordinates y t x) i t) z)
      (gradientFun (X.data.S.base.metric t)
        (splittingLinearAction B (poleShiftedCoordinates y t x) i' t) z) =
      (B * Matrix.of (fun a b => (X.data.S.base.metric t).inner z
        (gradientFun (X.data.S.base.metric t) (y a t) z)
        (gradientFun (X.data.S.base.metric t) (y b t) z)) * B.transpose) i i' := by
  set g := X.data.S.base.metric t
  have hsub (j : Fin k) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun w => y j t w - y j t x) z := (hy j).sub mdifferentiableAt_const
  have hf (l : Fin k) : splittingLinearAction B (poleShiftedCoordinates y t x) l t =
      ∑ j, B l j • (fun w => y j t w - y j t x) := by
    funext w
    simp [splittingLinearAction, poleShiftedCoordinates, Finset.sum_apply]
  have hgrad (j : Fin k) : gradientFun g (fun w => y j t w - y j t x) z =
      gradientFun g (y j t) z := by
    rw [gradientFun_sub g (hy j) mdifferentiableAt_const, gradientFun_const, sub_zero]
  have key := gradient_pairing_sum_smul g (f := fun j w => y j t w - y j t x)
    (h := fun j w => y j t w - y j t x) hsub hsub (fun j => B i j) (fun j => B i' j)
  rw [hf i, hf i']
  refine key.trans ?_
  simp only [hgrad, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `|ω_k|` is the square root of the Gram determinant of the gradients of `y(t, ·)`. -/
theorem splitPrefixJacobianGen_last_eq {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (z : X.data.M) :
    splitPrefixJacobianGen X y (Fin.last k) t z =
      Real.sqrt (Matrix.of (fun a b : Fin k => (X.data.S.base.metric t).inner z
        (gradientFun (X.data.S.base.metric t) (y a t) z)
        (gradientFun (X.data.S.base.metric t) (y b t) z))).det :=
  rfl

/-- `|det B| √det G = √det (B G Bᵀ)`. -/
theorem abs_det_mul_sqrt_det_eq {k : ℕ} (B G : Matrix (Fin k) (Fin k) ℝ) :
    |B.det| * Real.sqrt G.det = Real.sqrt (B * G * B.transpose).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show B.det * G.det * B.det = B.det ^ 2 * G.det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-! ## The Gram floor -/

/-- **`SplitFiberGramFloorStatementGen` from the pointwise Gram child.** -/
theorem splitFiberGramFloorGen_of_gramPoint {n : ℕ}
    (hP : SplitFiberGramPointStatementGen.{u} E n) :
    SplitFiberGramFloorStatementGen.{u} E n := by
  intro hE hn Y
  obtain ⟨β, hβ, hdet⟩ := exists_det_window (n - 2)
  obtain ⟨η₁, hη₁, hP'⟩ := hP hE hn Y (β / 2) (by positivity)
  refine ⟨η₁, hη₁, ?_⟩
  intro η hη X δ y hX hδ hks hreg hy hst t ht a hfib x hx h hh hk1 hk2 hk3 hrm hY B hB hS
  have hpt := hP' η hη X δ y hX hδ hks hreg hy hst t ht a hfib x hx h hh hk1 hk2 hk3 hrm hY
    B hB hS
  set g := X.data.S.base.metric t
  have htband : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    have hnn : 0 ≤ η⁻¹ * h ^ 2 := by
      have := hη.1
      positivity
    have hs : splittingStart t η h ≤ t := by
      unfold splittingStart
      linarith
    exact ⟨hk2.trans hs, by nlinarith [sq_nonneg h]⟩
  have hsm (j : Fin (n - 2)) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t) :=
    splitting_component_contMDiff (hy.smooth j) htband
  let G : X.data.M → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ := fun z =>
    Matrix.of (fun a b => g.inner z (gradientFun g (y a t) z) (gradientFun g (y b t) z))
  let F : X.data.M → ℝ := fun z =>
    |B.det| * splitPrefixJacobianGen X y (Fin.last (n - 2)) t z
  have hF (z : X.data.M) : F z = Real.sqrt (B * G z * B.transpose).det := by
    change |B.det| * splitPrefixJacobianGen X y (Fin.last (n - 2)) t z = _
    rw [splitPrefixJacobianGen_last_eq, abs_det_mul_sqrt_det_eq]
  have hGc : Continuous G := by
    apply continuous_matrixOf.mpr
    refine continuous_pi fun a => continuous_pi fun b => ?_
    exact TangentBundle.continuous_g_inner_of_smooth_sections g
      ⟨gradientFun g (y a t), gradientFun_smooth g (hsm a)⟩
      ⟨gradientFun g (y b t), gradientFun_smooth g (hsm b)⟩
  have hFc : Continuous F := by
    have : F = fun z => Real.sqrt (B * G z * B.transpose).det := funext hF
    rw [this]
    exact Real.continuous_sqrt.comp
      ((continuous_const.matrix_mul hGc).matrix_mul continuous_const).matrix_det
  refine ⟨F ⁻¹' Ioo (1 / 2) 2, isOpen_Ioo.preimage hFc, ?_, fun z hz => ⟨hz.1.le, hz.2.le⟩⟩
  intro z hz
  have hGz : ∀ i j, |(B * G z * B.transpose) i j - (if i = j then 1 else 0)| ≤ β := by
    intro i j
    rw [← inner_gradient_linearAction_eq X y B t x z
      (fun j => (hsm j).mdifferentiableAt (by simp)) i j]
    exact (hpt z hz i j).trans (by linarith)
  obtain ⟨hlo, hhi⟩ := hdet _ hGz
  change 1 / 2 < F z ∧ F z < 2
  rw [hF z]
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

end RicciFlow.Bamler.Structure
