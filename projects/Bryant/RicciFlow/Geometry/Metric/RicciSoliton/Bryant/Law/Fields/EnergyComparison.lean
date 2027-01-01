/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TruncatedField

/-! # Barrier comparison in the smooth Dirichlet test space

The ground-state transform and a smooth radial contraction produce a competitor
whose weighted size is uniformly bounded. Its Dirichlet functional is no larger.
This supplies comparison before elliptic regularity or boundary smoothness.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} {Ω : Set M}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "μ" => riemannianVolumeMeasure I₄ M g
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Multiplication of a compactly supported test field by any smooth scalar. -/
def dirichletTestFields.smoothMul (r : C^∞⟮I₄, M; ℝ⟯) (W : dirichletTestFields Ω) :
    dirichletTestFields Ω := by
  refine ⟨smoothSmul r r.contMDiff W.val, ?_⟩
  obtain ⟨K, hK, hKO, hW⟩ := W.property
  exact ⟨K, hK, hKO, fun x hx => by change r x • W.val x = 0; rw [hW x hx, smul_zero]⟩

/-- Functional whose first variation is the zero-boundary weak drift equation. -/
def vectorDirichletFunctional (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (Q : Vec) (U : dirichletTestFields Ω) : ℝ :=
  vectorDirichletForm g f Ω U U / 2 + ∫ x, Real.exp (f x) * g.inner x (Q x) (U.val x)
    ∂(riemannianVolumeMeasure I₄ M g)

/-- Pointwise integrand of the ground-state transform of the inhomogeneous functional. -/
private def groundDensity (g : SmoothRiemannianMetric I₄ M) (f r : C^∞⟮I₄, M; ℝ⟯)
    (Q W : Vec) (x : M) : ℝ :=
  (Real.exp (f x) * r x ^ 2 / 2) * vectorDerivativePairing g W W x +
    (Real.exp (f x) * r x * (-weightedLaplacian g (-f) r x) / 2) * g.inner x (W x) (W x) +
    (Real.exp (f x) * r x) * g.inner x (Q x) (W x)

private theorem integrable_groundDensity (r : C^∞⟮I₄, M; ℝ⟯) (Q W : Vec)
    (hW : HasCompactSupport W) :
    Integrable (groundDensity g f r Q W) μ := by
  have he := Real.continuous_exp.comp f.contMDiff.continuous
  have hr := r.contMDiff.continuous
  have hL := (weightedLaplacian_contMDiff g (-f) r).continuous
  exact ((integrable_mul_vectorDerivativePairing g ((he.mul (hr.pow 2)).div_const 2) W W hW).add
    (integrable_mul_vectorPairing g (((he.mul hr).mul hL.neg).div_const 2) W W hW)).add
      (integrable_mul_vectorPairing g (he.mul hr) Q W hW)

private theorem functional_ground (r : C^∞⟮I₄, M; ℝ⟯) (Q : Vec) (W : dirichletTestFields Ω) :
    vectorDirichletFunctional g f Q (dirichletTestFields.smoothMul r W) =
      ∫ x, groundDensity g f r Q W.val x ∂μ := by
  let U := dirichletTestFields.smoothMul r W
  let a := fun x : M => Real.exp (f x) * vectorDerivativePairing g U.val U.val x
  let b := fun x : M => Real.exp (f x) * g.inner x (Q x) (U.val x)
  let w := groundDensity g f r Q W.val
  have ha : Integrable a μ :=
    weighted_energy_integrable g f _ _ (dirichletTestFields_hasCompactSupport U)
  have hb : Integrable b μ :=
    weighted_pairing_integrable g f _ _ (dirichletTestFields_hasCompactSupport U)
  have hw := integrable_groundDensity (g := g) (f := f) r Q W.val
    (dirichletTestFields_hasCompactSupport W)
  have hi := vector_ground_state_transform g (-f) r W.val (dirichletTestFields_hasCompactSupport W)
  have he : (∫ x, a x + 2 * b x - 2 * w x ∂μ) = 0 := by
    convert hi using 1
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change Real.exp (f x) * vectorDerivativePairing g U.val U.val x +
      2 * (Real.exp (f x) * g.inner x (Q x) (r x • W.val x)) -
      2 * groundDensity g f r Q W.val x = _
    change _ = Real.exp (- -(f x)) * (vectorDerivativePairing g U.val U.val x -
      r x ^ 2 * vectorDerivativePairing g W.val W.val x +
        r x * g.inner x (W.val x) (W.val x) * weightedLaplacian g (-f) r x)
    simp only [groundDensity, map_smul, smul_eq_mul, neg_neg]
    ring
  have hab : Integrable (fun x => a x + 2 * b x) μ := ha.add (hb.const_mul 2)
  rw [integral_sub hab (hw.const_mul 2), integral_add ha (hb.const_mul 2),
    integral_const_mul, integral_const_mul] at he
  change (∫ x, a x ∂μ) / 2 + (∫ x, b x ∂μ) = ∫ x, w x ∂μ
  linarith

/-- A globally pointwise bounded test competitor for the same inhomogeneous
Dirichlet problem, with no increase of its functional. -/
theorem exists_bounded_dirichlet_competitor (r : C^∞⟮I₄, M; ℝ⟯) (Q : Vec) {K : ℝ}
    (hK : 0 < K) (hr : ∀ x, 0 < r x)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ K * (-weightedLaplacian g (-f) r x))
    (U : dirichletTestFields Ω) :
    ∃ V : dirichletTestFields Ω,
      (∀ x, Real.sqrt (g.inner x (V.val x) (V.val x)) ≤ (K + 1) * r x) ∧
      vectorDirichletFunctional g f Q V ≤ vectorDirichletFunctional g f Q U := by
  let ri : C^∞⟮I₄, M; ℝ⟯ := ⟨fun x => (r x)⁻¹, r.contMDiff.inv₀ fun x => (hr x).ne'⟩
  let W := dirichletTestFields.smoothMul ri U
  have hU : dirichletTestFields.smoothMul r W = U := by
    apply Subtype.ext
    ext x
    change r x • (r x)⁻¹ • U.val x = U.val x
    rw [smul_smul, mul_inv_cancel₀ (hr x).ne', one_smul]
  obtain ⟨c, hc⟩ := exists_clipped_vector_field g W.val hK
  let Z := dirichletTestFields.smoothMul c W
  refine ⟨dirichletTestFields.smoothMul r Z, ?_, ?_⟩
  · intro x
    obtain ⟨hc0, _, hsize, _⟩ := hc x
    change Real.sqrt (g.inner x (r x • c x • W.val x) (r x • c x • W.val x)) ≤ _
    rw [Riemannian.sqrt_inner_smul, Riemannian.sqrt_inner_smul,
      abs_of_pos (hr x), abs_of_nonneg hc0, mul_comm]
    exact mul_le_mul_of_nonneg_right hsize (hr x).le
  rw [← hU, functional_ground, functional_ground]
  apply integral_mono (integrable_groundDensity r Q Z.val (dirichletTestFields_hasCompactSupport Z))
    (integrable_groundDensity r Q W.val (dirichletTestFields_hasCompactSupport W))
  intro x
  let n := Real.sqrt (g.inner x (W.val x) (W.val x))
  let L := -weightedLaplacian g (-f) r x
  obtain ⟨hc0, hc1, _, hfix, hmin, henergy⟩ := hc x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hn2 : n^2 = g.inner x (W.val x) (W.val x) :=
    Real.sq_sqrt (metric_inner_self_nonneg g x _)
  have hL : 0 ≤ L := by
    have hnn := (Real.sqrt_nonneg _).trans (hQ x)
    exact nonneg_of_mul_nonneg_right hnn hK
  have hmass : L/2 * (c x)^2 * n^2 + c x * g.inner x (Q x) (W.val x) ≤
      L/2 * n^2 + g.inner x (Q x) (W.val x) := by
    by_cases hs : n ≤ K
    · rw [hfix hs]
      simp
    · have hnc : K ≤ c x * n := hmin (le_of_not_ge hs)
      have hq := Riemannian.abs_inner_le_sqrt_mul_sqrt g x (Q x) (W.val x)
      have hq' := (neg_abs_le (g.inner x (Q x) (W.val x)))
      have hcq := mul_le_mul_of_nonneg_right (hQ x) hn
      change _ ≤ Real.sqrt (g.inner x (Q x) (Q x)) * n at hq
      change _ ≤ K * L * n at hcq
      have hbr : 0 ≤ L * n * ((n+c x*n)/2) + g.inner x (Q x) (W.val x) := by
        nlinarith only [mul_nonneg (mul_nonneg hL hn)
          (show 0 ≤ (n + c x*n)/2 - K by linarith), hcq, hq, hq']
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc1) hbr]
  have hmass' := mul_le_mul_of_nonneg_left hmass (mul_pos (Real.exp_pos (f x)) (hr x)).le
  have henergy' := mul_le_mul_of_nonneg_left henergy
    (show 0 ≤ Real.exp (f x) * (r x)^2 / 2 by positivity)
  change _ ≤ groundDensity g f r Q W.val x
  simp only [groundDensity]
  change _ + _ * g.inner x (c x • W.val x) (c x • W.val x) +
    _ * g.inner x (Q x) (c x • W.val x) ≤ _
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← hn2]
  dsimp only [L] at hmass'
  change Real.exp (f x) * (r x)^2 / 2 * vectorDerivativePairing g Z.val Z.val x ≤ _ at henergy'
  nlinarith only [hmass', henergy']

end BryantBlueprint
