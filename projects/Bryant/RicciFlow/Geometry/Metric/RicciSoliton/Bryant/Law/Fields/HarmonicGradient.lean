/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ScaledDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EndForcing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.HarmonicDerivative

/-! # Uniform gradient control of a harmonic field of square-root growth -/

noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness BryantLaw

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- Square-root growth of a drift-harmonic tensor on a shrinking-curvature
end implies bounded covariant derivative. The potential band has width
proportional to its center. -/
theorem NormalEndChart.harmonic_tensor_gradient_bounded (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) {k : ℕ} (T : Field k)
    (heq : weightedRoughField g (-f) T = 0) {t J : ℝ} (hJ : 0 ≤ J)
    (hT : ∀ x, t ≤ f x → tensorSquare g T x ≤ J * f x) :
    ∃ K ≥ 0, ∃ t' : ℝ, ∀ x, t' ≤ f x → tensorSquare g (metricNabla0S g T) x ≤ K := by
  obtain ⟨R, hR, u, hu⟩ := hc.inverse_potential_on_end C
  let c := √(Fintype.card (Fin (k+1) → Fin 4) : ℝ) * (8*k)
  let L := c*(2*R)+77
  have hL : 0 ≤ L := by dsimp [L, c]; positivity
  let t' := 2 * max (max t u) (max C.start 1) + 2
  have hzero {a : ℕ} (y : M) : tensorSquare g (0 : Field a) y = 0 := by
    change normSq0S g y a 0 = 0
    exact (normSq0S_eq_zero_iff ..).mpr rfl
  have hn0 : metricNabla0S g (0 : Field k) = 0 := by
    simpa only [zero_smul] using metricNabla0S_smul g (0 : ℝ) T
  refine ⟨4*L*J, by positivity, t', fun x hx => ?_⟩
  let m := f x
  let s := max (max t u) (max C.start 1)
  have hmx : 2*s+2 ≤ m := hx
  have hu1 : 1 ≤ s := (le_max_right C.start 1).trans (le_max_right _ _)
  have hst : C.start ≤ s := (le_max_left C.start 1).trans (le_max_right _ _)
  have htu' : max t u ≤ s := le_max_left _ _
  have hm : 1 ≤ m := by linarith only [hmx, hu1]
  have hp := zero_lt_one.trans_le hm
  have ht : C.start < m/2 := by linarith only [hmx, hst]
  have htu : max t u ≤ m/2 := by linarith only [hmx, htu']
  let U := √(2*J*m)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hb (y) (hl : m/2 ≤ f y) (hh : f y ≤ 3*m/2) :
      √(tensorSquare g T y) ≤ U ∧ √(tensorSquare g (0 : Field k) y) ≤ 0/m ∧
      √(tensorSquare g (metricNabla0S g (0 : Field k)) y) ≤ 0/(m*√m) ∧
      √(tensorSquare g (metricRm04 g) y) ≤ (2*R)/m := by
    have hl' := htu.trans hl
    have hy : 0 < f y := (half_pos hp).trans_le hl
    have hh' := hT y ((le_max_left t u).trans hl')
    have hcur := hu y ((le_max_right t u).trans hl')
    refine ⟨Real.sqrt_le_sqrt (hh'.trans ?_), ?_, ?_, hcur.trans ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hh hJ, mul_nonneg hJ hp.le]
    · simp [hzero]
    · simp [hn0, hzero]
    · apply (div_le_div_iff₀ hy hp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hl hR]
  have H := scaled_forced_derivative_at_level C hs T 0 heq x hm ht hU le_rfl (show 0 ≤ 2*R by
    positivity) hb
  change tensorSquare g (metricNabla0S g T) x ≤ 2*(L*U^2 + 0^2 + L*(2*0*U))/m at H
  refine H.trans_eq ?_
  rw [show U^2 = 2*J*m from Real.sq_sqrt (by positivity), div_eq_iff hp.ne']
  ring

/-- The gradient conclusion applies to the actual metric dual of any harmonic
vector field by lowering its tangent index. -/
theorem NormalEndChart.harmonic_vector_gradient_bounded (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) (W : Vec)
    (heq : ∀ x, weightedVectorLaplacian g (-f) W x = 0) {t J : ℝ} (hJ : 0 ≤ J)
    (hW : ∀ x, t ≤ f x → g.inner x (W x) (W x) ≤ J * f x) :
    ∃ K ≥ 0, ∃ t' : ℝ, ∀ x, t' ≤ f x →
      tensorSquare g (metricNabla0S g (metricDualOneForm g W)) x ≤ K := by
  apply C.harmonic_tensor_gradient_bounded hs hc _ _ hJ
  · intro x hx
    rw [tensorSquare_metricDual]
    exact hW x hx
  · ext1 x
    exact weightedRoughLaplacian_metricDual_zero heq x

end BryantBlueprint
