/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.VectorDerivative

/-! # First derivative estimates at the potential-parabolic spatial scale -/

noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open BryantLaw

namespace BryantBlueprint

private theorem scaled_derivative_algebra {m U B D R c : ℝ} (hm : 1 ≤ m)
    (hU : 0 ≤ U) (hB : 0 ≤ B) :
    let δ := 1/m
    let r := m/2
    let A := ((2*c*(R/m)+δ) + (4/r+4/r^2) + 2*(16/r^2) + δ)/2
    let L := c*R+77
    2*(A*U^2 + ((D/(m*√m))^2/δ + A*(2*(B/m)*U))/δ) ≤
      (2*(L*U^2 + D^2 + L*(2*B*U)))/m := by
  have hp := zero_lt_one.trans_le hm
  have hs := Real.sq_sqrt hp.le
  have hsp : 0 < √m := Real.sqrt_pos.mpr hp
  let A := ((2*c*(R/m)+1/m) + (4/(m/2)+4/(m/2)^2) + 2*(16/(m/2)^2) + 1/m)/2
  let L := c*R+77
  have hd : (D/(m*√m))^2/(1/m)/(1/m) = D^2/m := by
    field_simp
    nlinarith only [hs]
  have hA : A*m ≤ L := by
    change _ ≤ c*R+77
    dsimp only [A]
    field_simp
    nlinarith only [hm]
  change 2*(A*U^2 + ((D/(m*√m))^2/(1/m) + A*(2*(B/m)*U))/(1/m)) ≤ _
  rw [add_div, hd]
  apply (le_div_iff₀ hp).mpr
  have ht : A*(2*(B/m)*U)/(1/m)*m = A*m*(2*B*U) := by field_simp
  calc 2*(A*U^2 + (D^2/m + A*(2*(B/m)*U)/(1/m)))*m =
        2*(A*m*U^2 + D^2 + A*m*(2*B*U)) := by
          rw [mul_assoc 2 _ m, add_mul, add_mul, ht, div_mul_cancel₀ _ hp.ne']
          ring
       _ ≤ _ := by gcongr

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Scale-covariant interior estimate at level `m`, using only the band
`[m/2,3m/2]`. The coefficient of `U²` is of exact order `1/m`. -/
theorem scaled_forced_derivative_at_level (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    {k : ℕ} (T Q : Field k) (heq : weightedRoughField g (-f) T = Q) (x : M)
    (hm : 1 ≤ f x) (ht : C.start < f x / 2) {U B D R : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hband : ∀ y, f x / 2 ≤ f y → f y ≤ 3 * f x / 2 →
      √(tensorSquare g T y) ≤ U ∧ √(tensorSquare g Q y) ≤ B / f x ∧
      √(tensorSquare g (metricNabla0S g Q) y) ≤ D / (f x * √(f x)) ∧
      √(tensorSquare g (metricRm04 g) y) ≤ R / f x) :
    let c := √(Fintype.card (Fin (k+1) → Fin 4) : ℝ) * (8*k)
    let L := c*R+77
    tensorSquare g (metricNabla0S g T) x ≤
      (2*(L*U^2 + D^2 + L*(2*B*U)))/f x := by
  let m := f x
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hb (y) (hl : m-m/2 ≤ f y) (hh : f y ≤ m+m/2) := hband y
    (by change m/2 ≤ f y; linarith) (by change f y ≤ 3*m/2; linarith)
  have H := forced_tensor_derivative_on_band C hs T Q heq m (r := m/2) (half_pos hp)
    (by change C.start < m-m/2; change C.start < m/2 at ht; linarith) hU
    (div_nonneg hB hp.le) (div_nonneg hR hp.le) (one_div_pos.mpr hp)
    (fun y hl hh => (hb y hl hh).1) (fun y hl hh => (hb y hl.le hh.le).2.1)
    (fun y hl hh => (hb y hl.le hh.le).2.2.1) (fun y hl hh => (hb y hl.le hh.le).2.2.2)
    x (by change m-m/2/2 ≤ m; linarith) (by change m ≤ m+m/2/2; linarith)
  exact H.trans (scaled_derivative_algebra hm hU hB)

end BryantBlueprint
