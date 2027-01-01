import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linter.Lint

/-!
# Principal frames away from umbilics

Use h ≥ k and X, Y for the k and h directions respectively.
The differential statements are in local coordinates.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace PrincipalFrame

theorem discriminant (u v w : ℝ) :
    (u+w)^2 - 4*(u*w-v^2) = (u-w)^2 + (2*v)^2 := by
  ring

theorem umbilic (u v w : ℝ) :
    (u+w)^2 - 4*(u*w-v^2) = 0 ↔ u = w ∧ v = 0 := by
  rw [discriminant]
  constructor
  · intro h
    have hu : (u-w)^2 = 0 := by nlinarith [sq_nonneg (2*v)]
    have hv : v^2 = 0 := by nlinarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hu), sq_eq_zero_iff.mp hv⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem ordered {h k : ℝ} (e : k ≤ h) :
    (h+k + Real.sqrt ((h+k)^2 - 4*(h*k)))/2 = h ∧
    (h+k - Real.sqrt ((h+k)^2 - 4*(h*k)))/2 = k := by
  rw [show (h+k)^2 - 4*(h*k) = (h-k)^2 by ring, Real.sqrt_sq (sub_nonneg.mpr e)]
  constructor <;> ring

section Functions

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : E} {H K : E → ℝ}

omit [NormedSpace ℝ E] in
theorem continuous (ht : ContinuousAt H p) (hd : ContinuousAt K p) :
    ContinuousAt (fun x => (H x + Real.sqrt ((H x)^2 - 4*K x))/2) p ∧
    ContinuousAt (fun x => (H x - Real.sqrt ((H x)^2 - 4*K x))/2) p := by
  constructor <;> fun_prop

theorem smooth (ht : ContDiffAt ℝ ∞ H p) (hd : ContDiffAt ℝ ∞ K p)
    (hg : (H p)^2 - 4*K p ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => (H x + Real.sqrt ((H x)^2 - 4*K x))/2) p ∧
    ContDiffAt ℝ ∞ (fun x => (H x - Real.sqrt ((H x)^2 - 4*K x))/2) p := by
  have d : ContDiffAt ℝ ∞ (fun x => (H x)^2 - 4*K x) p := by fun_prop
  exact ⟨(ht.add (d.sqrt hg)).div_const _, (ht.sub (d.sqrt hg)).div_const _⟩

/-- Candidate for projection onto the h-eigenspace, in a trivialization. -/
def select (L : V →L[ℝ] V) (h k : ℝ) (v : V) := (h-k)⁻¹ • (L v - k • v)

theorem project_smooth {L : E → V →L[ℝ] V} {h k : E → ℝ} {v : E → V}
    (hL : ContDiffAt ℝ ∞ L p) (hh : ContDiffAt ℝ ∞ h p) (hk : ContDiffAt ℝ ∞ k p)
    (hv : ContDiffAt ℝ ∞ v p) (e : h p ≠ k p) :
    ContDiffAt ℝ ∞ (fun x => select (L x) (h x) (k x) (v x)) p := by
  exact ((hh.sub hk).inv (sub_ne_zero.mpr e)).smul ((hL.clm_apply hv).sub (hk.smul hv))

variable (L : V →L[ℝ] V) {h k : ℝ} {x y : V}

theorem acts (e : h ≠ k) (hx : L x = k • x) (hy : L y = h • y) (a b : ℝ) :
    select L h k (a • x + b • y) = b • y := by
  have H : L (a • x + b • y) - k • (a • x + b • y) = (h-k) • (b • y) := by
    rw [map_add, map_smul, map_smul, hx, hy]
    module
  rw [select, H, inv_smul_smul₀ (sub_ne_zero.mpr e)]

theorem eigen (h k : ℝ) (v : V)
    (hc : L (L v) = (h+k) • L v - (h*k) • v) :
    L (select L h k v) = h • select L h k v := by
  unfold select
  rw [map_smul, map_sub, map_smul, hc]
  module

theorem fixes (e : h ≠ k) (hy : L y = h • y) :
    select L h k y = y := by
  rw [select, hy, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr e)]

theorem survives {L : E → V →L[ℝ] V} {h k : E → ℝ} {v : E → V}
    (hL : ContDiffAt ℝ ∞ L p) (hh : ContDiffAt ℝ ∞ h p) (hk : ContDiffAt ℝ ∞ k p)
    (hv : ContDiffAt ℝ ∞ v p) (e : h p ≠ k p)
    (he : L p (v p) = h p • v p) (hn : v p ≠ 0) :
    ∀ᶠ x in 𝓝 p, select (L x) (h x) (k x) (v x) ≠ 0 := by
  have hc := (project_smooth hL hh hk hv e).continuousAt
  exact hc.eventually_ne (by simpa only [fixes (L p) e he] using hn)

end Functions

theorem corner {w : ℝ → ℝ} (hw : DifferentiableAt ℝ w 0) (hp : ∀ t, 0 < w t) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => |t| / (w t)^3) 0 := by
  intro h
  have he : (fun t : ℝ => |t| / (w t)^3 * (w t)^3) = abs := by
    funext t
    exact div_mul_cancel₀ _ (pow_ne_zero _ (hp t).ne')
  exact not_differentiableAt_abs_zero (he ▸ h.mul (hw.pow 3))

section Structure

variable {a b h k xh xk yh yk xxh yyk : ℝ}

theorem coefficients (e : h ≠ k)
    (hx : h*a - yk = k*a) (hy : xh - k*b = -h*b) :
    a = yk/(h-k) ∧ b = -xh/(h-k) := by
  rw [eq_div_iff (sub_ne_zero.mpr e), eq_div_iff (sub_ne_zero.mpr e)]
  constructor
  · linear_combination hx
  · linear_combination hy

theorem quotient {F D : ℝ → ℝ} {f d t : ℝ}
    (hf : HasDerivAt F f t) (hd : HasDerivAt D d t) (hne : D t ≠ 0) :
    HasDerivAt (fun s => F s / D s) ((f*D t - F t*d)/(D t)^2) t :=
  hf.div hd hne

/-- Xb after the quotient rule, with b = -Xh/(h-k) and a = Yk/(h-k). -/
def xb (h k xh xk xxh : ℝ) := (-xxh*(h-k) + xh*(xh-xk))/(h-k)^2

/-- The derivative of a along Y, from the quotient rule. -/
def ya (h k yh yk yyk : ℝ) := (yyk*(h-k) - yk*(yh-yk))/(h-k)^2

theorem expand (h k : ℝ) (xh xk yh yk xxh yyk : ℝ) :
    -xb h k xh xk xxh - ya h k yh yk yyk - (yk/(h-k))^2 - (-xh/(h-k))^2 =
      ((xxh-yyk)*(h-k) - xh*(2*xh-xk) + yk*(yh-2*yk))/(h-k)^2 := by
  unfold xb ya
  rw [div_pow, div_pow, ← neg_div, ← sub_div, ← sub_div, ← sub_div]
  congr 1
  ring

theorem critical (e : h ≠ k) (K : ℝ)
    (hs : K = -xb h k 0 0 xxh - ya h k 0 0 yyk - (0/(h-k))^2 - (-(0 : ℝ)/(h-k))^2) :
    K = (xxh-yyk)/(h-k) := by
  rw [hs, expand h k]
  have hg := sub_ne_zero.mpr e
  field_simp
  ring

theorem obstruction (e : k < h) (K : ℝ) (hK : K = (xxh-yyk)/(h-k))
    (hh : xxh ≤ 0) (hk : 0 ≤ yyk) : K ≤ 0 := by
  rw [hK]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh.trans hk)) (sub_nonneg.mpr e.le)

end Structure

end PrincipalFrame
