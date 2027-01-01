import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local spacetime point selection
Weight the height of a failed point by the smaller of its squared distance
to the radial boundary and its available past time. Only failed heights need
an upper bound. The time-dependent distance coordinate can come from different
metric spaces at different times.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace RicciFlow.Book.LocalPointSelection

/-- Both entries have units of time under parabolic rescaling. -/
def reserve (D d s a : ℝ) : ℝ := min ((D - d)^2) (s - a)

/-- Select a failure with simultaneous spatial and backward-time room.
The coordinates d and s are independent numerical data here. Their geometric
instantiation uses the actual metric of the post-surgery slice at each time. -/
theorem select_failure {X : Type*} (d time Q : X → ℝ) (good : X → Prop)
    {a b D : ℝ} (hd : ∀ x, 0 ≤ d x)
    {z : X} (hza : a < time z) (hzb : time z ≤ b) (hzd : d z < D)
    (hQz : 0 < Q z) (hbad : ¬ good z)
    (hbounded : ∃ K, ∀ x, a < time x → time x ≤ b → d x < D → ¬ good x → Q x ≤ K) :
    ∃ x, a < time x ∧ time x ≤ b ∧ d x < D ∧ Q z ≤ Q x ∧ ¬ good x ∧
      Q z * reserve D (d z) (time z) a / 2 < Q x * reserve D (d x) (time x) a ∧
      ∀ y, time x - reserve D (d x) (time x) a / 4 ≤ time y →
        time y ≤ time x → d y ≤ d x + (D-d x)/4 → 4 * Q x ≤ Q y → good y := by
  classical
  let A := {x | a < time x ∧ time x ≤ b ∧ d x < D ∧ Q z ≤ Q x ∧ ¬ good x}
  let score (x : X) := Q x * reserve D (d x) (time x) a
  have hzA : z ∈ A := ⟨hza,hzb,hzd,le_rfl,hbad⟩
  obtain ⟨K,hK⟩ := hbounded
  have hK0 : 0 < K := hQz.trans_le (hK z hza hzb hzd hbad)
  have hbdd : BddAbove (score '' A) := by
    refine ⟨K*D^2,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ha,hb,hxD,hQ,hfail⟩ := hx
    have hr : 0 < reserve D (d x) (time x) a :=
      lt_min (sq_pos_of_pos (sub_pos.mpr hxD)) (sub_pos.mpr ha)
    have hroom : reserve D (d x) (time x) a ≤ D^2 :=
      (min_le_left _ _).trans (pow_le_pow_left₀ (sub_nonneg.mpr hxD.le) (by linarith [hd x]) 2)
    exact mul_le_mul (hK x ha hb hxD hfail) hroom hr.le hK0.le
  let B := sSup (score '' A)
  have hzB : score z ≤ B := le_csSup hbdd ⟨z,hzA,rfl⟩
  have hz0 : 0 < score z :=
    mul_pos hQz (lt_min (sq_pos_of_pos (sub_pos.mpr hzd)) (sub_pos.mpr hza))
  have hB : 0 < B := hz0.trans_le hzB
  obtain ⟨v,hv,hbig⟩ := exists_lt_of_lt_csSup (show (score '' A).Nonempty from ⟨_,z,hzA,rfl⟩)
    (show B / 2 < B by linarith)
  obtain ⟨x,hxA,rfl⟩ := hv
  obtain ⟨ha,hb,hxD,hQ,hfail⟩ := hxA
  have hnear : score z / 2 < score x := by linarith only [hzB,hbig]
  refine ⟨x,ha,hb,hxD,hQ,hfail,hnear,?_⟩
  intro y hpast hearly hrad hhigh
  by_contra hfailY
  let w := reserve D (d x) (time x) a
  have hw : 0 < w := lt_min (sq_pos_of_pos (sub_pos.mpr hxD)) (sub_pos.mpr ha)
  have hwS : w ≤ (D-d x)^2 := min_le_left _ _
  have hwT : w ≤ time x-a := min_le_right _ _
  have hyT : 3*w/4 ≤ time y-a := by change time x - w/4 ≤ time y at hpast; linarith
  have hyR : 3*(D-d x)/4 ≤ D-d y := by linarith
  have hyR2 : (3*(D-d x)/4)^2 ≤ (D-d y)^2 := pow_le_pow_left₀ (by linarith) hyR 2
  have hreserveY : 9*w/16 ≤ reserve D (d y) (time y) a := by
    apply le_min
    · nlinarith only [hwS,hyR2]
    · linarith only [hyT,hw.le]
  have hQx : 0 < Q x := hQz.trans_le hQ
  have hyA : y ∈ A :=
    ⟨by linarith, hearly.trans hb, by linarith, by linarith, hfailY⟩
  have hscoreY : 4 * Q x * (9*w/16) ≤ score y :=
    mul_le_mul hhigh hreserveY (by positivity) (by linarith)
  have hbound : score y ≤ B := le_csSup hbdd ⟨y,hyA,rfl⟩
  change B / 2 < Q x * w at hbig
  nlinarith only [hscoreY,hbig,hbound,mul_pos hQx hw]

/-- Once the selected score exceeds four, a curvature-scale ball fits inside
the available quarter of the radial margin. -/
theorem seed_radius_fits {Q C m w : ℝ} (hQ : 0 < Q) (hC : 1 ≤ C) (hm : 0 < m)
    (hscore : 4 < Q * w) (hw : w ≤ m ^ 2) : 1 / (2 * C * Real.sqrt Q) < m / 4 := by
  have hbudget := hscore.trans_le (mul_le_mul_of_nonneg_left hw hQ.le)
  have hs : 2 < Real.sqrt Q * m := by
    by_contra! hn
    have hnonneg := mul_nonneg (Real.sqrt_nonneg Q) hm.le
    have hsquare := pow_le_pow_left₀ hnonneg hn 2
    rw [mul_pow,Real.sq_sqrt hQ.le] at hsquare
    linarith
  have hCmul := mul_le_mul_of_nonneg_right hC (mul_nonneg (Real.sqrt_nonneg Q) hm.le)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  rw [div_lt_iff₀ (mul_pos (mul_pos (by norm_num) hCpos) (Real.sqrt_pos.mpr hQ))]
  nlinarith

end RicciFlow.Book.LocalPointSelection
