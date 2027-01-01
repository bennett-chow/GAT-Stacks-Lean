import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # An endpoint example for the heat equation

The scalar function below is the spatial profile in a coordinate ball of a flat
three-torus. Its mixed derivative fails at the center. Its ordinary coordinate
Laplacian off the center is bounded by a function tending to zero.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace RicciFlow.ContinuousForcing

/-- The logarithm of the inverse radius, plus one, written in the squared radius. -/
def scale (q : ℝ) : ℝ := 1 - Real.log q / 2

/-- The slowly diverging radial coefficient of the quadratic harmonic polynomial. -/
def profile (q : ℝ) : ℝ := Real.log (scale q)

/-- The coordinate expression near the center, before applying the smooth cutoff. -/
def spatial (x y z : ℝ) : ℝ := x * y * profile (x ^ 2 + y ^ 2 + z ^ 2)

private def first (q : ℝ) : ℝ := -1 / (2 * q * scale q)

private def second (q : ℝ) : ℝ := (2 * scale q - 1) / (4 * q ^ 2 * scale q ^ 2)

private theorem scale_rate {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt scale (-1 / (2 * q)) q := by
  convert (hasDerivAt_const q (1 : ℝ)).sub ((Real.hasDerivAt_log hq).div_const 2) using 1 <;>
    first | rfl | ring

private theorem profile_rate {q : ℝ} (hq : q ≠ 0) (ha : scale q ≠ 0) :
    HasDerivAt profile (first q) q := by
  convert (scale_rate hq).log ha using 1 <;> first | rfl | unfold first; ring

private theorem first_rate {q : ℝ} (hq : q ≠ 0) (ha : scale q ≠ 0) :
    HasDerivAt first (second q) q := by
  have h := (hasDerivAt_const q (-1 : ℝ)).div
    (((hasDerivAt_id q).const_mul 2).mul (scale_rate hq)) (by positivity : 2 * q * scale q ≠ 0)
  convert h using 1
  · rfl
  · unfold second
    dsimp
    field_simp
    ring

private def quad (a b c s : ℝ) : ℝ := a + b * s + c * s ^ 2

private theorem quad_rate (a b c s : ℝ) :
    HasDerivAt (quad a b c) (b + 2 * c * s) s := by
  convert ((hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul b)).add
    (((hasDerivAt_id s).pow 2).const_mul c) using 1 <;> first | rfl | dsimp; ring

private def along (p j k q b c s : ℝ) : ℝ :=
  quad p j k s * profile (quad q b c s)

private theorem along_rate (p j k q b c s : ℝ)
    (hq : quad q b c s ≠ 0) (ha : scale (quad q b c s) ≠ 0) :
    HasDerivAt (along p j k q b c)
      ((j + 2 * k * s) * profile (quad q b c s) +
        quad p j k s * (first (quad q b c s) * (b + 2 * c * s))) s :=
  (quad_rate p j k s).mul ((profile_rate hq ha).comp s (quad_rate q b c s))

private theorem along_second (p j k q b c : ℝ) (hq : q ≠ 0) (ha : scale q ≠ 0) :
    deriv (deriv (along p j k q b c)) 0 =
      2 * k * profile q + 2 * j * b * first q +
        p * (b ^ 2 * second q + 2 * c * first q) := by
  have hQ : HasDerivAt (quad q b c) b 0 := by simpa [quad] using quad_rate q b c 0
  have hP : HasDerivAt (quad p j k) j 0 := by simpa [quad] using quad_rate p j k 0
  have h0 : quad q b c 0 = q := by simp [quad]
  have h1 : quad p j k 0 = p := by simp [quad]
  have hq0 : quad q b c 0 ≠ 0 := by rwa [h0]
  have ha0 : scale (quad q b c 0) ≠ 0 := by rwa [h0]
  have hQ0 : ∀ᶠ s in 𝓝 0, quad q b c s ≠ 0 := hQ.continuousAt.eventually_ne hq0
  have hA0 : ∀ᶠ s in 𝓝 0, scale (quad q b c s) ≠ 0 :=
    ((scale_rate hq0).continuousAt.comp hQ.continuousAt).eventually_ne ha0
  have heq : deriv (along p j k q b c) =ᶠ[𝓝 0] fun s =>
      (j + 2 * k * s) * profile (quad q b c s) +
      quad p j k s * (first (quad q b c s) * (b + 2 * c * s)) := by
    filter_upwards [hQ0, hA0] with s hs ha'
    exact (along_rate p j k q b c s hs ha').deriv
  rw [heq.deriv_eq]
  have hJ := (hasDerivAt_const (0 : ℝ) j).add ((hasDerivAt_id 0).const_mul (2 * k))
  have hB := (hasDerivAt_const (0 : ℝ) b).add ((hasDerivAt_id 0).const_mul (2 * c))
  have hL := (profile_rate hq0 ha0).comp 0 hQ
  have hF := (first_rate hq0 ha0).comp 0 hQ
  convert ((hJ.mul hL).add (hP.mul (hF.mul hB))).deriv using 1
  · rfl
  · dsimp
    rw [h0, h1]
    ring

/-- The actual sum of the three pure second derivatives in the Cartesian chart. -/
def coordinateLaplacian (x y z : ℝ) : ℝ :=
  deriv (deriv (fun s => spatial (x + s) y z)) 0 +
  deriv (deriv (fun s => spatial x (y + s) z)) 0 +
  deriv (deriv (fun s => spatial x y (z + s))) 0

/-- Off the center, the logarithm in the undifferentiated profile cancels from the trace. -/
theorem punctured_laplacian (x y z : ℝ) (hq : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0)
    (ha : scale (x ^ 2 + y ^ 2 + z ^ 2) ≠ 0) :
    let q := x ^ 2 + y ^ 2 + z ^ 2
    coordinateLaplacian x y z = -(x * y / q) * (5 / scale q + 1 / (scale q) ^ 2) := by
  let q := x ^ 2 + y ^ 2 + z ^ 2
  have hx : (fun s => spatial (x + s) y z) = along (x * y) y 0 q (2 * x) 1 := by
    funext s
    have hpoly : x * y + y * s + 0 * s ^ 2 = (x + s) * y := by ring
    have hrad : q + 2 * x * s + 1 * s ^ 2 = (x + s) ^ 2 + y ^ 2 + z ^ 2 := by dsimp [q]; ring
    simp only [along, quad, spatial, hpoly, hrad]
  have hy : (fun s => spatial x (y + s) z) = along (x * y) x 0 q (2 * y) 1 := by
    funext s
    have hpoly : x * y + x * s + 0 * s ^ 2 = x * (y + s) := by ring
    have hrad : q + 2 * y * s + 1 * s ^ 2 = x ^ 2 + (y + s) ^ 2 + z ^ 2 := by dsimp [q]; ring
    simp only [along, quad, spatial, hpoly, hrad]
  have hz : (fun s => spatial x y (z + s)) = along (x * y) 0 0 q (2 * z) 1 := by
    funext s
    have hpoly : x * y + 0 * s + 0 * s ^ 2 = x * y := by ring
    have hrad : q + 2 * z * s + 1 * s ^ 2 = x ^ 2 + y ^ 2 + (z + s) ^ 2 := by dsimp [q]; ring
    simp only [along, quad, spatial, hpoly, hrad]
  change coordinateLaplacian x y z = -(x * y / q) * (5 / scale q + 1 / scale q ^ 2)
  simp only [coordinateLaplacian, hx, hy, hz, along_second _ _ _ q _ _ hq ha]
  unfold first second
  have hq' : q ≠ 0 := hq
  have ha' : scale q ≠ 0 := ha
  field_simp
  have hS : x ^ 2 + y ^ 2 + z ^ 2 = q := rfl
  linear_combination (x * y * (2 * scale q - 1) * 4) * hS
-- End of punctured_laplacian

/-- The origin is a genuine point of continuity of the ordinary coordinate Laplacian. -/
theorem laplacian_continuous_at_origin :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => coordinateLaplacian p.1 p.2.1 p.2.2) 0 := by
  let q := fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
  have hq : Tendsto q (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous q := by dsimp [q]; fun_prop
      simpa [q] using h.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ × ℝ × ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with p hp
      change 0 < p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
      have hne : p ≠ 0 := hp
      by_contra! hn
      apply hne
      ext <;> dsimp <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have ha : Tendsto (fun p => scale (q p)) (𝓝[≠] 0) atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [(tendsto_atBot.1 (Real.tendsto_log_nhdsGT_zero.comp hq)) (2 * (1-k))] with p hp
    change Real.log (q p) ≤ 2 * (1 - k) at hp
    change k ≤ 1 - Real.log (q p) / 2
    linarith
  have hinv := tendsto_inv_atTop_zero.comp ha
  have hbound : Tendsto (fun p => 5 * (scale (q p))⁻¹ + ((scale (q p))⁻¹) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hinv.const_mul 5).add (hinv.pow 2)
  rw [continuousAt_iff_punctured_nhds]
  have hzero : coordinateLaplacian 0 0 0 = 0 := by simp [coordinateLaplacian, spatial]
  change Tendsto (fun p : ℝ × ℝ × ℝ => coordinateLaplacian p.1 p.2.1 p.2.2) _
    (𝓝 (coordinateLaplacian 0 0 0))
  rw [hzero]
  apply squeeze_zero_norm' _ hbound
  filter_upwards [(tendsto_nhdsWithin_iff.1 hq).2, ha.eventually_gt_atTop 0] with p hp hpos
  have hp' : 0 < q p := hp
  rw [Real.norm_eq_abs, punctured_laplacian _ _ _ hp'.ne' hpos.ne']
  change |-(p.1 * p.2.1 / q p) * (5 / scale (q p) + 1 / scale (q p) ^ 2)| ≤ _
  have hc : |p.1 * p.2.1 / q p| ≤ 1 := by
    rw [abs_div, abs_of_pos hp', div_le_one hp']
    dsimp [q]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p.1-p.2.1), sq_nonneg (p.1+p.2.1), sq_nonneg p.2.2]
  have hb : 0 ≤ 5 / scale (q p) + 1 / scale (q p) ^ 2 := by positivity
  rw [abs_mul, abs_neg, abs_of_nonneg hb]
  simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hc hb
-- End of laplacian_continuous_at_origin

/-- The actual inner derivative on the first coordinate axis. -/
theorem transverse_derivative (x : ℝ) (hx : 0 < x) (hsmall : x < 1) :
    deriv (fun y => spatial x y 0) 0 = x * Real.log (1 - Real.log x) := by
  have hq : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hs : scale (x ^ 2) = 1 - Real.log x := by simp [scale, Real.log_pow]
  have ha : scale (x ^ 2) ≠ 0 := hs ▸ (by linarith [Real.log_neg hx hsmall] : 1 - Real.log x ≠ 0)
  have hq0 : HasDerivAt (fun y : ℝ => x ^ 2 + y ^ 2 + 0 ^ 2) 0 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (x ^ 2)).add ((hasDerivAt_id 0).pow 2)).add_const (0 ^ 2)
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul x).mul
    ((profile_rate (by simpa using hq) (by simpa using ha)).comp 0 hq0)
  change deriv ((fun y => x * y) * (profile ∘ fun y : ℝ => x ^ 2 + y ^ 2 + 0 ^ 2)) 0 = _
  simpa [profile, hs] using h.deriv
-- End of transverse_derivative

/-- A finite mixed derivative would give these right-hand difference quotients a finite limit. -/
theorem no_mixed_derivative :
    ¬DifferentiableAt ℝ (fun x => deriv (fun y => spatial x y 0) 0) 0 := by
  let g := fun x => deriv (fun y => spatial x y 0) 0
  have hg0 : g 0 = 0 := by simp [g, spatial]
  have htop : Tendsto (fun h : ℝ => h⁻¹ • (g (0 + h) - g 0)) (𝓝[>] 0) atTop := by
    have hlog : Tendsto (fun h : ℝ => 1 - Real.log h) (𝓝[>] 0) atTop :=
      tendsto_atTop.2 fun k => by
        filter_upwards [(tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero) (1 - k)] with h hh
        linarith
    refine (Real.tendsto_log_atTop.comp hlog).congr' ?_
    have hnear := (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    filter_upwards [self_mem_nhdsWithin, hnear] with h hp hsmall
    have hp' : 0 < h := hp
    simp [g, hg0, transverse_derivative h hp' hsmall, hp'.ne']
  intro hd
  exact (not_tendsto_nhds_of_tendsto_atTop htop (deriv g 0)) hd.hasDerivAt.tendsto_slope_zero_right
-- End of no_mixed_derivative

end RicciFlow.ContinuousForcing
