import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.NestedMass

/-! # The full interior four-dimensional radial mass profile from the fixed endpoints -/
noncomputable section
open Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold

/-- The actual Jacobian upper bound for contraction through fraction a in a radius-R ball
in dimension four when the lower Ricci bound is −3q². -/
def radialMassFactor (q a R : ℝ) : ℝ := a⁻¹ ^ 4 * Real.exp (q * 3 * R)

theorem tendsto_radialMassFactor {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0)) (a R : ℝ) :
    Tendsto (fun i => radialMassFactor (q i) a R) atTop (𝓝 (a⁻¹ ^ 4)) := by
  have h := (Real.continuous_exp.tendsto _).comp ((hq.mul_const 3).mul_const R)
  simpa only [radialMassFactor, Function.comp_apply, zero_mul, Real.exp_zero, mul_one] using
    h.const_mul (a⁻¹ ^ 4)

/-- A pinched pair of endpoint masses and the nested radial comparison determine every
interior normalized mass, including radii smaller than one quarter. -/
theorem tendsto_interior_mass_of_fixed_endpoints {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (V : ℕ → ℝ → ℝ) (h₄ : ∀ i, V i 4 = 1)
    (hpin : Tendsto (fun i => V i (1 / 4)) atTop (𝓝 ((1 / 16 : ℝ) ^ 4)))
    (hdef : ∀ i a, 0 < a → a ≤ 1 → ∀ r R, 0 < r → r ≤ R → R ≤ 4 →
      let C := radialMassFactor (q i) a R
      0 ≤ C * V i (a * r) - V i r ∧
        C * V i (a * r) - V i r ≤ C * V i (a * R) - V i R)
    {r : ℝ} (hr : 0 < r) (hr₄ : r ≤ 4) : Tendsto (fun i => V i r) atTop (𝓝 ((r/4)^4)) := by
  let a₀ := (1 / 16 : ℝ)
  have hfrac : 0 < a₀ := by norm_num [a₀]
  have hfrac' : a₀ ≤ 1 := by norm_num [a₀]
  have hK := tendsto_radialMassFactor hq a₀ 4
  let K (i : ℕ) := radialMassFactor (q i) a₀ 4
  have htot : Tendsto (fun i => K i * V i (a₀*4) - V i 4) atTop (𝓝 0) := by
    have hh := (hK.mul hpin).sub (tendsto_const_nhds (x := (1:ℝ)))
    norm_num [a₀] at hh
    norm_num [K, a₀, h₄]
    exact hh
  have hstep {s : ℝ} (hs : 0 < s) (hs₄ : s ≤ 4)
      (H : Tendsto (fun i => V i s) atTop (𝓝 ((s/4)^4))) :
      Tendsto (fun i => V i (a₀*s)) atTop (𝓝 (((a₀*s)/4)^4)) := by
    let D i := K i * V i (a₀*s) - V i s
    have hd : Tendsto D atTop (𝓝 0) := squeeze_zero (fun i =>
      (hdef i a₀ hfrac hfrac' s 4 hs hs₄ le_rfl).1) (fun i =>
      (hdef i a₀ hfrac hfrac' s 4 hs hs₄ le_rfl).2) htot
    have hne (i : ℕ) : K i ≠ 0 := by dsimp [K, radialMassFactor]; positivity
    have h := (hd.add H).div hK (by positivity : a₀⁻¹ ^ 4 ≠ 0)
    have he (i : ℕ) : (D i + V i s) / K i = V i (a₀*s) := by
      simp [D, hne]
    convert h.congr (fun i => he i) using 1
    simp [a₀]
    ring
  let radii (k : ℕ) := a₀ ^ k * 4
  have hpos (k : ℕ) : 0 < radii k := by dsimp [radii]; positivity
  have hmax (k : ℕ) : radii k ≤ 4 := by
    change a₀^k * 4 ≤ 4
    nlinarith [pow_le_one₀ hfrac.le hfrac' (n := k)]
  have hdisc (k : ℕ) : Tendsto (fun i => V i (radii k)) atTop (𝓝 ((radii k/4)^4)) := by
    induction k with
    | zero => simp [radii, h₄]
    | succ k ih =>
      have he : radii (k+1) = a₀ * radii k := by dsimp [radii]; rw [pow_succ]; ring
      rw [he]
      exact hstep (hpos k) (hmax k) ih
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hr (by norm_num : (0:ℝ)<4))
    (by norm_num [a₀] : a₀ < 1)
  let b := radii k
  have hb : 0 < b := hpos k
  have hbr : b ≤ r := by dsimp [b, radii]; linarith
  let l := r/4
  let a := b/r
  have hl : 0 < l := by dsimp [l]; positivity
  have hl₁ : l ≤ 1 := by dsimp [l]; linarith
  have ha : 0 < a := div_pos hb hr
  have ha₁ : a ≤ 1 := (div_le_one hr).mpr hbr
  have hlr : l*4 = r := by dsimp [l]; ring
  have hab : a*r = b := div_mul_cancel₀ _ hr.ne'
  let L i := (radialMassFactor (q i) l 4)⁻¹
  let U i := radialMassFactor (q i) a r * V i b
  have hL : Tendsto L atTop (𝓝 ((r/4)^4)) := by
    change Tendsto (fun i => (radialMassFactor (q i) l 4)⁻¹) atTop (𝓝 (l^4))
    simpa only [inv_pow, inv_inv] using
      (tendsto_radialMassFactor hq l 4).inv₀ (by positivity : l⁻¹^4 ≠ 0)
  have hU : Tendsto U atTop (𝓝 ((r/4)^4)) := by
    have h := (tendsto_radialMassFactor hq a r).mul (hdisc k)
    convert h using 1
    congr 1
    change (r/4)^4 = (b/r)⁻¹^4 * (b/4)^4
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU
  · intro i
    have hi := (hdef i l hl hl₁ 4 4 (by norm_num) le_rfl le_rfl).1
    rw [hlr,h₄] at hi
    exact (inv_le_iff_one_le_mul₀ (by dsimp [radialMassFactor]; positivity)).mpr (by linarith)
  · intro i
    have hi := (hdef i a ha ha₁ r r hr le_rfl hr₄).1
    rw [hab] at hi
    exact sub_nonneg.mp hi

end DifferentialGeometry.FourManifold
