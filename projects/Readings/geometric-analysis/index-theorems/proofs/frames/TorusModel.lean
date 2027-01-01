import SpherePullback

/-! A global model in periodic coordinates on ℝ⁴/(4ℤ)⁴.
The first entry is the vector field in an orthonormal frame. The last
two entries give the coframe rows on the curved factor. The other two
coframe rows are dx₁ and dx₂ everywhere. -/

noncomputable section
open Metric Real Filter Topology
open scoped ContDiff
namespace IndexTheory.AngularLimit

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "Grid" => Fin 4 → ℤ
local notation "Data4" => (Fin 4 → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

def lattice (z : Grid) : V := WithLp.toLp 2 fun i => 4 * (z i : ℝ)

private theorem plus (u v : Grid) : lattice (u+v) = lattice u + lattice v := by
  ext i
  simp [lattice, mul_add]

private theorem unique_center {x : V} {u v : Grid} (hu : dist x (lattice u) < 1)
    (hv : dist x (lattice v) < 1) : u = v := by
  have h : ‖lattice u - lattice v‖ < 2 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_left (lattice u) (lattice v) x, dist_comm x (lattice u),
      dist_comm x (lattice v)]
  funext i
  have hc := (PiLp.norm_apply_le (lattice u - lattice v) i).trans_lt h
  simp only [lattice, PiLp.sub_apply, Real.norm_eq_abs] at hc
  have hu' : (u i : ℝ) < v i + (1 : ℝ) := by linarith [(abs_lt.mp hc).2]
  have hv' : (v i : ℝ) < u i + (1 : ℝ) := by linarith [(abs_lt.mp hc).1]
  have ha : u i < v i + 1 := by exact_mod_cast hu'
  have hb : v i < u i + 1 := by exact_mod_cast hv'
  omega

private def standard : Data4 := (![0,0,1,0], (1,0), (0,1))

private def cutoff (x : V) : ℝ := smoothTransition (4/3 - 3 * ‖x‖^2)

private def patch (x : V) : Data4 :=
  let v : Data4 := (field x, third (x 2) (x 3), fourth (x 2) (x 3))
  cutoff x • v + (1 - cutoff x) • standard

private theorem flat_outside {x : V} (hx : 2/3 ≤ ‖x‖) :
    patch x = standard := by
  have hk : cutoff x = 0 := smoothTransition.zero_of_nonpos (by nlinarith)
  simp [patch, hk]

private theorem smooth_patch : ContDiff ℝ ∞ patch := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1
  · have hf : ContDiffAt ℝ ∞ field x :=
      smooth_field.contDiffAt (isOpen_ball.mem_nhds (by simpa [mem_ball] using hx))
    have hk : ContDiffAt ℝ ∞ cutoff x :=
      smoothTransition.contDiffAt.comp x (contDiffAt_const.sub
        (contDiffAt_const.mul (contDiff_norm_sq ℝ (E := V)).contDiffAt))
    unfold patch third fourth
    dsimp only
    fun_prop
  · apply (contDiffAt_const (c := standard)).congr_of_eventuallyEq
    filter_upwards [((continuous_norm (E := V)).continuousAt (x := x)).eventually
      (lt_mem_nhds (show (2:ℝ)/3 < ‖x‖ by linarith))] with y hy
    exact flat_outside (le_of_lt hy)

/-- The same smooth patch centered at every lattice point. -/
def periodicData (x : V) : Data4 := by
  classical
  exact if h : ∃ z, dist x (lattice z) < 1 then patch (x - lattice h.choose) else standard

private theorem on_patch {x : V} {z : Grid} (hx : dist x (lattice z) < 1) :
    periodicData x = patch (x - lattice z) := by
  have h : ∃ u, dist x (lattice u) < 1 := ⟨z,hx⟩
  rw [periodicData, dite_eq_left h,unique_center h.choose_spec hx]

private theorem outside_patches {x : V} (hx : ∀ z, 2/3 ≤ dist x (lattice z)) :
    periodicData x = standard := by
  unfold periodicData
  split
  · exact flat_outside (by rw [← dist_eq_norm]; apply hx)
  · rfl

theorem periodic_data_add (x : V) (u : Grid) :
    periodicData (x + lattice u) = periodicData x := by
  by_cases h : ∃ v, dist x (lattice v) < 1
  · obtain ⟨v,hv⟩ := h
    have h' : dist (x + lattice u) (lattice (v+u)) < 1 := by
      rw [plus, dist_add_right]
      exact hv
    rw [on_patch h',plus,add_sub_add_right_eq_sub,on_patch hv]
  · push Not at h
    rw [outside_patches (x := x) (fun v => by linarith [h v])]
    apply outside_patches
    intro v
    have e : lattice v = lattice (v-u) + lattice u := by rw [← plus, sub_add_cancel]
    rw [e,dist_add_right]
    linarith [h (v-u)]

theorem periodic_data_smooth : ContDiff ℝ ∞ periodicData := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : ∃ z, dist x (lattice z) < 1
  · obtain ⟨z,hz⟩ := h
    have hs : ContDiff ℝ ∞ (fun y : V => patch (y - lattice z)) :=
      smooth_patch.comp (contDiff_id.sub contDiff_const)
    apply hs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (lattice z) 1 from hz)] with y hy
    exact on_patch hy
  · push Not at h
    apply (contDiffAt_const (c := standard)).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds x (show (0:ℝ) < 1/3 by norm_num)] with y hy
    apply outside_patches
    intro z
    rw [mem_ball, dist_comm] at hy
    linarith [dist_triangle x y (lattice z),h z]

theorem agrees_near_zero {x : V} (hx : ‖x‖ ≤ 1/3) :
    periodicData x = (field x, third (x 2) (x 3), fourth (x 2) (x 3)) := by
  have hz : lattice 0 = 0 := by ext; simp [lattice]
  have h : dist x (lattice 0) < 1 := by rw [hz,dist_zero_right];linarith
  have hk : cutoff x = 1 := smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])
  rw [on_patch h, hz,sub_zero]
  simp [patch,hk]

/-- There is precisely one orbit of zeros under the lattice of translations. -/
theorem one_zero_mod_lattice (x : V) :
    (periodicData x).1 = 0 ↔ ∃ z, x = lattice z := by
  constructor
  · intro h
    have he : (periodicData x).1 2 = 0 := by rw [h];rfl
    by_cases hx : ∃ z, dist x (lattice z) < 1
    · obtain ⟨z,hz⟩ := hx
      refine ⟨z, ?_⟩
      by_contra hne
      rw [on_patch hz] at he
      let y := x - lattice z
      have hy : ‖y‖ < 1 := by rw [dist_eq_norm] at hz; exact hz
      have hp : 0 < field y 2 :=
        mul_pos (expNegInvGlue.pos_of_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _))
          (height_pos (lt_of_le_of_lt (by simpa using PiLp.norm_apply_le y (1 : Fin 4)) hy))
      change cutoff y * field y 2 + (1 - cutoff y) * 1 = 0 at he
      have hk : 0 ≤ cutoff y := smoothTransition.nonneg _
      have hl : cutoff y ≤ 1 := smoothTransition.le_one _
      rcases hk.eq_or_lt with h0|h0
      · rw [← h0] at he
        norm_num at he
      · linarith [mul_pos h0 hp]
    · push Not at hx
      rw [outside_patches (fun z => show 2/3 ≤ dist x (lattice z) by linarith [hx z])] at he
      exact (one_ne_zero he).elim
  · rintro ⟨z,rfl⟩
    have h := periodic_data_add 0 z
    rw [zero_add,agrees_near_zero (x := 0) (by norm_num)] at h
    rw [h]
    exact (zero_set (mem_ball_self (by norm_num : (0:ℝ)<1))).mpr rfl

/-- Positivity of the coframe determinant throughout the periodic extension. -/
theorem torus_coframe_positive (x : V) :
    wedge (periodicData x).2.1 (periodicData x).2.2 > 0 := by
  by_cases hx : ∃ z, dist x (lattice z) < 1
  · obtain ⟨z,hz⟩ := hx
    rw [on_patch hz]
    let y := x - lattice z
    have hy : ‖y‖ < 1 := by rw [dist_eq_norm] at hz; exact hz
    have sq (i : Fin 4) : (y i)^2 < 1 := by
      have h : |y i| < 1 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le y i) hy
      nlinarith [(abs_lt.mp h).1, (abs_lt.mp h).2]
    have hk : 0 ≤ cutoff y := smoothTransition.nonneg _
    have hl : cutoff y ≤ 1 := smoothTransition.le_one _
    have hr : cutoff y * ((y 2)^2 + (y 3)^2) < 6 := by
      nlinarith [sq 2, sq 3, mul_nonneg (sub_nonneg.mpr hl)
        (add_nonneg (sq_nonneg (y 2)) (sq_nonneg (y 3)))]
    have e : wedge (patch y).2.1 (patch y).2.2 =
        1 - cutoff y * ((y 2)^2 + (y 3)^2) / 6 := by
      simp [patch, wedge, third, fourth, standard]
      ring
    exact e.symm ▸ (by linarith : 1 - cutoff y * ((y 2)^2 + (y 3)^2) / 6 > 0)
  · push Not at hx
    rw [outside_patches (x := x) (fun z => by linarith [hx z])]
    norm_num [standard,wedge]

end IndexTheory.AngularLimit
