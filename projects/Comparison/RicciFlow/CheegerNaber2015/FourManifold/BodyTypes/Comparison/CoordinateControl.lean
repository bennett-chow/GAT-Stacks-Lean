import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.SheetCapture
import RicciFlow.CheegerNaber2015.AlmostSplitting.StableZero

/-! Injectivity, disk coverage and invertible differentials in the body coordinates. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- An identity first-jet limit gives uniform coordinate and differential errors on every
compact subwindow. -/
theorem TendstoFirstJetsOn.eventually_close_id {f : ℕ → E → E} {U K : Set E}
    (h : TendstoFirstJetsOn f U (fun x => (x, ContinuousLinearMap.id ℝ E)))
    (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ K, dist (f i z) z < ε ∧ ‖fderiv ℝ (f i) z - .id ℝ E‖ < ε := by
  apply Metric.eventually_forall_of_compact_moving hK
  intro σ hσ z _ x hx hz
  have hc := h x (hKU hx) z hz σ hσ.tendsto_atTop
  have hv := (hc.fst_nhds.dist hz).eventually_lt_const
    (show dist x x < ε by simpa using hε)
  have hlim := hc.snd_nhds.dist (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E))
  have hd := hlim.eventually_lt_const
    (show dist (ContinuousLinearMap.id ℝ E) (.id ℝ E) < ε by simpa using hε)
  exact hv.and (by simpa only [dist_eq_norm] using hd)

/-- A map with first derivative close to the identity is injective on a convex set, and its
differential is invertible at every point of that set. -/
theorem injectiveOn_and_bijective_fderiv_of_close_id {f : E → E} {K : Set E} (hK : Convex ℝ K)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hsmall : ∀ x ∈ K, ‖fderiv ℝ f x - .id ℝ E‖ ≤ 1 / 2) :
    InjOn f K ∧ ∀ x ∈ K, Bijective (fderiv ℝ f x) := by
  let F (x : E) := f x - x
  have hF (x : E) (hx : x ∈ K) : HasFDerivAt F (fderiv ℝ f x - .id ℝ E) x :=
    (hd x hx).hasFDerivAt.sub (hasFDerivAt_id _)
  constructor
  · intro x hx y hy he
    have hh := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hF z hz).hasFDerivWithinAt) hsmall hx hy
    change ‖(f y-y) - (f x-x)‖ ≤ (1/2) * ‖y-x‖ at hh
    rw [he] at hh
    have hsub : f y - y - (f y - x) = -(y-x) := by abel
    rw [hsub,norm_neg] at hh
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))).symm
  · intro x hx
    let A := fderiv ℝ f x
    have hk : Injective A := (LinearMap.ker_eq_bot (f := A.toLinearMap)).mp (by
      ext w
      constructor
      · intro hw
        have he : A w = 0 := hw
        have hh := (A - .id ℝ E).le_opNorm w
        have hq := mul_le_mul_of_nonneg_right (hsmall x hx) (norm_nonneg w)
        have he' : (A - .id ℝ E) w = -w := by simp [he]
        rw [he',norm_neg] at hh
        exact norm_eq_zero.mp (by change ‖A - .id ℝ E‖ * ‖w‖ ≤ _ at hq; linarith [norm_nonneg w])
      · intro hw
        change w = 0 at hw
        simp [hw])
    exact ⟨hk,(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hk⟩

/-- Uniform control of values alone captures the smaller target coordinate disk. -/
theorem closedBall_subset_chart_image_of_close_id {f : E → E} {r ε : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall 0 r)) (h : ∀ x ∈ closedBall 0 r, dist (f x) x ≤ ε) :
    closedBall (0 : E) (r - ε) ⊆ f '' closedBall 0 r := by
  let D := closedBall (0 : E) 1
  let u (z : D) := r • z.val
  have hu (z : D) : u z ∈ closedBall (0:E) r := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.property) hr.le).trans (by simp)
  have hcont : Continuous u := continuous_const.smul continuous_subtype_val
  have hfc : Continuous (fun z : D => f (u z)) := by
    rw [← continuousOn_univ]
    exact hc.comp hcont.continuousOn (fun z _ => hu z)
  obtain hcov := closedBall_subset_range_of_disk_close_affine (0 : E) hr
    (fun z : D => f (u z)) hfc (fun z => by simpa only [zero_add] using h _ (hu z))
  intro y hy
  obtain ⟨z,hz⟩ := hcov hy
  exact ⟨u z,hu z,hz⟩

end DifferentialGeometry.FourManifold
