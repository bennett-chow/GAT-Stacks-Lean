import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The inverse function theorem on a smooth manifold

Foundations of Riemannian Geometry. Lean 4.35.0-rc3.
DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

The first group of results works with Mathlib's partial diffeomorphisms.
The second studies a normalized equation on a closed ball.
-/

noncomputable section
open Set Function Manifold Filter Metric
open scoped Manifold ContDiff Topology NNReal
open DifferentialGeometry.Topology.Manifold

namespace LocalInverses

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {p : M}

theorem branches (h : IsLocalDiffeomorphAt I J ∞ f p) :
    ∃ U : Set M, ∃ V : Set N, ∃ g : N → M,
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ f p ∈ V ∧
      MapsTo f U V ∧ MapsTo g V U ∧ LeftInvOn g f U ∧ RightInvOn g f V ∧
      ContMDiffOn I J ∞ f U ∧ ContMDiffOn J I ∞ g V := by
  obtain ⟨e, hp, he⟩ := h
  refine ⟨e.source, e.target, e.symm, e.open_source, hp, e.open_target, ?_, ?_,
    fun _ hy => e.map_target hy, ?_, ?_, ?_, e.contMDiffOn_invFun⟩
  · rw [he hp]
    exact e.map_source hp
  · intro x hx
    rw [he hx]
    exact e.map_source hx
  · intro x hx
    rw [he hx]
    exact e.left_inv hx
  · intro y hy
    exact (he (e.map_target hy)).trans (e.right_inv hy)
  · exact e.contMDiffOn_toFun.congr he

theorem left_near (h : IsLocalDiffeomorphAt I J ∞ f p) :
    h.localInverse ∘ f =ᶠ[𝓝 p] id :=
  h.localInverse_eventuallyEq_left

theorem right_near (h : IsLocalDiffeomorphAt I J ∞ f p) :
    f ∘ h.localInverse =ᶠ[𝓝 (f p)] id :=
  h.localInverse_eventuallyEq_right

theorem same_branch {g k : N → M} (hg : g ∘ f =ᶠ[𝓝 p] id)
    (hk : f ∘ k =ᶠ[𝓝 (f p)] id) (hc : ContinuousAt k (f p)) (hp : k (f p) = p) :
    g =ᶠ[𝓝 (f p)] k := by
  have ht : Tendsto k (𝓝 (f p)) (𝓝 p) := by simpa only [ContinuousAt, hp] using hc
  filter_upwards [ht.eventually hg, hk] with y hy hy'
  change g (f (k y)) = k y at hy
  change f (k y) = y at hy'
  rwa [hy'] at hy

theorem necessary (h : IsLocalDiffeomorphAt I J ∞ f p) :
    Bijective (mfderiv I J f p) :=
  (h.mfderivToContinuousLinearEquiv (by simp)).bijective

theorem inverse_derivative (h : IsLocalDiffeomorphAt I J ∞ f p) (v : TangentSpace I p) :
    mfderiv J I h.localInverse (f p) (mfderiv I J f p v) = v :=
  (h.mfderivToContinuousLinearEquiv (by simp)).symm_apply_apply v

theorem derivative_inverse (h : IsLocalDiffeomorphAt I J ∞ f p) (w : TangentSpace J (f p)) :
    mfderiv I J f p (mfderiv J I h.localInverse (f p) w) = w :=
  (h.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply w

section SmoothManifolds
variable [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem sufficient [CompleteSpace E] {U : Set M} (hf : ContMDiffOn I J ∞ f U)
    (hU : IsOpen U) (hp : p ∈ U) (hd : (mfderiv I J f p).IsInvertible) :
    IsLocalDiffeomorphAt I J ∞ f p := by
  have h := (hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  obtain ⟨A, hA⟩ := hd
  exact isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv f hf hU p hp A
    (hA.symm ▸ h.hasMFDerivAt)

variable [FiniteDimensional ℝ E]

theorem local_iff {U : Set M} (hf : ContMDiffOn I J ∞ f U) (hU : IsOpen U) (hp : p ∈ U) :
    IsLocalDiffeomorphAt I J ∞ f p ↔ Bijective (mfderiv I J f p) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨necessary, fun hb => sufficient hf hU hp ?_⟩
  change Bijective (mfderiv I J f p : E →L[ℝ] F) at hb
  let A := LinearEquiv.ofBijective (mfderiv I J f p : E →L[ℝ] F).toLinearMap hb
  exact ⟨A.toContinuousLinearEquiv, rfl⟩

theorem everywhere (hf : ContMDiff I J ∞ f) :
    IsLocalDiffeomorph I J ∞ f ↔ ∀ x, Bijective (mfderiv I J f x) :=
  forall_congr' fun x => local_iff hf.contMDiffOn isOpen_univ (mem_univ x)

theorem open_map (hf : ContMDiff I J ∞ f) (hd : ∀ x, Bijective (mfderiv I J f x)) :
    IsOpenMap f :=
  ((everywhere hf).mpr hd).isOpenMap

theorem global (hf : ContMDiff I J ∞ f) (hd : ∀ x, Bijective (mfderiv I J f x))
    (hb : Bijective f) : ∃ e : Diffeomorph I J M N ∞, (e : M → N) = f :=
  ⟨((everywhere hf).mpr hd).diffeomorphOfBijective hb, rfl⟩

end SmoothManifolds


section Estimates
omit [NormedSpace ℝ E]

variable {K : ℝ≥0} {g : E → E} {r : ℝ} {x z y : E}

/-- One correction for the equation x - g(x) = y. -/
def step (g : E → E) (y x : E) : E := y + g x

theorem fixed_iff : IsFixedPt (step g y) x ↔ x - g x = y := by
  change y + g x = x ↔ _
  rw [sub_eq_iff_eq_add]
  exact eq_comm

theorem lower_bound (hg : LipschitzOnWith K g (closedBall 0 r))
    (hx : x ∈ closedBall (0 : E) r) (hz : z ∈ closedBall (0 : E) r) :
    (1 - (K : ℝ)) * dist x z ≤ dist (x - g x) (z - g z) := by
  have ha := hg.dist_le_mul x hx z hz
  rw [dist_eq_norm, dist_eq_norm] at ha ⊢
  have hi := norm_add_le ((x - g x) - (z - g z)) (g x - g z)
  rw [show (x - g x) - (z - g z) + (g x - g z) = x - z by abel] at hi
  linarith

theorem injective_on (hK : K < 1) (hg : LipschitzOnWith K g (closedBall 0 r)) :
    InjOn (fun x => x - g x) (closedBall 0 r) := by
  intro x hx z hz h
  have hi := lower_bound hg hx hz
  change x - g x = z - g z at h
  rw [h, dist_self] at hi
  have hkr : (K : ℝ) < 1 := by exact_mod_cast hK
  by_contra hne
  exact (not_lt_of_ge hi) (mul_pos (sub_pos.mpr hkr) (dist_pos.mpr hne))

theorem inside (hr : 0 < r) (hg : LipschitzOnWith K g (closedBall 0 r))
    (h0 : g 0 = 0) (hy : ‖y‖ < (1 - (K : ℝ)) * r) :
    MapsTo (step g y) (closedBall 0 r) (ball 0 r) := by
  intro x hx
  have ha := hg.dist_le_mul x hx 0 (mem_closedBall_self hr.le)
  rw [h0, dist_zero_right, dist_zero_right] at ha
  rw [mem_closedBall, dist_zero_right] at hx
  rw [mem_ball, dist_zero_right, step]
  have hb := ha.trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem solve [CompleteSpace E] (hr : 0 < r) (hK : K < 1)
    (hg : LipschitzOnWith K g (closedBall 0 r)) (h0 : g 0 = 0)
    (hy : ‖y‖ < (1 - (K : ℝ)) * r) :
    ∃ x ∈ ball (0 : E) r, x - g x = y ∧
      Tendsto (fun n : ℕ => (step g y)^[n] 0) atTop (𝓝 x) := by
  have hm := inside hr hg h0 hy
  have hs : MapsTo (step g y) (closedBall 0 r) (closedBall 0 r) :=
    fun _ hx => ball_subset_closedBall (hm hx)
  have hc : ContractingWith K (hs.restrict _ _ _) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    change dist (y + g a) (y + g b) ≤ (K : ℝ) * dist (a : E) (b : E)
    rw [dist_add_left]
    exact hg.dist_le_mul a a.property b b.property
  obtain ⟨x, hx, he, ht, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hs hc (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have hb := hm hx
  rw [he.eq] at hb
  exact ⟨x, hb, fixed_iff.mp he, ht⟩

theorem unique_solution [CompleteSpace E] (hr : 0 < r) (hK : K < 1)
    (hg : LipschitzOnWith K g (closedBall 0 r)) (h0 : g 0 = 0)
    (hy : ‖y‖ < (1 - (K : ℝ)) * r) :
    ∃! x, x ∈ ball (0 : E) r ∧ x - g x = y := by
  obtain ⟨x, hx, he, _⟩ := solve hr hK hg h0 hy
  exact ⟨x, ⟨hx, he⟩, fun z hz => injective_on hK hg (ball_subset_closedBall hz.1)
    (ball_subset_closedBall hx) (hz.2.trans he.symm)⟩

theorem error_bound (hg : LipschitzOnWith K g (closedBall 0 r))
    (hx : x ∈ closedBall (0 : E) r) (hz : z ∈ closedBall (0 : E) r)
    (he : z - g z = y) :
    (1 - (K : ℝ)) * dist x z ≤ dist x (step g y x) := by
  have hb := lower_bound hg hx hz
  rw [he, dist_eq_norm (x - g x), sub_sub, add_comm (g x) y] at hb
  rw [dist_eq_norm x (step g y x)]
  exact hb

end Estimates

section Examples

theorem cube_at_zero : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
  simpa using hasDerivAt_pow 3 (0 : ℝ)

theorem cube_obstruction {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) :
    ¬ (g ∘ (fun x : ℝ => x ^ 3)) =ᶠ[𝓝 0] id := by
  intro h
  have hc : HasDerivAt g (deriv g 0) ((0 : ℝ) ^ 3) := by simpa using hg.hasDerivAt
  have h0 : HasDerivAt (id : ℝ → ℝ) (deriv g 0 * 0) 0 :=
    (hc.comp (h := fun x : ℝ => x ^ 3) 0 cube_at_zero).congr_of_eventuallyEq h.symm
  have h1 := h0.unique (hasDerivAt_id (0 : ℝ))
  simp at h1


/-- The quadratic correction for the two-dimensional grid. -/
def bend (p : ℝ × ℝ) : ℝ × ℝ := (p.2 ^ 2 / 4, p.1 ^ 2 / 4)

theorem quarter_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a ^ 2 / 4 - b ^ 2 / 4| ≤ (1 / 2 : ℝ) * |a - b| := by
  rw [← sub_div, sq_sub_sq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h : |a + b| ≤ 2 := by linarith [abs_add_le a b]
  nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg (a - b))]

theorem grid_contraction :
    LipschitzOnWith (1 / 2) bend (closedBall 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  simp only [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    max_le_iff] at ha hb
  simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, bend,
    Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine max_le ?_ ?_
  · exact (quarter_bound ha.2 hb.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by norm_num))
  · exact (quarter_bound ha.1 hb.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by norm_num))

theorem grid_inverse {y : ℝ × ℝ} (hy : ‖y‖ < 1 / 2) :
    ∃! x, x ∈ ball (0 : ℝ × ℝ) 1 ∧ x - bend x = y := by
  apply unique_solution (by norm_num) (K := 1/2) (by norm_num) grid_contraction
  · ext <;> norm_num [bend]
  · norm_num
    linarith

end Examples

end LocalInverses
