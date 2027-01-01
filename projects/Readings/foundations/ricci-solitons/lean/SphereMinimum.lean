/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# A minimum on every sphere of a steady soliton

Real estimates and an abstract maximum argument. The geometric input to the
comparison consists of drift and slope data on scalar curvature
and on local upper supports of distance, including a separate center test.
-/

noncomputable section

namespace RicciFlow.Geometry.SphereMinimum

open scoped RealInnerProductSpace Topology

/-- Completing a square against a test tensor. -/
theorem test_tensor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A T : E) {m : ℝ} (hm : 0 < m) :
    2 * m * ⟪A, T⟫ - ‖T‖ ^ 2 ≤ m ^ 2 * ‖A‖ ^ 2 := by
  have h := sq_nonneg ‖m • A - T‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hm,
    real_inner_smul_left] at h
  linarith

/-- Two estimates on the reciprocal drift from trace and gradient data.
In geometry A is Ric/R, G is the metric and T is the modified metric.
The contraction with T uses the first derivative of the scalar curvature. -/
theorem trace_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A G T : E} {m n k R t D L : ℝ}
    (hk : 0 < k) (hk' : k ≤ 2) (hm : 0 < m) (hn : n = m + k)
    (hR : 0 < R) (hG : ‖G‖ ^ 2 = n) (htr : ⟪A, G⟫ = 1)
    (hT : ‖T‖ ^ 2 = m + k * R ^ 2)
    (hpair : m * ⟪A, T⟫ = m - k * R * D)
    (hD : 2 * D + R ≤ t ^ 2 + 1)
    (hL : L = m * ‖A‖ ^ 2 + 4 * R * t ^ 2 / m) :
    1 - k * R / m * (1 - t ^ 2) ≤ L ∧
    1 - k / n + 2 * (k * R / m) * t ^ 2 ≤ L := by
  have hn' : 0 < n := by linarith
  have ht := test_tensor A T hm
  rw [hT, mul_assoc, hpair] at ht
  have hg := test_tensor A G hn'
  rw [hG, htr] at hg
  have hg' : 1 ≤ n * ‖A‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hg]
  have hrest := mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ R * t ^ 2)
  rw [hL]
  constructor
  · field_simp
    nlinarith only [ht, mul_le_mul_of_nonneg_left hD (mul_pos hk hR).le, hrest]
  · have hmain : 1 - k / n ≤ m * ‖A‖ ^ 2 := by
      field_simp
      nlinarith only [hn, mul_le_mul_of_nonneg_left hg' hm.le]
    apply add_le_add hmain
    field_simp
    nlinarith only [hrest, hk']

/-- The distance penalty. -/
def penalty (b r : ℝ) : ℝ := r - b * Real.log (1 + r / b)

/-- Continuity only on the relevant half-line. -/
theorem continuousOn_penalty {b : ℝ} (hb : 0 < b) :
    ContinuousOn (penalty b) (Set.Ici 0) := by
  refine continuousOn_id.sub (continuousOn_const.mul
    ((continuousOn_const.add (continuousOn_id.div_const b)).log ?_))
  intro r hr
  change 0 ≤ r at hr
  change 1 + r / b ≠ 0
  positivity

/-- A strictly subcritical slope pays for the whole radial comparison. -/
theorem margin {n k t L : ℝ} (hk : 0 < k) (hn : 2 * k ≤ n)
    (ht' : t < 1)
    (h : 1 - (k / n) * ((1 - t ^ 2) / (1 + t ^ 2)) ≤ L) :
    t + n / (n + 4 * k) * (1 - t) < L := by
  have hn' : 0 < n := by linarith
  have hb : 0 < n + 4 * k := by positivity
  have h₁ : (1 + t) / (1 + t ^ 2) < 5 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (5 * t - 2)]
  have h₂ : k / n * (5 / 4) < 4 * k / (n + 4 * k) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hn hk.le]
  have h₃ := mul_lt_mul_of_pos_right
    (lt_trans (mul_lt_mul_of_pos_left h₁ (by positivity : 0 < k / n)) h₂)
    (sub_pos.mpr ht')
  have he : (1 + t) / (1 + t ^ 2) * (1 - t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    ring
  rw [mul_assoc, he] at h₃
  have he' : 4 * k / (n + 4 * k) = 1 - n / (n + 4 * k) := by
    field_simp
    ring
  rw [he'] at h₃
  linarith

/-- The two trace bounds cancel their dependence on the local value E. -/
theorem cancel {n k t E L : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (ha : 1 - E * (1 - t ^ 2) ≤ L) (hb : 1 - k / n + 2 * E * t ^ 2 ≤ L) :
    1 - (k / n) * ((1 - t ^ 2) / (1 + t ^ 2)) ≤ L := by
  have hs : 0 ≤ 1 - t ^ 2 := by nlinarith
  rw [← mul_div_assoc, sub_le_comm, le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg t),
    mul_le_mul_of_nonneg_left hb hs]

/-- If the penalized function has no local maximum, every positive radius
admits a sphere point strictly improving on all the interior values. -/
theorem sphere_gain {X : Type*} [TopologicalSpace X] {f d : X → ℝ}
    (hf : Continuous f) (hd : Continuous d) (proper : ∀ r : ℝ, IsCompact {x | d x ≤ r})
    (h : ∀ x, ¬ IsLocalMax f x) {o : X} (ho : d o = 0) {r : ℝ} (hr : 0 < r) :
    ∃ y, d y = r ∧ IsMaxOn f {x | d x ≤ r} y ∧ ∀ x, d x < r → f x < f y := by
  obtain ⟨y, hy, hm⟩ := (proper r).exists_isMaxOn
    ⟨o, show d o ≤ r by rw [ho]; exact hr.le⟩ hf.continuousOn
  have strict (x : X) (hx : d x < r) : f x < f y := by
    by_contra! hxy
    have hm' : IsMaxOn f {z | d z ≤ r} x := fun z hz => (hm hz).trans hxy
    exact h x (hm'.isLocalMax (hd.continuousAt.eventually (ge_mem_nhds hx)))
  exact ⟨y, le_antisymm hy (le_of_not_gt fun h' => (strict y h').false), hm, strict⟩

/-- Data used of the differential calculus at a point. In the application
the two real outputs are the gradient norm and drift Laplacian. -/
structure Drift (X : Type*) [TopologicalSpace X] where
  has : X → (X → ℝ) → ℝ → ℝ → Prop
  maximum {x : X} {f g : X → ℝ} {s t L K : ℝ} :
    has x f s L → has x g t K → IsLocalMax (fun y => f y - g y) x → s = t ∧ L ≤ K
  chain {x : X} {f : X → ℝ} {s L : ℝ} {F P : ℝ → ℝ} {q : ℝ} :
    has x f s L → (∀ᶠ z in 𝓝 (f x), HasDerivAt F (P z) z) →
    HasDerivAt P q (f x) → has x (fun y => F (f y)) (|P (f x)| * s)
      (P (f x) * L + q * s ^ 2)

variable {X : Type*} [TopologicalSpace X] {J : Drift X}

/-- Pass from the scalar drift equation to the reciprocal at a single point. -/
theorem reciprocal {R : X → ℝ} {x : X} {m a s : ℝ} (hm : 0 < m)
    (hx : 0 < R x) (h : J.has x R s (-2 * R x ^ 2 * a)) :
    J.has x (fun y => m / (2 * R y)) (m * s / (2 * R x ^ 2))
      (m * a + 4 * R x * (m * s / (2 * R x ^ 2)) ^ 2 / m) := by
  have h₁ : ∀ᶠ z in 𝓝 (R x), HasDerivAt (fun r : ℝ => m / (2 * r))
      (-(m / (2 * z ^ 2))) z := by
    filter_upwards [lt_mem_nhds hx] with z hz
    convert (hasDerivAt_const z m).div ((hasDerivAt_id' z).const_mul 2)
      (by change (2 : ℝ) * z ≠ 0; positivity) using 1
    field_simp
    ring
  have h₂ : HasDerivAt (fun z : ℝ => -(m / (2 * z ^ 2))) (m / R x ^ 3) (R x) := by
    convert ((hasDerivAt_const (R x) m).div (((hasDerivAt_id' (R x)).pow 2).const_mul 2)
      (by change (2 : ℝ) * R x ^ 2 ≠ 0; positivity)).neg using 1
    norm_num
    field_simp
  have ht := J.chain h h₁ h₂
  simp only [abs_neg, abs_of_pos (show 0 < m / (2 * R x ^ 2) by positivity)] at ht
  convert ht using 1 <;> field_simp
  ring

/-- Slope and drift of the penalty composed with a unit-slope distance test. -/
theorem radial {r : X → ℝ} {x : X} {b L : ℝ}
    (hb : 0 < b) (hx : 0 < r x) (h : J.has x r 1 L) :
    J.has x (fun y => penalty b (r y)) (r x / (r x + b))
      (b / (r x + b) ^ 2 + r x / (r x + b) * L) := by
  have h₁ : ∀ᶠ z in 𝓝 (r x), HasDerivAt (penalty b) (z / (z + b)) z := by
    filter_upwards [lt_mem_nhds hx] with z hz
    unfold penalty
    convert (hasDerivAt_id' z).sub
      (((((hasDerivAt_id' z).div_const b).const_add 1).log
        (by change 1 + z / b ≠ 0; positivity)).const_mul b) using 1
    field_simp
    ring
  have h₂ : HasDerivAt (fun z : ℝ => z / (z + b))
      (b / (r x + b) ^ 2) (r x) := by
    convert (hasDerivAt_id' (r x)).div ((hasDerivAt_id' (r x)).add_const b)
      (by change r x + b ≠ 0; positivity) using 1
    ring
  have ht := J.chain h h₁ h₂
  rw [abs_of_pos (by positivity : 0 < r x / (r x + b)), mul_one, one_pow, mul_one,
    add_comm (_ * L)] at ht
  exact ht

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pointwise data. No continuous choice of frame is assumed. In a steady soliton
A is Ric/R, T is the metric with the gradient terms removed, Y is grad R and
U is minus grad f. The two pairings encode the trace and radial identities. -/
def SteadyData (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : Drift X)
    (R : X → ℝ) (n k : ℝ) : Prop :=
  ∀ x, ∃ (A G T : E) (Y U : V),
    J.has x R ‖Y‖ (-2 * R x ^ 2 * ‖A‖ ^ 2) ∧
    R x + ‖U‖ ^ 2 = 1 ∧ ‖G‖ ^ 2 = n ∧ ⟪A, G⟫ = 1 ∧
    ‖T‖ ^ 2 = n - k + k * R x ^ 2 ∧
    2 * R x * ⟪A, T⟫ = 2 * R x + k * ⟪Y, U⟫

/-- The reciprocal has a strict lower drift bound whenever its slope is below one. -/
theorem reciprocal_margin {R : X → ℝ} {n k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 2) (hn : 2 * k ≤ n) (hR : ∀ x, 0 < R x)
    (data : SteadyData E V J R n k) (x : X) :
    ∃ t L, J.has x (fun y => (n - k) / (2 * R y)) t L ∧
      (t < 1 → t + n / (n + 4 * k) * (1 - t) < L) := by
  obtain ⟨A, G, T, Y, U, h, hu, hG, ha, hT, hpair⟩ := data x
  have hm : 0 < n - k := by linarith
  have hx := hR x
  refine ⟨_, _, reciprocal hm hx h, fun ht => ?_⟩
  let c := (n - k) / (2 * R x ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hp : (n - k) * ⟪A, T⟫ = (n - k) - k * R x * (-c * ⟪Y, U⟫) := by
    unfold c
    field_simp
    linear_combination hpair
  have hd : 2 * (-c * ⟪Y, U⟫) + R x ≤
      ((n - k) * ‖Y‖ / (2 * R x ^ 2)) ^ 2 + 1 := by
    have hs := sq_nonneg ‖c • Y + U‖
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc, real_inner_smul_left] at hs
    rw [show (n - k) * ‖Y‖ / (2 * R x ^ 2) = c * ‖Y‖ by unfold c; ring]
    linarith
  have hbound := trace_bounds hk hk' hm (by ring : n = n - k + k) hx hG ha hT hp hd rfl
  exact margin hk hn ht (cancel (by positivity) ht hbound.1 hbound.2)

/-- Away from radius zero the support is for the distance itself. At radius
zero only the drift and slope of the composite with the penalty are required. -/
def DistanceData (J : Drift X) (d : X → ℝ) (n b : ℝ) : Prop :=
  ∀ x, (d x = 0 → J.has x (fun y => penalty b (d y)) 0 (n / b)) ∧
    (0 < d x → ∃ (r : X → ℝ) (L : ℝ), r x = d x ∧ (∀ᶠ y in 𝓝 x, d y ≤ r y) ∧
      J.has x r 1 L ∧ L ≤ 1 + (n - 1) / d x)

/-- Compose an upper distance support with the increasing penalty,
including a separate calculation at radius zero. -/
theorem penalty_support {d : X → ℝ} {n b : ℝ} (hb : 0 < b)
    (hd : ∀ x, 0 ≤ d x) (hs : DistanceData J d n b) (x : X) :
    ∃ (φ : X → ℝ) (t K : ℝ), φ x = penalty b (d x) ∧
      (∀ᶠ y in 𝓝 x, penalty b (d y) ≤ φ y) ∧
      J.has x φ t K ∧ t < 1 ∧ K ≤ t + n / b * (1 - t) := by
  rcases (hd x).eq_or_lt with hz | hp
  · exact ⟨_, 0, n / b, rfl, Filter.Eventually.of_forall (fun _ => le_rfl),
      (hs x).1 hz.symm, zero_lt_one, by simp⟩
  obtain ⟨r, L, h, hu, hj, hl⟩ := (hs x).2 hp
  have hx : 0 < r x := h.symm ▸ hp
  refine ⟨_, _, _, congrArg (penalty b) h, ?_, radial hb hx hj,
    (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  · filter_upwards [hu] with y hy
    have hy' := hd y
    unfold penalty
    have ha : 0 < 1 + d y / b := by positivity
    have hc : 0 < 1 + r y / b := by
      have : 0 ≤ r y := hy'.trans hy
      positivity
    have he := Real.log_le_sub_one_of_pos (div_pos hc ha)
    rw [Real.log_div hc.ne' ha.ne'] at he
    have hratio : (1 + r y / b) / (1 + d y / b) - 1 ≤ (r y - d y) / b := by
      field_simp
      nlinarith
    have hh := (le_div_iff₀ hb).mp (he.trans hratio)
    linarith
  · rw [h]
    apply le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ d x / (d x + b))) _)
    field_simp
    nlinarith

/-- Use the upper support on the subtracted side at a putative maximum. -/
theorem no_maximum {R d : X → ℝ} {n k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 2) (hn : 2 * k ≤ n)
    (hR : ∀ x, 0 < R x) (hd : ∀ x, 0 ≤ d x)
    (data : SteadyData E V J R n k) (hs : DistanceData J d n (n + 4 * k))
    (x : X) :
    ¬ IsLocalMax (fun y => (n - k) / (2 * R y) - penalty (n + 4 * k) (d y)) x := by
  intro h
  have hb : 0 < n + 4 * k := by linarith
  obtain ⟨φ, t, K, he, hu, hj, ht, hK⟩ := penalty_support hb hd hs x
  obtain ⟨s, L, hL, hl⟩ := reciprocal_margin hk hk' hn hR data x
  have hφ : IsLocalMax (fun y => (n - k) / (2 * R y) - φ y) x := by
    filter_upwards [hu, h] with y hy hmax
    rw [he]
    exact le_trans (sub_le_sub_left hy _) hmax
  obtain ⟨rfl, hle⟩ := J.maximum hL hj hφ
  exact (hl ht).not_ge (hle.trans hK)

/-- A minimum of the scalar on the outer sphere gains strictly against
every inner point after subtracting the logarithmic penalty. -/
theorem sphere_comparison {R d : X → ℝ} {n k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 2) (hn : 2 * k ≤ n)
    (hR : ∀ x, 0 < R x) (hd : ∀ x, 0 ≤ d x)
    (data : SteadyData E V J R n k) (hs : DistanceData J d n (n + 4 * k))
    (cR : Continuous R) (cd : Continuous d)
    (proper : ∀ r : ℝ, IsCompact {x | d x ≤ r})
    {o : X} (ho : d o = 0) {r : ℝ} (hr : 0 < r) :
    ∃ y, d y = r ∧ IsMinOn R {x | d x = r} y ∧
      ∀ x, d x < r →
        (n - k) / (2 * R x) - penalty (n + 4 * k) (d x) <
        (n - k) / (2 * R y) - penalty (n + 4 * k) r := by
  have hm : 0 < n - k := by linarith
  have hb : 0 < n + 4 * k := by linarith
  have cp := (continuousOn_penalty hb).comp_continuous cd (fun x => hd x)
  have cu : Continuous (fun y => (n - k) / (2 * R y)) :=
    continuous_const.div (continuous_const.mul cR)
      (fun y => mul_ne_zero (by norm_num) (hR y).ne')
  obtain ⟨y, hy, hmax, hlt⟩ := sphere_gain (cu.sub cp) cd proper
    (no_maximum hk hk' hn hR hd data hs) ho hr
  refine ⟨y, hy, ?_, fun x hx => ?_⟩
  · intro x hx
    change d x = r at hx
    have hxy := hmax (show d x ≤ r from hx.le)
    change (n - k) / (2 * R x) - penalty (n + 4 * k) (d x) ≤
      (n - k) / (2 * R y) - penalty (n + 4 * k) (d y) at hxy
    rw [hx, hy, sub_le_sub_iff_right] at hxy
    have hy' := hR y
    have hx' := hR x
    field_simp at hxy
    exact hxy
  · simpa only [Pi.sub_apply, Function.comp_apply, hy] using hlt x hx

/-- Scalar infimum on a distance level. Below we use it only on nonempty
spheres on which the infimum is attained. -/
def least (R d : X → ℝ) (r : ℝ) : ℝ := sInf (R '' {x | d x = r})

omit [TopologicalSpace X] in
private theorem least_eq {R d : X → ℝ} {r : ℝ} {y : X}
    (hy : d y = r) (hm : IsMinOn R {x | d x = r} y) :
    least R d r = R y := by
  have hl : IsLeast (R '' {x | d x = r}) (R y) :=
    ⟨⟨y, hy, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hm hx⟩
  exact hl.csInf_eq

/-- Strict increase of the adjusted reciprocal of the spherical minimum. -/
theorem strictMono_adjusted {R d : X → ℝ} {n k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 2) (hn : 2 * k ≤ n)
    (hR : ∀ x, 0 < R x) (hd : ∀ x, 0 ≤ d x)
    (data : SteadyData E V J R n k) (hs : DistanceData J d n (n + 4 * k))
    (cR : Continuous R) (cd : Continuous d)
    (proper : ∀ r : ℝ, IsCompact {x | d x ≤ r})
    {o : X} (ho : d o = 0) :
    StrictMonoOn (fun r => (n - k) / (2 * least R d r) - penalty (n + 4 * k) r)
      (Set.Ici 0) := by
  intro a ha b _ hab
  have h₁ : 0 ≤ a := ha
  obtain ⟨y, hy, hmy, gain⟩ :=
    sphere_comparison hk hk' hn hR hd data hs cR cd proper ho (h₁.trans_lt hab)
  have hc : IsCompact {x | d x = a} :=
    (proper a).of_isClosed_subset (isClosed_eq cd continuous_const)
      (fun x hx => (show d x = a from hx).le)
  have he : {x | d x = a}.Nonempty := by
    rcases h₁.eq_or_lt with rfl | h
    · exact ⟨o, ho⟩
    · obtain ⟨x, hx, _⟩ := sphere_comparison hk hk' hn hR hd data hs cR cd proper ho h
      exact ⟨x, hx⟩
  obtain ⟨x, hx, hmx⟩ := hc.exists_isMinOn he cR.continuousOn
  change d x = a at hx
  have h := gain x (hx.trans_lt hab)
  rw [hx] at h
  simpa only [least_eq hx hmx, least_eq hy hmy] using h

/-- Finite-radius bound, with the initial reciprocal retained. -/
theorem scalar_bound {R d : X → ℝ} {n k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 2) (hn : 2 * k ≤ n)
    (hR : ∀ x, 0 < R x) (hd : ∀ x, 0 ≤ d x)
    (data : SteadyData E V J R n k) (hs : DistanceData J d n (n + 4 * k))
    (cR : Continuous R) (cd : Continuous d)
    (proper : ∀ r : ℝ, IsCompact {x | d x ≤ r})
    {o : X} (ho : d o = 0) {r : ℝ} (hr : 0 < r) :
    least R d r < (n - k) / ((n - k) / R o + 2 * penalty (n + 4 * k) r) := by
  obtain ⟨y, hy, hm, gain⟩ :=
    sphere_comparison hk hk' hn hR hd data hs cR cd proper ho hr
  have h := gain o (ho.trans_lt hr)
  have hb : 0 < n + 4 * k := by linarith
  have hp : 0 ≤ penalty (n + 4 * k) r := by
    have he := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r / (n + 4 * k))
    rw [add_sub_cancel_left] at he
    unfold penalty
    linarith [(le_div_iff₀ hb).mp he]
  have hk₀ : 0 < n - k := by linarith
  have ho' := hR o
  have hy' := hR y
  rw [ho, show penalty (n + 4 * k) 0 = 0 by simp [penalty], sub_zero] at h
  rw [least_eq hy hm, lt_div_iff₀ (by positivity)]
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)] at h
  field_simp at h ⊢
  linarith

open Filter

/-- The radial penalty has asymptotic slope one. -/
theorem penalty_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun r : ℝ => penalty b r / r) atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => 1 + r / b) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_div_const hb)
  have hl : Tendsto (fun r : ℝ => Real.log (1 + r / b) / (1 + r / b)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hd : Tendsto (fun r : ℝ => 1 / r + 1 / b) atTop (𝓝 (0 + 1 / b)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have h := (hl.mul hd).const_mul b
  have h' : Tendsto (fun r : ℝ => 1 - b * (Real.log (1 + r / b) / (1 + r / b) *
      (1 / r + 1 / b))) atTop (𝓝 1) := by
    simpa only [zero_mul, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold penalty
  field_simp

/-- The asymptotic upper bound, expressed without assuming that the rescaled
spherical minimum has a limit. -/
theorem eventual_bound {R d : X → ℝ} {n k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 2) (hn : 2 * k ≤ n)
    (hR : ∀ x, 0 < R x) (hd : ∀ x, 0 ≤ d x)
    (data : SteadyData E V J R n k) (hs : DistanceData J d n (n + 4 * k))
    (cR : Continuous R) (cd : Continuous d)
    (proper : ∀ r : ℝ, IsCompact {x | d x ≤ r}) {o : X} (ho : d o = 0)
    {a : ℝ} (ha : (n - k) / 2 < a) :
    ∀ᶠ r in atTop, r * least R d r < a := by
  have hb : 0 < n + 4 * k := by linarith
  have h₁ : Tendsto (fun r : ℝ => ((n - k) / R o) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ := h₁.add ((penalty_limit hb).const_mul 2)
  have h₃ := (tendsto_const_nhds (x := n - k)).div h₂ (by norm_num)
  simp only [mul_one, zero_add] at h₃
  filter_upwards [h₃.eventually (gt_mem_nhds ha), eventually_gt_atTop (0 : ℝ)] with r hr h
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (scalar_bound hk hk' hn hR hd data hs cR cd proper ho h) h) ?_
  apply le_of_eq_of_le _ hr.le
  simp only [Pi.div_apply]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_div_eq_mul_div]
  ring

end RicciFlow.Geometry.SphereMinimum
