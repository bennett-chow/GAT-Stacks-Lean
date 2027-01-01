import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linter.Lint

/-!
# The Gauss map and strict support on a compact surface

The geometric data consist of local invertibility of the normal map
and tests of linear height along the two tangent axes. No global
injectivity or supporting-plane inequality is assumed.
-/

noncomputable section

open DifferentialGeometry.Topology Filter Set Metric
open scoped RealInnerProductSpace Topology

namespace ConvexSurface

/-- The Euclidean ambient three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

section Cover
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {N : M → SphereTwo}

theorem normal_bijective (h : IsLocalHomeomorph N) : Function.Bijective N := by
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let : LocallyPathConnectedSpace SphereTwo :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) SphereTwo
  have cov : IsCoveringMap N := isLocalHomeomorph_iff_isCoveringMap.mp h
  obtain ⟨p⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨s, ⟨hp, hs⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id SphereTwo) (N p) p rfl
  have right : Function.RightInverse s N := fun n => congrFun hs n
  have eq : s ∘ N = id :=
    cov.eq_of_comp_eq (s.continuous.comp cov.continuous) continuous_id
      (funext fun q => right (N q)) p hp
  have left : Function.LeftInverse s N := fun q => congrFun eq q
  exact ⟨left.injective, right.surjective⟩

end Cover

/-- Height measured in the unit direction n. -/
def height {M : Type*} (X : M → Space) (n : SphereTwo) (p : M) : ℝ :=
  ⟪X p, (n : Space)⟫

/-- Two orthonormal tangent directions at p. Only the height component
of each test curve is needed. The last identity uses the normal acceleration
of the first geodesic, with positive normal curvature k. -/
structure Tests {M : Type*} (X : M → Space) (N : M → SphereTwo) (p : M) (n : SphereTwo) where
  /-- Geodesic test in the first tangent direction at p. -/
  u : ℝ → M
  /-- Geodesic test in the second tangent direction at p. -/
  v : ℝ → M
  u0 : u 0 = p
  v0 : v 0 = p
  cont : ContinuousAt (height X n ∘ u) 0
  unit : (deriv (height X n ∘ u) 0) ^ 2 + (deriv (height X n ∘ v) 0) ^ 2 +
    ⟪(N p : Space), (n : Space)⟫ ^ 2 = 1
  /-- Normal curvature in the first direction. -/
  k : ℝ
  positive : 0 < k
  acceleration : deriv (deriv (height X n ∘ u)) 0 = -k * ⟪(N p : Space), (n : Space)⟫

theorem local_second {a : ℝ → ℝ} (m : IsLocalMax a 0) (h : ContinuousAt a 0) :
    deriv (deriv a) 0 ≤ 0 := by
  by_contra! hp
  have l := isLocalMin_of_deriv_deriv_pos hp m.deriv_eq_zero h
  have flat : a =ᶠ[𝓝 0] fun _ => a 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, a t ≤ a 0 from m,
      show ∀ᶠ t in 𝓝 0, a 0 ≤ a t from l] with t hi lo
    exact le_antisymm hi lo
  rw [flat.deriv.deriv_eq] at hp
  simp at hp

theorem normals_equal (a b : SphereTwo) (he : ⟪(a : Space), (b : Space)⟫ = 1) : a = b := by
  have ha : ‖(a : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  have hb : ‖(b : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp b.property
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have e := norm_sub_sq_real (a : Space) (b : Space)
  rw [ha, hb, he] at e
  nlinarith

variable {M : Type*} {X : M → Space} {N : M → SphereTwo} {p : M} {n : SphereTwo}

theorem normal_at_top (d : Tests X N p n) (top : ∀ q, height X n q ≤ height X n p) :
    N p = n := by
  have peak (u : ℝ → M) (e : u 0 = p) : IsLocalMax (height X n ∘ u) 0 := by
    show ∀ᶠ t in 𝓝 0, height X n (u t) ≤ height X n (u 0)
    rw [e]
    exact Eventually.of_forall fun t => top (u t)
  have z := d.unit
  rw [(peak d.u d.u0).deriv_eq_zero, (peak d.v d.v0).deriv_eq_zero] at z
  have h := local_second (peak d.u d.u0) d.cont
  rw [d.acceleration, neg_mul, neg_nonpos] at h
  have he := nonneg_of_mul_nonneg_right h d.positive
  apply normals_equal
  nlinarith

section Global
variable [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem strict_support (hX : Continuous X) (hN : IsLocalHomeomorph N)
    (tests : ∀ p n, Tests X N p n) (p q : M) (hq : q ≠ p) :
    height X (N p) q < height X (N p) p := by
  have hc : Continuous (height X (N p)) :=
    hX.inner continuous_const
  obtain ⟨m, _, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have top : ∀ z, height X (N p) z ≤ height X (N p) m := fun z => h (mem_univ z)
  have inj := (normal_bijective hN).1
  obtain rfl : m = p := inj (normal_at_top (tests _ _) top)
  exact lt_of_not_ge fun e => hq (inj (normal_at_top (tests q _) fun z => (top z).trans e))

theorem embedded (hX : Continuous X) (hN : IsLocalHomeomorph N)
    (tests : ∀ p n, Tests X N p n) : Topology.IsClosedEmbedding X := by
  apply hX.isClosedEmbedding
  intro p q eq
  by_contra ne
  have h := strict_support hX hN tests q p ne
  unfold height at h
  rw [eq] at h
  exact (lt_irrefl _ h)

theorem center_positive (hX : Continuous X) (hN : IsLocalHomeomorph N)
    (tests : ∀ p n, Tests X N p n) (a b : M) (hab : a ≠ b) (p : M) :
    0 < ⟪X p - (2 : ℝ)⁻¹ • (X a + X b), (N p : Space)⟫ := by
  have le (q : M) : height X (N p) q ≤ height X (N p) p := by
    rcases eq_or_ne q p with e | e
    · exact le_of_eq (congrArg _ e)
    exact (strict_support hX hN tests p q e).le
  rw [inner_sub_left, real_inner_smul_left, inner_add_left]
  change 0 < height X (N p) p - (2 : ℝ)⁻¹ * (height X (N p) a + height X (N p) b)
  rcases eq_or_ne a p with e | e
  · have ne : b ≠ p := fun he => hab (e.trans he.symm)
    linarith [le a, strict_support hX hN tests p b ne]
  linarith [le b, strict_support hX hN tests p a e]

theorem uniform_support (hX : Continuous X) (hN : IsLocalHomeomorph N)
    (tests : ∀ p n, Tests X N p n) (a b : M) (hab : a ≠ b) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, r ≤ ⟪X p - (2 : ℝ)⁻¹ • (X a + X b), (N p : Space)⟫ := by
  let c := (2 : ℝ)⁻¹ • (X a + X b)
  let s := fun p => ⟪X p - c, (N p : Space)⟫
  have hs : Continuous s :=
    (hX.sub continuous_const).inner (continuous_subtype_val.comp hN.continuous)
  obtain ⟨p, _, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty hs.continuousOn
  exact ⟨s p, center_positive hX hN tests a b hab p, fun q => h (mem_univ q)⟩

end Global

/-- Intersection of the closed half-spaces through X p with normals N p. -/
def body (X : M → Space) (N : M → SphereTwo) : Set Space :=
  {z | ∀ p, ⟪z - X p, (N p : Space)⟫ ≤ 0}

theorem closed_body (X : M → Space) (N : M → SphereTwo) : IsClosed (body X N) := by
  simp only [body, ofPred_forall]
  apply isClosed_iInter
  intro p
  exact isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

theorem convex_body (X : M → Space) (N : M → SphereTwo) : Convex ℝ (body X N) := by
  intro z hz w hw a b ha hb hab p
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h₁ := hz p
  have h₂ := hw p
  rw [inner_sub_left] at h₁ h₂
  have e := congrArg (fun t : ℝ => t * ⟪X p, (N p : Space)⟫) hab
  linarith [mul_nonpos_of_nonneg_of_nonpos ha h₁, mul_nonpos_of_nonneg_of_nonpos hb h₂]

theorem support_ball (X : M → Space) (N : M → SphereTwo) (c : Space) (r : ℝ)
    (h : ∀ p, r ≤ ⟪X p - c, (N p : Space)⟫) : closedBall c r ⊆ body X N := by
  intro z hz p
  have hn : ‖(N p : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (N p).property
  have bound := real_inner_le_norm (z - c) (N p : Space)
  have hl : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
  rw [hn, mul_one, inner_sub_left] at bound
  have hp := h p
  rw [inner_sub_left] at hp ⊢
  linarith

/-- Lift each tangent velocity of the unit sphere through the local normal map.
The derivative of the position is perpendicular to the normal. -/
def CanLift (X : M → Space) (N : M → SphereTwo) : Prop :=
  ∀ p (w : Space), ⟪w, (N p : Space)⟫ = 0 →
    ∃ (u : ℝ → M) (v : Space), u 0 = p ∧ ⟪v, (N p : Space)⟫ = 0 ∧
      HasDerivAt (X ∘ u) v 0 ∧ HasDerivAt (fun t => (N (u t) : Space)) w 0

theorem only_contact (lift : CanLift X N) {z : Space} (hz : z ∈ body X N)
    (touch : ⟪z - X p, (N p : Space)⟫ = 0) : z = X p := by
  obtain ⟨u, v, start, tang, dx, dn⟩ := lift p (z - X p) touch
  let b : ℝ → ℝ := fun t => ⟪z - X (u t), (N (u t) : Space)⟫
  have top : IsLocalMax b 0 := by
    have e : b 0 = 0 := by simpa only [b, start] using touch
    show ∀ᶠ t in 𝓝 0, b t ≤ b 0
    rw [e]
    exact Eventually.of_forall fun t => hz (u t)
  have eq := ((dx.const_sub z).inner ℝ dn).deriv.symm.trans top.deriv_eq_zero
  simp only [Function.comp_apply, start, inner_neg_left, tang, neg_zero, add_zero] at eq
  exact sub_eq_zero.mp (inner_self_eq_zero.mp eq)

theorem boundary_has_contact [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    (hX : Continuous X) (hN : Continuous N) {z : Space} (hz : z ∈ frontier (body X N)) :
    ∃ p, ⟪z - X p, (N p : Space)⟫ = 0 := by
  have hb : z ∈ body X N := (closed_body X N).frontier_subset hz
  let f := fun q => ⟪X q - z, (N q : Space)⟫
  have hc : Continuous f :=
    (hX.sub continuous_const).inner (continuous_subtype_val.comp hN)
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  refine ⟨q, le_antisymm (hb q) ?_⟩
  by_contra! neg
  have hp : 0 < f q := by
    unfold f
    rw [← neg_sub z, inner_neg_left]
    exact neg_pos.mpr neg
  have sub := support_ball X N z (f q) (fun r => hq (mem_univ r))
  exact hz.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (closedBall_mem_nhds z hp) sub))

theorem contact_on_boundary {z : Space} (hz : z ∈ body X N)
    (touch : ⟪z - X p, (N p : Space)⟫ = 0) : z ∈ frontier (body X N) := by
  refine ⟨subset_closure hz, ?_⟩
  intro hint
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hn : ‖(N p : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (N p).property
  have mem : z + (r / 2) • (N p : Space) ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    linarith
  have h := sub mem p
  rw [add_sub_right_comm, inner_add_left, touch, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn] at h
  linarith

section Image
variable [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem image_boundary (hX : Continuous X) (hN : IsLocalHomeomorph N)
    (tests : ∀ p n, Tests X N p n) (lift : CanLift X N) :
    range X = frontier (body X N) := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine contact_on_boundary (p := p) ?_ (by simp)
    intro q
    rcases eq_or_ne p q with e | e
    · simp [e]
    rw [inner_sub_left, sub_nonpos]
    exact (strict_support hX hN tests q p e).le
  · intro hz
    obtain ⟨p, h⟩ := boundary_has_contact hX hN.continuous hz
    exact ⟨p, (only_contact lift ((closed_body X N).frontier_subset hz) h).symm⟩

theorem compact_body (hX : Continuous X) (hN : IsLocalHomeomorph N) :
    IsCompact (body X N) := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hX.norm.continuousOn
  refine (isCompact_closedBall (0 : Space) ‖X p‖).of_isClosed_subset (closed_body X N) ?_
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  by_cases h : z = 0
  · simp [h]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr h
  have hn : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹), inv_mul_cancel₀ hpos.ne']
  let n : SphereTwo := ⟨_, mem_sphere_zero_iff_norm.mpr hn⟩
  obtain ⟨q, hq⟩ := (normal_bijective hN).2 n
  have bound := hz q
  rw [inner_sub_left, sub_nonpos, hq] at bound
  have unit : ‖(n : Space)‖ = 1 := hn
  have eq : ⟪z, (n : Space)⟫ = ‖z‖ := by
    change ⟪z, ‖z‖⁻¹ • z⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [eq] at bound
  refine bound.trans ((real_inner_le_norm (X q) (n : Space)).trans ?_)
  rw [unit, mul_one]
  exact hp (mem_univ q)

end Image

end ConvexSurface
