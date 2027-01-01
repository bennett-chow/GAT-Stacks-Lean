module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Sequences
public import DifferentialGeometry.Analysis.ODE.GeodesicLimits.DerivativeLimit
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import DifferentialGeometry.Analysis.ODE.IntegralCurveNaturality
public import DifferentialGeometry.Analysis.ODE.Flow.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Order.Filter.AtTopBot.Group
public import DifferentialGeometry.Topology.FirstExit

/-!
# The ODE of the three-dimensional Bryant steady soliton

This file formalizes the two-dimensional ODE system used in the construction of the
three-dimensional Bryant steady gradient Ricci soliton.  Write the rotationally symmetric
metric on `R^3` as `dr^2 + w(r)^2 g_{S^2}` and set

* `x = w'`,
* `y = w f' + 2 w'` (the sign convention of Chow--Lu--Ni, *Hamilton's Ricci Flow*,
  Chapter 4, Section "Bryant soliton", with `n = 3`),
* `dt = dr / w`.

Then the steady soliton equation becomes

* `dx/dt = x * (x - y) + 1`,
* `dy/dt = x * (y - 2 * x)`.

The vector field is `bryantVF`; its only equilibria are `(1, 2)` and `(-1, -2)`.  The
linearization at `(1, 2)` is `(u, v) |-> (-v, -2 u + v)`, with matrix
`![[0, -1], [-2, 1]]` in the standard basis, eigenvalues `2` and `-1`, and eigenvectors
`(1, -2)` (unstable; equivalently `(-1, 2)`) and `(1, 1)` (stable).

The Bryant region is

`R = {(x, y) | 0 < x < 1, 2 x < y, x (x - y) + 1 < 0}`.

The last inequality is equivalent, for `0 < x < 1`, to `y > x + 1/x`; it says exactly that
the radial sectional curvature `K_rad = -w''/w = -(x(x-y)+1)/w^2` is positive, while
`0 < x < 1` says that the spherical sectional curvature `K_sph = (1-x^2)/w^2` is positive.
The file proves that `R` is forward invariant for the ODE, that every forward trajectory in
`R` has `x` strictly decreasing to `0` and `y` strictly increasing to `+infty`, and that the
completeness integral `int w dt` diverges whenever `w' = x w` and `w > 0`.

The file also proves global forward existence in `R` (using the maximal-integral-curve
machinery from the DG ODE library) and the corrected no-global theorem for the opposite
branch: no globally defined forward solution can satisfy `x > 1` and `y < 2` for all
`t >= 0`.  This replaces the earlier finite-time blow-up formulation, which was false as a
statement about a globally defined curve.

The existence of the unstable trajectory itself (a trajectory defined for all real times,
lying in `R`, and asymptotic to `(1, 2)` at `-infty`) is proved unconditionally by
`bryantUnstableTrajectoryExists`.  The construction uses the forward-invariant strip
`2 + 2(1-x) <= y <= 2 + 3(1-x)` on `x >= 1/2`, a sequence of long forward trajectories ending
at `x = 1/2`, a Gronwall/Cauchy compactness limit on expanding backward intervals, a
saddle-avoidance argument for region membership, and the forward gluing at time `0`.  The
atBot limit is also available separately as `tendsto_atBot_one_two_of_mem_bryantRegion`, and
the finite local segment as `exists_local_unstable_trajectory`.

References: Chow--Lu--Ni, *Hamilton's Ricci Flow*, Chapter 4, Section "Bryant soliton";
Chow--Knopf--Lu, *The Ricci Flow: Techniques and Applications, Part I*, Chapter 1,
Section "Constructing the Bryant steady soliton".
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

/-- The state space `(x, y)` of the Bryant ODE. -/
abbrev State : Type := ℝ × ℝ

/-- The Bryant vector field, in the normalization of Chow--Lu--Ni (Chapter 4) for `n = 3`:
`dx/dt = x (x - y) + 1`, `dy/dt = x (y - 2 x)`.  The same vector field is written in
Chow--Knopf--Lu, Part I, Chapter 1 (their `n = 2`, since their manifold is `R^{n+1}`). -/
def bryantVF (p : State) : State :=
  (p.1 * (p.1 - p.2) + 1, p.1 * (p.2 - 2 * p.1))

@[simp]
theorem bryantVF_fst (p : State) : (bryantVF p).1 = p.1 * (p.1 - p.2) + 1 := rfl

@[simp]
theorem bryantVF_snd (p : State) : (bryantVF p).2 = p.1 * (p.2 - 2 * p.1) := rfl

/-- The linearization of `bryantVF` at the saddle point `(1, 2)`, as a linear map.
Its matrix in the standard basis is `![[0, -1], [-2, 1]]`. -/
def bryantJacobianLinear : State →ₗ[ℝ] State where
  toFun v := (-v.2, -2 * v.1 + v.2)
  map_add' v w := by
    ext <;> simp <;> ring_nf
  map_smul' c v := by
    ext <;> simp
    ring

/-- The same linearization as a continuous linear map. -/
def bryantJacobianCLM : State →L[ℝ] State :=
  bryantJacobianLinear.toContinuousLinearMap

@[simp]
theorem bryantJacobianCLM_apply (v : State) :
    bryantJacobianCLM v = (-v.2, -2 * v.1 + v.2) := rfl

/-- The Jacobian matrix of `bryantVF` at `(1, 2)`, in the standard basis. -/
def bryantJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; -2, 1]

@[simp]
theorem bryantJacobian_apply_zero_zero : bryantJacobian 0 0 = 0 := rfl

@[simp]
theorem bryantJacobian_apply_zero_one : bryantJacobian 0 1 = -1 := rfl

@[simp]
theorem bryantJacobian_apply_one_zero : bryantJacobian 1 0 = -2 := rfl

@[simp]
theorem bryantJacobian_apply_one_one : bryantJacobian 1 1 = 1 := rfl

/-- The columns of the Jacobian matrix give the linearization: the first basis vector maps
to `(0, -2)` and the second to `(-1, 1)`. -/
theorem bryantJacobianLinear_basis :
    bryantJacobianLinear (1, 0) = (0, -2) ∧
      bryantJacobianLinear (0, 1) = (-1, 1) := by
  constructor <;> simp [bryantJacobianLinear]

/-- The derivative of the Bryant vector field at `(1, 2)` is `bryantJacobianCLM`. -/
theorem hasFDerivAt_bryantVF_one_two :
    HasFDerivAt bryantVF bryantJacobianCLM (1, 2) := by
  rw [hasFDerivAt_iff_tendsto]
  have hrem : ∀ u v : ℝ,
      bryantVF (1 + u, 2 + v) =
        (u * u - u * v - v, v - 2 * u + u * v - 2 * u * u) := by
    intro u v
    ext <;> simp [bryantVF] <;> ring
  have hbound : ∀ p : State,
      ‖p - (1, 2)‖⁻¹ * ‖bryantVF p - bryantVF (1, 2) -
          bryantJacobianCLM (p - (1, 2))‖ ≤ 8 * ‖p - (1, 2)‖ := by
    intro p
    set u := p.1 - 1
    set v := p.2 - 2
    have hp : p = (1 + u, 2 + v) := by
      ext <;> simp [u, v]
    have hpd : p - (1, 2) = (u, v) := by
      ext <;> simp [u, v]
    have hzero : bryantVF (1, 2) = (0, 0) := by
      norm_num [bryantVF]
    rw [hpd, hp, hrem, hzero, bryantJacobianCLM_apply]
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk]
    dsimp only
    simp only [sub_zero]
    have hrem' : ((u * u - u * v - v) - (-v), (v - 2 * u + u * v - 2 * u * u) -
        (-2 * u + v)) = (u * (u - v), u * (v - 2 * u)) := by
      ext <;> ring
    rw [hrem']
    have hu : |u| ≤ ‖(u, v)‖ := by
      simp [Real.norm_eq_abs]
    have hv : |v| ≤ ‖(u, v)‖ := by
      simp [Real.norm_eq_abs]
    have hnorm : ‖(u * (u - v), u * (v - 2 * u))‖ ≤ 5 * ‖(u, v)‖ ^ 2 := by
      rw [Prod.norm_def]
      apply max_le
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |u - v| ≤ |u| + |v| := by
          calc
            |u - v| = |u + (-v)| := by ring_nf
            _ ≤ |u| + |-v| := abs_add_le _ _
            _ = |u| + |v| := by rw [abs_neg]
        have h2 : |u| + |v| ≤ 2 * ‖(u, v)‖ := by linarith
        nlinarith [abs_nonneg u]
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |v - 2 * u| ≤ |v| + 2 * |u| := by
          calc
            |v - 2 * u| = |v + (-2) * u| := by ring_nf
            _ ≤ |v| + |(-2) * u| := abs_add_le _ _
            _ = |v| + |(-2 : ℝ)| * |u| := by rw [abs_mul]
            _ = |v| + 2 * |u| := by norm_num
        have h2 : |v| + 2 * |u| ≤ 3 * ‖(u, v)‖ := by linarith
        nlinarith [abs_nonneg u, abs_nonneg v]
    calc
      ‖(u, v)‖⁻¹ * ‖(u * (u - v), u * (v - 2 * u))‖
          ≤ ‖(u, v)‖⁻¹ * (5 * ‖(u, v)‖ ^ 2) := by gcongr
      _ = 5 * ‖(u, v)‖ := by
        rcases eq_or_ne ‖(u, v)‖ 0 with h0 | h0
        · simp [h0]
        · field_simp [h0]
      _ ≤ 8 * ‖(u, v)‖ := by
        nlinarith [norm_nonneg (u, v)]
  have hsmall : Tendsto (fun p : State => 8 * ‖p - (1, 2)‖) (𝓝 (1, 2)) (𝓝 0) := by
    have hcont : Continuous (fun p : State => ‖p - (1, 2)‖) :=
      continuous_norm.comp (continuous_id.sub continuous_const)
    have h0 : Tendsto (fun p : State => ‖p - (1, 2)‖) (𝓝 (1, 2)) (𝓝 0) := by
      simpa using hcont.tendsto (1, 2)
    simpa using h0.const_mul 8
  exact squeeze_zero
    (fun p => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hbound hsmall

/-- The unstable eigenvector `(1, -2)` (equivalently `(-1, 2)`) with eigenvalue `2`. -/
theorem bryantJacobianLinear_hasEigenvector_two :
    Module.End.HasEigenvector bryantJacobianLinear 2 (1, -2) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  constructor
  · change bryantJacobianLinear (1, -2) = (2 : ℝ) • (1, -2)
    ext <;> norm_num [bryantJacobianLinear]
  · norm_num

/-- The stable eigenvector `(1, 1)` with eigenvalue `-1`. -/
theorem bryantJacobianLinear_hasEigenvector_neg_one :
    Module.End.HasEigenvector bryantJacobianLinear (-1) (1, 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  constructor
  · change bryantJacobianLinear (1, 1) = (-1 : ℝ) • (1, 1)
    ext <;> norm_num [bryantJacobianLinear]
  · norm_num

/-- The eigenvalues of the linearization at `(1, 2)` are exactly `2` and `-1`. -/
theorem bryantJacobianLinear_hasEigenvalue_iff (μ : ℝ) :
    Module.End.HasEigenvalue bryantJacobianLinear μ ↔ μ = 2 ∨ μ = -1 := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hveq : bryantJacobianLinear v = μ • v := hv.apply_eq_smul
    have h1 : v.2 = -μ * v.1 := by
      have := congrArg Prod.fst hveq
      simp [bryantJacobianLinear] at this
      linarith
    have h2 : -2 * v.1 + v.2 = μ * v.2 := by
      have := congrArg Prod.snd hveq
      simpa [bryantJacobianLinear] using this
    have hv1 : v.1 ≠ 0 := by
      intro h
      have hv2 : v.2 = 0 := by simpa [h] using h1
      exact hv.2 (Prod.ext h hv2)
    have hquad : μ * μ - μ - 2 = 0 := by
      rw [h1] at h2
      field_simp at h2
      nlinarith
    have hfac : (μ - 2) * (μ + 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · exact Module.End.hasEigenvalue_of_hasEigenvector bryantJacobianLinear_hasEigenvector_two
    · exact Module.End.hasEigenvalue_of_hasEigenvector bryantJacobianLinear_hasEigenvector_neg_one

/-- `(1, 2)` is an equilibrium. -/
@[simp]
theorem bryantVF_one_two : bryantVF (1, 2) = (0, 0) := by
  norm_num [bryantVF]

/-- `(-1, -2)` is the other equilibrium. -/
theorem bryantVF_neg_one_neg_two : bryantVF (-1, -2) = (0, 0) := by
  norm_num [bryantVF]

/-- The equilibria of the Bryant vector field are exactly `(1, 2)` and `(-1, -2)`. -/
theorem bryantVF_eq_zero_iff (p : State) :
    bryantVF p = (0, 0) ↔ p = (1, 2) ∨ p = (-1, -2) := by
  constructor
  · intro h
    have h1 : p.1 * (p.1 - p.2) + 1 = 0 := by
      simpa using congrArg Prod.fst h
    have h2 : p.1 * (p.2 - 2 * p.1) = 0 := by
      simpa using congrArg Prod.snd h
    rcases mul_eq_zero.mp h2 with hx | hy
    · rw [hx] at h1
      norm_num at h1
    · have hxy : p.2 = 2 * p.1 := by linarith
      have hx2 : p.1 ^ 2 = 1 := by
        rw [hxy] at h1
        nlinarith
      have hx : p.1 = 1 ∨ p.1 = -1 := by
        have : (p.1 - 1) * (p.1 + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hx with hx1 | hx1
      · left
        ext
        · exact hx1
        · rw [hxy, hx1]
          norm_num
      · right
        ext
        · exact hx1
        · rw [hxy, hx1]
          norm_num
  · rintro (rfl | rfl)
    · exact bryantVF_one_two
    · exact bryantVF_neg_one_neg_two

/-! ## The Bryant region and the scalar barrier lemma -/

/-- The radial curvature numerator `x (x - y) + 1`; its negativity is `K_rad > 0`. -/
def bryantKernel (p : State) : ℝ :=
  p.1 * (p.1 - p.2) + 1

@[simp]
theorem bryantKernel_apply (p : State) : bryantKernel p = p.1 * (p.1 - p.2) + 1 := rfl

theorem continuous_bryantVF : Continuous bryantVF := by
  unfold bryantVF
  fun_prop

theorem continuous_bryantKernel : Continuous bryantKernel := by
  unfold bryantKernel
  fun_prop

/-- The Bryant trapping region
`R = {(x, y) | 0 < x < 1, 2 x < y, x (x - y) + 1 < 0}`.

The inequality `x (x - y) + 1 < 0` is the positivity of the radial sectional curvature
`K_rad = -w''/w = -(x(x-y)+1)/w^2`; `0 < x < 1` is the positivity of the spherical
sectional curvature `K_sph = (1-x^2)/w^2`.  The condition `2 x < y` is redundant given the
other three (the last one gives `y > x + 1/x > 2 x` for `0 < x < 1`), but it is kept because
it is the form in which the region is drawn in Chow--Knopf--Lu, Part I, Chapter 1. -/
def bryantRegion : Set State :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 2 * p.1 < p.2 ∧ bryantKernel p < 0}

theorem bryantRegion_open : IsOpen bryantRegion := by
  have h1 : IsOpen {p : State | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : State | p.1 < 1} :=
    isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {p : State | 2 * p.1 < p.2} :=
    isOpen_lt (continuous_const.mul continuous_fst) continuous_snd
  have h4 : IsOpen {p : State | bryantKernel p < 0} :=
    isOpen_lt continuous_bryantKernel continuous_const
  rw [show bryantRegion =
      {p : State | 0 < p.1} ∩ ({p : State | p.1 < 1} ∩
        ({p : State | 2 * p.1 < p.2} ∩ {p : State | bryantKernel p < 0})) by
    ext p
    simp [bryantRegion]]
  exact h1.inter (h2.inter (h3.inter h4))

theorem bryantRegion_subset_pos {p : State} (hp : p ∈ bryantRegion) : 0 < p.1 :=
  hp.1

theorem bryantRegion_subset_lt_one {p : State} (hp : p ∈ bryantRegion) : p.1 < 1 :=
  hp.2.1

theorem bryantRegion_subset_two_mul_lt {p : State} (hp : p ∈ bryantRegion) :
    2 * p.1 < p.2 :=
  hp.2.2.1

theorem bryantRegion_subset_kernel_neg {p : State} (hp : p ∈ bryantRegion) :
    bryantKernel p < 0 :=
  hp.2.2.2

/-- A concrete point of the Bryant region, used as a non-vacuity sanity check. -/
theorem mem_bryantRegion_half_four : ((1 / 2 : ℝ), 4) ∈ bryantRegion := by
  norm_num [bryantRegion, bryantKernel]

/-- The Bryant region is nonempty; for example `(1 / 2, 4)` lies in it. -/
theorem bryantRegion_nonempty : bryantRegion.Nonempty :=
  ⟨((1 / 2 : ℝ), 4), mem_bryantRegion_half_four⟩

/-- In the Bryant region, `y > x + 1/x`; this is the equivalent form of
`x (x - y) + 1 < 0` used for the barrier argument. -/
theorem bryantRegion_gt_add_inv {p : State} (hp : p ∈ bryantRegion) :
    p.1 + 1 / p.1 < p.2 := by
  have hx : 0 < p.1 := hp.1
  have hk : p.1 * (p.1 - p.2) + 1 < 0 := hp.2.2.2
  have hxne : p.1 ≠ 0 := ne_of_gt hx
  have h : p.1 - p.2 < -(1 / p.1) := by
    have h' : -(1 / p.1) = (-1) / p.1 := by ring
    rw [h']
    rw [lt_div_iff₀ hx]
    nlinarith
  linarith

/-- In the Bryant region, `y > 2`. -/
theorem bryantRegion_gt_two {p : State} (hp : p ∈ bryantRegion) : 2 < p.2 := by
  have hx : 0 < p.1 := hp.1
  have hxne : p.1 ≠ 0 := ne_of_gt hx
  have h1 : p.1 + 1 / p.1 < p.2 := bryantRegion_gt_add_inv hp
  have h2 : 2 ≤ p.1 + 1 / p.1 := by
    have hsq : 0 ≤ (p.1 - 1) ^ 2 := sq_nonneg _
    field_simp [hxne]
    nlinarith
  linarith

/-- Constructor for the Bryant region: the first two inequalities and the kernel inequality
suffice; `2 x < y` follows. -/
theorem mem_bryantRegion_of {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hk : x * (x - y) + 1 < 0) : (x, y) ∈ bryantRegion := by
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hxy : x + 1 / x < y := by
    have h : x - y < -(1 / x) := by
      have h' : -(1 / x) = (-1) / x := by ring
      rw [h']
      rw [lt_div_iff₀ hx0]
      nlinarith
    linarith
  have h2x : 2 * x < x + 1 / x := by
    have hx2 : x ^ 2 < 1 := by nlinarith
    have hlt : x < 1 / x := by
      rw [lt_div_iff₀ hx0]
      nlinarith
    linarith
  exact ⟨hx0, hx1, by linarith, hk⟩

/-- In the Bryant region the first coordinate has strictly negative derivative. -/
theorem bryantRegion_deriv_fst_neg {p : State} (hp : p ∈ bryantRegion) :
    (bryantVF p).1 < 0 := by
  simpa using hp.2.2.2

/-- In the Bryant region the second coordinate has strictly positive derivative. -/
theorem bryantRegion_deriv_snd_pos {p : State} (hp : p ∈ bryantRegion) :
    0 < (bryantVF p).2 := by
  have hx : 0 < p.1 := hp.1
  have h2x : 2 * p.1 < p.2 := hp.2.2.1
  have hy : 0 < p.2 - 2 * p.1 := by linarith
  simpa [bryantVF] using mul_pos hx hy

/-- A scalar barrier lemma.  If a differentiable function `g` is positive at the left
endpoint and has strictly positive derivative at every zero in `[a, b]`, then it is positive
on the whole interval. -/
theorem pos_of_forall_zero_deriv_pos {g g' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hzero : ∀ t ∈ Icc a b, g t = 0 → 0 < g' t)
    (ha : 0 < g a) :
    ∀ t ∈ Icc a b, 0 < g t := by
  intro t ht
  by_contra h
  have hle : g t ≤ 0 := le_of_not_gt h
  let T : Type := Icc a b
  let S : Set T := {s | g s ≤ 0}
  have hcont : ContinuousOn g (Icc a b) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  have hSclosed : IsClosed S := isClosed_le hcont.domRestrict continuous_const
  have hSne : S.Nonempty := ⟨⟨t, ht⟩, hle⟩
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨τ, hτS, hτmin⟩ :=
    hSclosed.isCompact.exists_isMinOn hSne continuous_subtype_val.continuousOn
  have hτT : (τ : ℝ) ∈ Icc a b := τ.2
  have hgτle : g τ ≤ 0 := hτS
  have hτpos : a < (τ : ℝ) := by
    by_contra hle'
    have hτa : (τ : ℝ) = a := le_antisymm (not_lt.mp hle') τ.2.1
    have : g a ≤ 0 := by simpa [hτa] using hgτle
    linarith
  have hbefore : ∀ s ∈ Ioo a (τ : ℝ), 0 < g s := by
    intro s hs
    by_contra hgs
    have hsT : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans τ.2.2⟩
    have hsS : (⟨s, hsT⟩ : T) ∈ S := le_of_not_gt hgs
    have hτle : (τ : ℝ) ≤ s := hτmin hsS
    exact (not_le_of_gt hs.2) hτle
  have hgτ : g τ = 0 := by
    rcases lt_or_eq_of_le hgτle with hlt | heq
    · exfalso
      obtain ⟨s, hs⟩ := exists_between hτpos
      have hsT : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans τ.2.2⟩
      have hgs : 0 < g s := hbefore s ⟨hs.1, hs.2⟩
      have hcont' : ContinuousOn g (Icc s τ) :=
        hcont.mono (fun x hx => ⟨hs.1.le.trans hx.1, hx.2.trans τ.2.2⟩)
      have hivt := intermediate_value_Icc' hs.2.le hcont'
      have h0mem : (0 : ℝ) ∈ Icc (g τ) (g s) := ⟨le_of_lt hlt, le_of_lt hgs⟩
      obtain ⟨c, hcI, hc0⟩ := hivt h0mem
      have hc_lt : c < (τ : ℝ) := by
        rcases lt_or_eq_of_le hcI.2 with h' | h'
        · exact h'
        · subst h'
          linarith
      have hc_gt : s < c := by
        rcases lt_or_eq_of_le hcI.1 with h' | h'
        · exact h'
        · subst h'
          linarith
      have hcpos : 0 < g c := hbefore c ⟨by linarith [hs.1, hc_gt], hc_lt⟩
      rw [hc0] at hcpos
      exact (lt_irrefl (0 : ℝ)) hcpos
    · exact heq
  have hg'pos : 0 < g' τ := hzero τ hτT hgτ
  have hslope : Tendsto (slope g τ) (𝓝[<] (τ : ℝ)) (𝓝 (g' τ)) :=
    (hderiv τ hτT).tendsto_slope.mono_left (nhdsLT_le_nhdsNE (τ : ℝ))
  have hev : ∀ᶠ s in 𝓝[<] (τ : ℝ), 0 < slope g τ s :=
    hslope.eventually (Ioi_mem_nhds hg'pos)
  have hnear : ∀ᶠ s in 𝓝[<] (τ : ℝ), s ∈ Ioo a (τ : ℝ) := Ioo_mem_nhdsLT hτpos
  obtain ⟨s, hspos, hsIoo⟩ := (hev.and hnear).exists
  have hsgt : a < s := hsIoo.1
  have hslt : s < (τ : ℝ) := hsIoo.2
  have hgs : g s < 0 := by
    have hden : s - (τ : ℝ) < 0 := by linarith
    have hmul : slope g τ s * (s - τ) = g s - g τ := by
      rw [slope]
      simp only [smul_eq_mul, vsub_eq_sub]
      field_simp [ne_of_lt hden]
    rw [hgτ, sub_zero] at hmul
    nlinarith [hspos, hden]
  have hbefore_s : 0 < g s := hbefore s ⟨hsgt, hslt⟩
  linarith

/-! ## Coordinate derivatives along a Bryant trajectory -/

/-- The first coordinate of an integral curve of `bryantVF` has derivative
`x (x - y) + 1`. -/
theorem hasDerivAt_fst_of_isIntegralCurve {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF)) (t : ℝ) :
    HasDerivAt (fun s => (γ s).1) ((γ t).1 * ((γ t).1 - (γ t).2) + 1) t := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)
  convert h using 1
  · ext s; rfl
  · simp [bryantVF]

/-- The second coordinate of an integral curve of `bryantVF` has derivative
`x (y - 2 x)`. -/
theorem hasDerivAt_snd_of_isIntegralCurve {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF)) (t : ℝ) :
    HasDerivAt (fun s => (γ s).2) ((γ t).1 * ((γ t).2 - 2 * (γ t).1)) t := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)
  convert h using 1
  · ext s; rfl
  · simp [bryantVF]

/-- The derivative of the kernel `x (x - y) + 1` along an integral curve. -/
theorem hasDerivAt_bryantKernel_comp {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF)) (t : ℝ) :
    HasDerivAt (fun s => bryantKernel (γ s))
      (((γ t).1 * ((γ t).1 - (γ t).2) + 1) * ((γ t).1 - (γ t).2) +
        (γ t).1 * (((γ t).1 * ((γ t).1 - (γ t).2) + 1) -
          ((γ t).1 * ((γ t).2 - 2 * (γ t).1)))) t := by
  have hx := hasDerivAt_fst_of_isIntegralCurve hγ t
  have hy := hasDerivAt_snd_of_isIntegralCurve hγ t
  have h1 : HasDerivAt (fun s => (γ s).1 * ((γ s).1 - (γ s).2))
      (((γ t).1 * ((γ t).1 - (γ t).2) + 1) * ((γ t).1 - (γ t).2) +
        (γ t).1 * (((γ t).1 * ((γ t).1 - (γ t).2) + 1) -
          ((γ t).1 * ((γ t).2 - 2 * (γ t).1)))) t := by
    have h := hx.mul (hx.sub hy)
    convert h using 1
  have h2 := h1.add_const 1
  convert h2 using 1
  ext s
  simp [bryantKernel]

/-- Local first-coordinate derivative, from the ODE at a single time. -/
theorem hasDerivAt_fst_at {γ : ℝ → State} {t : ℝ}
    (h : HasDerivAt γ (bryantVF (γ t)) t) :
    HasDerivAt (fun s => (γ s).1) ((γ t).1 * ((γ t).1 - (γ t).2) + 1) t := by
  have h' := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  convert h' using 1
  · ext s; rfl
  · simp [bryantVF]

/-- Local second-coordinate derivative, from the ODE at a single time. -/
theorem hasDerivAt_snd_at {γ : ℝ → State} {t : ℝ}
    (h : HasDerivAt γ (bryantVF (γ t)) t) :
    HasDerivAt (fun s => (γ s).2) ((γ t).1 * ((γ t).2 - 2 * (γ t).1)) t := by
  have h' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  convert h' using 1
  · ext s; rfl
  · simp [bryantVF]

/-- Local derivative of the kernel along a curve satisfying the ODE at one time. -/
theorem hasDerivAt_kernel_at {γ : ℝ → State} {t : ℝ}
    (h : HasDerivAt γ (bryantVF (γ t)) t) :
    HasDerivAt (fun s => bryantKernel (γ s))
      (((γ t).1 * ((γ t).1 - (γ t).2) + 1) * ((γ t).1 - (γ t).2) +
        (γ t).1 * (((γ t).1 * ((γ t).1 - (γ t).2) + 1) -
          ((γ t).1 * ((γ t).2 - 2 * (γ t).1)))) t := by
  have hx := hasDerivAt_fst_at h
  have hy := hasDerivAt_snd_at h
  have h1 : HasDerivAt (fun s => (γ s).1 * ((γ s).1 - (γ s).2))
      (((γ t).1 * ((γ t).1 - (γ t).2) + 1) * ((γ t).1 - (γ t).2) +
        (γ t).1 * (((γ t).1 * ((γ t).1 - (γ t).2) + 1) -
          ((γ t).1 * ((γ t).2 - 2 * (γ t).1)))) t := by
    have h' := hx.mul (hx.sub hy)
    convert h' using 1
  have h2 := h1.add_const 1
  convert h2 using 1
  ext s
  simp [bryantKernel]

/-- Local version of the first-coordinate derivative on a closed interval. -/
theorem hasDerivAt_fst_on {γ : ℝ → State} {t₀ T s : ℝ}
    (hγ : ∀ t ∈ Icc t₀ T, HasDerivAt γ (bryantVF (γ t)) t)
    (hs : s ∈ Icc t₀ T) :
    HasDerivAt (fun t => (γ t).1) ((γ s).1 * ((γ s).1 - (γ s).2) + 1) s :=
  hasDerivAt_fst_at (hγ s hs)

/-- Local version of the second-coordinate derivative on a closed interval. -/
theorem hasDerivAt_snd_on {γ : ℝ → State} {t₀ T s : ℝ}
    (hγ : ∀ t ∈ Icc t₀ T, HasDerivAt γ (bryantVF (γ t)) t)
    (hs : s ∈ Icc t₀ T) :
    HasDerivAt (fun t => (γ t).2) ((γ s).1 * ((γ s).2 - 2 * (γ s).1)) s :=
  hasDerivAt_snd_at (hγ s hs)

/-- Local version of the kernel derivative on a closed interval. -/
theorem hasDerivAt_kernel_on {γ : ℝ → State} {t₀ T s : ℝ}
    (hγ : ∀ t ∈ Icc t₀ T, HasDerivAt γ (bryantVF (γ t)) t)
    (hs : s ∈ Icc t₀ T) :
    HasDerivAt (fun t => bryantKernel (γ t))
      (((γ s).1 * ((γ s).1 - (γ s).2) + 1) * ((γ s).1 - (γ s).2) +
        (γ s).1 * (((γ s).1 * ((γ s).1 - (γ s).2) + 1) -
          ((γ s).1 * ((γ s).2 - 2 * (γ s).1)))) s :=
  hasDerivAt_kernel_at (hγ s hs)

/-- If `x (x - y) + 1 = 0` and `0 < x < 1`, then `2 x < y`. -/
theorem two_mul_lt_of_kernel_eq_zero {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hk : x * (x - y) + 1 = 0) : 2 * x < y := by
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hxy : y = x + 1 / x := by
    field_simp [hxne] at hk ⊢
    linarith
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hlt : x < 1 / x := by
    rw [lt_div_iff₀ hx0]
    nlinarith
  rw [hxy]
  linarith

/-- **Local forward invariance of the Bryant region.**  If a curve satisfies the ODE with an
honest derivative at every point of `[t₀, T]`, it cannot leave the Bryant region. -/
theorem mapsTo_bryantRegion_of_hasDerivAt_on_Icc {γ : ℝ → State} {t₀ T : ℝ}
    (hγ : ∀ t ∈ Icc t₀ T, HasDerivAt γ (bryantVF (γ t)) t)
    (hcont : ContinuousOn γ (Icc t₀ T))
    (h₀ : γ t₀ ∈ bryantRegion) :
    MapsTo γ (Icc t₀ T) bryantRegion := by
  intro t ht
  rcases lt_or_eq_of_le ht.1 with hlt | rfl
  · by_contra hout
    have hout' : γ t ∉ interior bryantRegion := by
      rwa [bryantRegion_open.interior_eq]
    have h₀' : γ t₀ ∈ interior bryantRegion := by
      rwa [bryantRegion_open.interior_eq]
    let η : ℝ → State := fun s => γ (t₀ + s)
    have hmaps : MapsTo (fun s : ℝ => t₀ + s) (Icc 0 (t - t₀)) (Icc t₀ t) := by
      intro s hs
      constructor <;> linarith [hs.1, hs.2]
    have hcont_t : ContinuousOn γ (Icc t₀ t) :=
      hcont.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
    have hηcont : ContinuousOn η (Icc 0 (t - t₀)) :=
      hcont_t.comp
        (by fun_prop : ContinuousOn (fun s : ℝ => t₀ + s) (Icc 0 (t - t₀))) hmaps
    obtain ⟨τ', hτ'Ioc, hbefore', hfront'⟩ :=
      exists_first_exit_frontier_of_not_mem_interior
        (K := bryantRegion) (γ := η) (b := t - t₀) (by linarith) hηcont
        (by simpa [η] using h₀') (by simpa [η] using hout')
    let τ : ℝ := t₀ + τ'
    have hτ : τ ∈ Ioc t₀ t := by
      constructor
      · dsimp only [τ]
        linarith [hτ'Ioc.1]
      · dsimp only [τ]
        linarith [hτ'Ioc.2]
    have hτpos : t₀ < τ := hτ.1
    have hγsub : ∀ s ∈ Icc t₀ τ, HasDerivAt γ (bryantVF (γ s)) s :=
      fun s hs => hγ s ⟨hs.1, hs.2.trans (hτ.2.trans ht.2)⟩
    have hcont_sub : ContinuousOn γ (Icc t₀ τ) :=
      hcont.mono (fun s hs => ⟨hs.1, hs.2.trans (hτ.2.trans ht.2)⟩)
    have hfront : γ τ ∈ frontier bryantRegion := by
      simpa [η, τ] using hfront'
    have hbefore : ∀ s ∈ Ico t₀ τ, γ s ∈ bryantRegion := by
      intro s hs
      have hs' : s - t₀ ∈ Ico 0 τ' := by
        constructor <;> linarith [hs.1, hs.2]
      have hmem := hbefore' (s - t₀) hs'
      have hst : t₀ + (s - t₀) = s := by ring
      rw [bryantRegion_open.interior_eq] at hmem
      change γ (t₀ + (s - t₀)) ∈ bryantRegion at hmem
      rwa [hst] at hmem
    have hcl : γ τ ∈ closure bryantRegion := frontier_subset_closure hfront
    have hxnonneg : 0 ≤ (γ τ).1 :=
      closure_minimal (fun p hp => le_of_lt hp.1)
        (isClosed_Ici.preimage continuous_fst) hcl
    have hxle : (γ τ).1 ≤ 1 :=
      closure_minimal (fun p hp => le_of_lt hp.2.1)
        (isClosed_Iic.preimage continuous_fst) hcl
    have hknonpos : bryantKernel (γ τ) ≤ 0 :=
      closure_minimal (fun p hp => le_of_lt hp.2.2.2)
        (isClosed_Iic.preimage continuous_bryantKernel) hcl
    have hxanti : StrictAntiOn (fun s => (γ s).1) (Icc t₀ τ) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (D := Icc t₀ τ) (convex_Icc t₀ τ)
        (f' := fun s => (γ s).1 * ((γ s).1 - (γ s).2) + 1)
        ((continuous_fst : Continuous (Prod.fst : State → ℝ)).comp_continuousOn hcont_sub) ?_ ?_
      · intro s hs
        have hsI : s ∈ Ioo t₀ τ := by simpa [interior_Icc] using hs
        have hsR : γ s ∈ bryantRegion := hbefore s ⟨hsI.1.le, hsI.2⟩
        exact (hasDerivAt_fst_on hγsub ⟨hsI.1.le, hsI.2.le⟩).hasDerivWithinAt.mono interior_subset
      · intro s hs
        have hsI : s ∈ Ioo t₀ τ := by simpa [interior_Icc] using hs
        have hsR : γ s ∈ bryantRegion := hbefore s ⟨hsI.1.le, hsI.2⟩
        exact bryantRegion_deriv_fst_neg hsR
    have hxpos_all : ∀ s ∈ Icc t₀ τ, 0 < (γ s).1 := by
      refine pos_of_forall_zero_deriv_pos
        (g := fun s => (γ s).1)
        (g' := fun s => (γ s).1 * ((γ s).1 - (γ s).2) + 1) ?_ ?_ h₀.1
      · intro s hs
        exact hasDerivAt_fst_on hγsub hs
      · intro s hs hzero
        simp [hzero]
    have hxτpos : 0 < (γ τ).1 := hxpos_all τ ⟨hτpos.le, le_rfl⟩
    have hxlt_all : ∀ s ∈ Icc t₀ τ, (γ s).1 < 1 := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with hst | hst
      · rw [← hst]
        exact h₀.2.1
      · have hanti := hxanti ⟨le_rfl, hτpos.le⟩ hs hst
        exact lt_trans hanti h₀.2.1
    have hkneg_all : ∀ s ∈ Icc t₀ τ, bryantKernel (γ s) < 0 := by
      have hneg : ∀ s ∈ Icc t₀ τ, 0 < -bryantKernel (γ s) := by
        refine pos_of_forall_zero_deriv_pos
          (g := fun s => -bryantKernel (γ s))
          (g' := fun s => -(((γ s).1 * ((γ s).1 - (γ s).2) + 1) *
              ((γ s).1 - (γ s).2) +
              (γ s).1 * (((γ s).1 * ((γ s).1 - (γ s).2) + 1) -
                ((γ s).1 * ((γ s).2 - 2 * (γ s).1))))) ?_ ?_ ?_
        · intro s hs
          exact (hasDerivAt_kernel_on hγsub hs).neg
        · intro s hs hzero
          have hxpos := hxpos_all s hs
          have hxlt := hxlt_all s hs
          have hk0 : bryantKernel (γ s) = 0 := by linarith
          have hy2x : 0 < (γ s).2 - 2 * (γ s).1 :=
            sub_pos.mpr (two_mul_lt_of_kernel_eq_zero hxpos hxlt hk0)
          have hderivpos :
              0 < (γ s).1 * ((γ s).1 * ((γ s).2 - 2 * (γ s).1)) := by
            positivity
          rw [show (γ s).1 * ((γ s).1 - (γ s).2) + 1 = 0 from hk0]
          convert hderivpos using 1
          ring
        · have hk := h₀.2.2.2
          linarith
      intro s hs
      have := hneg s hs
      linarith
    have hkτneg : bryantKernel (γ τ) < 0 := hkneg_all τ ⟨hτpos.le, le_rfl⟩
    have hτR : γ τ ∈ bryantRegion :=
      mem_bryantRegion_of hxτpos (hxlt_all τ ⟨hτpos.le, le_rfl⟩) hkτneg
    have hnotR : γ τ ∉ bryantRegion := by
      have hnot := hfront.2
      rwa [bryantRegion_open.interior_eq] at hnot
    exact hnotR hτR
  · exact h₀

/-- **Forward invariance of the Bryant region.**  Every global integral curve of `bryantVF`
which starts in `bryantRegion` at time `t₀` stays in `bryantRegion` for all later times. -/
theorem mapsTo_bryantRegion_of_isIntegralCurve {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (h₀ : γ t₀ ∈ bryantRegion) : γ t ∈ bryantRegion := by
  exact mapsTo_bryantRegion_of_hasDerivAt_on_Icc
    (t₀ := t₀) (T := t) (fun s _ => hγ s) hγ.continuous.continuousOn h₀ ⟨ht, le_rfl⟩

/-- Shifted first-coordinate derivative. -/
theorem hasDerivAt_shift_fst {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF)) (t₀ s : ℝ) :
    HasDerivAt (fun u => (γ (t₀ + u)).1)
      ((γ (t₀ + s)).1 * ((γ (t₀ + s)).1 - (γ (t₀ + s)).2) + 1) s := by
  have h := hasDerivAt_fst_of_isIntegralCurve hγ (t₀ + s)
  have h' : HasDerivAt (fun u => (γ u).1)
      ((γ (t₀ + s)).1 * ((γ (t₀ + s)).1 - (γ (t₀ + s)).2) + 1) (s + t₀) := by
    simpa [add_comm] using h
  have h'' := h'.comp_add_const s t₀
  convert h'' using 1
  ext u
  rw [add_comm t₀ u]

/-- Shifted second-coordinate derivative. -/
theorem hasDerivAt_shift_snd {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF)) (t₀ s : ℝ) :
    HasDerivAt (fun u => (γ (t₀ + u)).2)
      ((γ (t₀ + s)).1 * ((γ (t₀ + s)).2 - 2 * (γ (t₀ + s)).1)) s := by
  have h := hasDerivAt_snd_of_isIntegralCurve hγ (t₀ + s)
  have h' : HasDerivAt (fun u => (γ u).2)
      ((γ (t₀ + s)).1 * ((γ (t₀ + s)).2 - 2 * (γ (t₀ + s)).1)) (s + t₀) := by
    simpa [add_comm] using h
  have h'' := h'.comp_add_const s t₀
  convert h'' using 1
  ext u
  rw [add_comm t₀ u]

/-- Shifted first-coordinate derivative, forward-only form. -/
theorem hasDerivAt_shift_fst_of_forward {γ : ℝ → State} {t₀ : ℝ}
    (hγ : ∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u => (γ (t₀ + u)).1)
      ((γ (t₀ + s)).1 * ((γ (t₀ + s)).1 - (γ (t₀ + s)).2) + 1) s := by
  have h := hasDerivAt_fst_at (hγ (t₀ + s) (by linarith))
  have h' : HasDerivAt (fun u => (γ u).1)
      ((γ (t₀ + s)).1 * ((γ (t₀ + s)).1 - (γ (t₀ + s)).2) + 1) (s + t₀) := by
    simpa [add_comm] using h
  have h'' := h'.comp_add_const s t₀
  convert h'' using 1
  ext u
  rw [add_comm t₀ u]

/-- Shifted second-coordinate derivative, forward-only form. -/
theorem hasDerivAt_shift_snd_of_forward {γ : ℝ → State} {t₀ : ℝ}
    (hγ : ∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u => (γ (t₀ + u)).2)
      ((γ (t₀ + s)).1 * ((γ (t₀ + s)).2 - 2 * (γ (t₀ + s)).1)) s := by
  have h := hasDerivAt_snd_at (hγ (t₀ + s) (by linarith))
  have h' : HasDerivAt (fun u => (γ u).2)
      ((γ (t₀ + s)).1 * ((γ (t₀ + s)).2 - 2 * (γ (t₀ + s)).1)) (s + t₀) := by
    simpa [add_comm] using h
  have h'' := h'.comp_add_const s t₀
  convert h'' using 1
  ext u
  rw [add_comm t₀ u]

/-- Along a trajectory which stays in the Bryant region, `x` is strictly decreasing. -/
theorem strictAntiOn_fst_of_mem_bryantRegion {γ : ℝ → State} {t₀ : ℝ}
    (hγ : ∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, t₀ ≤ t → γ t ∈ bryantRegion) :
    StrictAntiOn (fun t => (γ t).1) (Ici t₀) := by
  have hcontγ : ContinuousOn γ (Ici t₀) :=
    fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (D := Ici t₀) (convex_Ici t₀)
    (f' := fun s => (γ s).1 * ((γ s).1 - (γ s).2) + 1)
    ((continuous_fst : Continuous (Prod.fst : State → ℝ)).comp_continuousOn hcontγ) ?_ ?_
  · intro s hs
    have hs' : t₀ < s := by simpa [interior_Ici] using hs
    exact (hasDerivAt_fst_at (hγ s hs'.le)).hasDerivWithinAt.mono interior_subset
  · intro s hs
    have hs' : t₀ < s := by simpa [interior_Ici] using hs
    exact bryantRegion_deriv_fst_neg (hR s hs'.le)

/-- Along a trajectory which stays in the Bryant region, `y` is strictly increasing. -/
theorem strictMonoOn_snd_of_mem_bryantRegion {γ : ℝ → State} {t₀ : ℝ}
    (hγ : ∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, t₀ ≤ t → γ t ∈ bryantRegion) :
    StrictMonoOn (fun t => (γ t).2) (Ici t₀) := by
  have hcontγ : ContinuousOn γ (Ici t₀) :=
    fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (D := Ici t₀) (convex_Ici t₀)
    (f' := fun s => (γ s).1 * ((γ s).2 - 2 * (γ s).1))
    ((continuous_snd : Continuous (Prod.snd : State → ℝ)).comp_continuousOn hcontγ) ?_ ?_
  · intro s hs
    have hs' : t₀ < s := by simpa [interior_Ici] using hs
    exact (hasDerivAt_snd_at (hγ s hs'.le)).hasDerivWithinAt.mono interior_subset
  · intro s hs
    have hs' : t₀ < s := by simpa [interior_Ici] using hs
    exact bryantRegion_deriv_snd_pos (hR s hs'.le)

/-- If `f' ≥ c` on `(s, ∞)`, then `f` grows at least linearly with slope `c` from `s`. -/
theorem le_add_of_deriv_ge {f f' : ℝ → ℝ} {s c : ℝ}
    (hderiv : ∀ t, s ≤ t → HasDerivAt f (f' t) t)
    (hge : ∀ t ∈ Ioi s, c ≤ f' t) :
    ∀ t ≥ s, f s + c * (t - s) ≤ f t := by
  intro t ht
  have hcont : ContinuousOn f (Ici s) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ici s)) := by
    intro u hu
    have hus : s < u := by simpa [interior_Ici] using hu
    exact (hderiv u hus.le).differentiableAt.differentiableWithinAt
  have hderivge : ∀ u ∈ interior (Ici s), c ≤ deriv f u := by
    intro u hu
    have hus : s < u := by simpa [interior_Ici] using hu
    rw [(hderiv u hus.le).deriv]
    exact hge u hus
  have h := (convex_Ici s).mul_sub_le_image_sub_of_le_deriv hcont hdiff hderivge
    s (mem_Ici.mpr le_rfl) t ht ht
  linarith

/-- If `f' ≤ C` on `(s, ∞)`, then `f` grows at most linearly with slope `C` from `s`. -/
theorem le_add_of_deriv_le {f f' : ℝ → ℝ} {s C : ℝ}
    (hderiv : ∀ t, s ≤ t → HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioi s, f' t ≤ C) :
    ∀ t ≥ s, f t ≤ f s + C * (t - s) := by
  intro t ht
  have hcont : ContinuousOn f (Ici s) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ici s)) := by
    intro u hu
    have hus : s < u := by simpa [interior_Ici] using hu
    exact (hderiv u hus.le).differentiableAt.differentiableWithinAt
  have hderivle : ∀ u ∈ interior (Ici s), deriv f u ≤ C := by
    intro u hu
    have hus : s < u := by simpa [interior_Ici] using hu
    rw [(hderiv u hus.le).deriv]
    exact hle u hus
  have h := (convex_Ici s).image_sub_le_mul_sub_of_deriv_le hcont hdiff hderivle
    s (mem_Ici.mpr le_rfl) t ht ht
  linarith

/-- If `x` converges to a positive limit and `y` is monotone with `y > x + 1/x`, then `y`
tends to `+infinity`.  This is the linear-growth part of the phase-plane analysis. -/
theorem tendsto_atTop_of_tendsto_pos_of_monotone
    {x y y' : ℝ → ℝ} {xl x0 : ℝ}
    (hx : Tendsto x atTop (𝓝 xl)) (hxl : 0 < xl)
    (hx_pos : ∀ s, 0 < x s) (hx_le : ∀ s, x s ≤ x0) (hx0lt : x0 < 1)
    (hregion : ∀ s, 0 < s → y s > x s + 1 / x s)
    (hy'_eq : ∀ s, y' s = x s * (y s - 2 * x s))
    (hy_deriv : ∀ s, 0 < s → HasDerivAt y (y' s) s) :
    Tendsto y atTop atTop := by
  have hx0pos : 0 < x0 := lt_of_lt_of_le (hx_pos 0) (hx_le 0)
  have hc0 : 0 < 1 / x0 - x0 := by
    have hlt : x0 < 1 / x0 := by
      rw [lt_div_iff₀ hx0pos]
      nlinarith
    linarith
  have hxhalf : ∀ᶠ s in atTop, xl / 2 ≤ x s :=
    hx.eventually (Ici_mem_nhds (by linarith : xl / 2 < xl))
  obtain ⟨s0, hs0⟩ := eventually_atTop.mp hxhalf
  let s0' : ℝ := max s0 1
  have hs0'_ge : s0 ≤ s0' := le_max_left _ _
  have hs0'_pos : 0 < s0' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set c : ℝ := (xl / 2) * (1 / x0 - x0) with hc_def
  have hc : 0 < c := by
    rw [hc_def]
    positivity
  have hge : ∀ s ∈ Ioi s0', c ≤ y' s := by
    intro s hs
    have hs0s : s0 ≤ s := hs0'_ge.trans hs.le
    have hspos : 0 < s := hs0'_pos.trans_le hs.le
    have hxge : xl / 2 ≤ x s := hs0 s hs0s
    have hbar : 1 / x s - x s ≤ y s - 2 * x s := by
      have := hregion s hspos
      linarith
    have hmono : 1 / x0 - x0 ≤ 1 / x s - x s := by
      have h1 : 1 / x0 ≤ 1 / x s := one_div_le_one_div_of_le (hx_pos s) (hx_le s)
      have h2 : x s ≤ x0 := hx_le s
      linarith
    have hprod : (xl / 2) * (1 / x0 - x0) ≤ x s * (y s - 2 * x s) := by
      apply mul_le_mul hxge
      · linarith
      · exact hc0.le
      · linarith
    rw [hy'_eq s, hc_def]
    exact hprod
  have hbound : ∀ t ≥ s0', y s0' + c * (t - s0') ≤ y t :=
    le_add_of_deriv_ge (f := y) (f' := y') (s := s0') (c := c)
      (fun t ht => hy_deriv t (hs0'_pos.trans_le ht)) hge
  have hlin : Tendsto (fun t : ℝ => y s0' + c * (t - s0')) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => t - s0') atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-s0')
          (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
    have h2 : Tendsto (fun t : ℝ => c * (t - s0')) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hc).2 h1
    exact tendsto_atTop_add_const_left atTop (y s0') h2
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [mem_atTop s0'] with t ht
  exact hbound t ht

/-- If `x` tends to zero and `y` is monotone, while `x' = x (x - y) + 1 < 0`, then `y`
tends to `+infinity`. -/
theorem tendsto_atTop_of_tendsto_zero_of_monotone
    {x y x' : ℝ → ℝ}
    (hx0 : Tendsto x atTop (𝓝 0))
    (hy_mono : Monotone y)
    (hx'_eq : ∀ s, x' s = x s * (x s - y s) + 1)
    (hx'_neg : ∀ s, 0 < s → x' s < 0) :
    Tendsto y atTop atTop := by
  rcases tendsto_atTop_of_monotone hy_mono with htop | ⟨yl, hyl⟩
  · exact htop
  · exfalso
    have hbounded : IsBoundedUnder (· ≤ ·) atTop (fun s => ‖y s‖) :=
      hyl.norm.isBoundedUnder_le
    have hxy0 : Tendsto (fun s => x s • y s) atTop (𝓝 0) :=
      NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hx0 hbounded
    have hxy0' : Tendsto (fun s => x s * y s) atTop (𝓝 0) := by
      simpa [smul_eq_mul] using hxy0
    have hx20 : Tendsto (fun s => x s * x s) atTop (𝓝 0) := by
      simpa using hx0.mul hx0
    have hlim : Tendsto (fun s => x s * (x s - y s) + 1) atTop (𝓝 1) := by
      have h : Tendsto (fun s => x s * x s - x s * y s + 1) atTop (𝓝 1) := by
        simpa using (hx20.sub hxy0').add_const 1
      convert h using 1
      ext s
      ring
    have hev : ∀ᶠ s in atTop, 0 < x s * (x s - y s) + 1 ∧ 0 < s :=
      (hlim.eventually (Ioi_mem_nhds zero_lt_one)).and (Filter.eventually_gt_atTop 0)
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    have hneg := hx'_neg s hs2
    rw [hx'_eq s] at hneg
    linarith

lemma tendsto_atBot_atBot_of_eventually_deriv_ge {f f' : ℝ → ℝ} {T c : ℝ} (hc : 0 < c)
    (hder : ∀ s, HasDerivAt f (f' s) s) (hge : ∀ s ≤ T, c ≤ f' s) :
    Tendsto f atBot atBot := by
  let fr : ℝ → ℝ := fun s => f (-s)
  have hfr_deriv : ∀ s, HasDerivAt fr (-f' (-s)) s := by
    intro s
    have h := HasDerivAt.scomp (x := s) (hder (-s)) (hasDerivAt_neg' s)
    simpa [fr, Function.comp_def] using h
  have hfr_le : ∀ s ≥ -T, fr s ≤ fr (-T) + (-c) * (s - (-T)) := by
    refine le_add_of_deriv_le (f := fr) (f' := fun s => -f' (-s)) (s := -T) (C := -c) ?_ ?_
    · intro t ht
      exact hfr_deriv t
    · intro s hs
      have hsT : s ≥ -T := hs.le
      have hle : -T ≤ s := hs.le
      have harg : -s ≤ T := by linarith
      have h := hge (-s) harg
      linarith
  have hbound : ∀ t ≤ T, f t ≤ f T - c * (T - t) := by
    intro t ht
    have hs : -t ≥ -T := by linarith
    have h := hfr_le (-t) hs
    have hft : fr (-t) = f t := by simp [fr]
    have hfT : fr (-T) = f T := by simp [fr]
    have harith : -c * (-t - -T) = -c * (T - t) := by ring
    rw [hft, hfT, harith] at h
    linarith
  have hlin : Tendsto (fun t : ℝ => f T - c * (T - t)) atBot atBot := by
    have hbase : Tendsto (fun t : ℝ => t - T) atBot atBot := by
      simpa [sub_eq_add_neg] using Filter.tendsto_atBot_add_const_right atBot (-T)
        (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot)
    have h1 : Tendsto (fun t : ℝ => T - t) atBot atTop := by
      simpa [neg_sub] using (Filter.tendsto_neg_atTop_iff.mpr hbase)
    have h2 : Tendsto (fun t : ℝ => c * (T - t)) atBot atTop :=
      (tendsto_const_mul_atTop_of_pos hc).2 h1
    have hneg : Tendsto (fun t : ℝ => -(c * (T - t))) atBot atBot :=
      Filter.tendsto_neg_atBot_iff.mpr h2
    have := Filter.tendsto_atBot_add_const_left atBot (f T) hneg
    simpa [sub_eq_add_neg] using this
  refine tendsto_atBot_mono' atBot ?_ hlin
  filter_upwards [eventually_le_atBot T] with t ht
  exact hbound t ht

lemma tendsto_atBot_atTop_of_eventually_deriv_le {f f' : ℝ → ℝ} {T c : ℝ} (hc : 0 < c)
    (hder : ∀ s, HasDerivAt f (f' s) s) (hle : ∀ s ≤ T, f' s ≤ -c) :
    Tendsto f atBot atTop := by
  let g : ℝ → ℝ := fun s => -f s
  have hgder : ∀ s, HasDerivAt g (-f' s) s := fun s => (hder s).neg
  have hge : ∀ s ≤ T, c ≤ -f' s := by
    intro s hs
    have := hle s hs
    linarith
  have h := tendsto_atBot_atBot_of_eventually_deriv_ge hc hgder hge
  simpa [g] using (Filter.tendsto_neg_atTop_iff.mpr h)


theorem le_of_hasDerivAt_pos_at_right {u G : ℝ → ℝ} {u0 T : ℝ}
    (hu : ∀ t, HasDerivAt u (G (u t)) t)
    (hGpos : 0 < G u0) (huT : u T = u0) :
    ∀ t ≤ T, u t ≤ u0 := by
  intro t ht
  by_contra hle
  have htlt : t < T := by
    rcases lt_or_eq_of_le ht with h' | h'
    · exact h'
    · rw [h'] at hle
      rw [huT] at hle
      linarith
  let v : ℝ → ℝ := fun s => u (T - s)
  have hvderiv : ∀ s, HasDerivAt v (-G (u (T - s))) s := by
    intro s
    have hneg : HasDerivAt (fun r : ℝ => T - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub T
    have h := HasDerivAt.scomp (x := s) (hu (T - s)) hneg
    simpa [v, Function.comp_def] using h
  have hvcont : Continuous v :=
    continuous_iff_continuousAt.mpr (fun s => (hvderiv s).continuousAt)
  let S : Set ℝ := {s | s ∈ Icc 0 (T - t) ∧ v s = u0}
  have hSclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq hvcont continuous_const)
  have hSne : S.Nonempty := by
    refine ⟨0, ⟨⟨le_rfl, by linarith⟩, ?_⟩⟩
    simp [v, huT]
  have hScomp : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hSclosed (fun s hs => hs.1)
  obtain ⟨r, hrS, hrmax⟩ := hScomp.exists_isMaxOn hSne continuous_id.continuousOn
  have hrIcc : r ∈ Icc 0 (T - t) := hrS.1
  have hrv : v r = u0 := hrS.2
  have houtpos : u0 < v (T - t) := by
    simp only [v, sub_sub_cancel]
    linarith
  have hrlt : r < T - t := by
    rcases lt_or_eq_of_le hrIcc.2 with h' | h'
    · exact h'
    · rw [h'] at hrv
      linarith
  have hgt : ∀ s ∈ Ioo r (T - t), u0 < v s := by
    intro s hs
    by_contra h
    have hle' : v s ≤ u0 := le_of_not_gt h
    rcases lt_or_eq_of_le hle' with hlt | heq
    · have hcont' : ContinuousOn v (Icc s (T - t)) :=
        hvcont.continuousOn.mono (fun x _ => trivial)
      have hIVT := intermediate_value_Icc hs.2.le hcont'
      have hmem : u0 ∈ Icc (v s) (v (T - t)) := ⟨le_of_lt hlt, le_of_lt houtpos⟩
      obtain ⟨c, hcI, hc0⟩ := hIVT hmem
      have hcS : c ∈ S :=
        ⟨⟨by linarith [hrIcc.1, hs.1, hcI.1], hcI.2⟩, hc0⟩
      have hcr : c ≤ r := hrmax hcS
      linarith [hcI.1, hs.1]
    · have hsS : s ∈ S :=
        ⟨⟨by linarith [hrIcc.1, hs.1], hs.2.le⟩, heq⟩
      have hsr : s ≤ r := hrmax hsS
      linarith [hs.1]
  have harg : u (T - r) = u0 := by simpa [v, Function.comp_def] using hrv
  have hder : HasDerivAt v (-G u0) r := by
    simpa [harg] using hvderiv r
  have hslope : Tendsto (slope v r) (𝓝[>] r) (𝓝 (-G u0)) :=
    hder.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r)
  have hneg : -G u0 < 0 := by linarith
  have hevneg : ∀ᶠ s in 𝓝[>] r, slope v r s < 0 :=
    hslope.eventually (Iio_mem_nhds hneg)
  have hnear : ∀ᶠ s in 𝓝[>] r, s < T - t :=
    (show ∀ᶠ s in 𝓝 r, s < T - t from Iio_mem_nhds hrlt).filter_mono nhdsWithin_le_nhds
  have hsr_ev : ∀ᶠ s in 𝓝[>] r, r < s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hs
  obtain ⟨s, hsneg, hsr, hslt⟩ := (hevneg.and (hsr_ev.and hnear)).exists
  have hspos : 0 ≤ slope v r s := by
    rw [slope]
    have hden : 0 < s - r := by linarith
    have hnum : 0 ≤ v s - v r := by
      have h' : u0 < v s := hgt s ⟨hsr, hslt⟩
      rw [hrv]
      linarith
    exact mul_nonneg (inv_nonneg.mpr hden.le) hnum
  linarith


/-- The linearized unstable direction `(-1, 2)` points into the Bryant region: for small
`t > 0`, the point `(1, 2) + t * (-1, 2) = (1 - t, 2 + 2 t)` lies in `bryantRegion`.  This is
the elementary local unstable-direction lemma; it is the first-order part of the unstable
manifold analysis and does not assert the full nonlinear trajectory. -/
theorem unstable_eigenvector_enters_region :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ((1 - t, 2 + 2 * t) : State) ∈ bryantRegion := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro t ht
  refine mem_bryantRegion_of (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) ?_
  have hkernel : (1 - t) * ((1 - t) - (2 + 2 * t)) + 1 = t * (3 * t - 2) := by ring
  rw [hkernel]
  nlinarith [ht.1, ht.2]

/-- A genuine local trajectory starting on the linearized unstable direction and lying in the
Bryant region.  The initial point is `p = (1 - 1/100, 2 + 2/100)`, a point on the unstable ray
`(1,2) + t(-1,2)`; local ODE existence gives a solution through `p`, and openness of the region
gives a symmetric time interval on which the trajectory stays in `bryantRegion`.  This is a
trajectory-level sub-lemma of the unstable-manifold analysis (on a finite interval, not yet on
`(-infty, 0]` with the `atBot` limit). -/
theorem exists_local_unstable_trajectory :
    ∃ γ : ℝ → State, ∃ δ > 0,
      γ 0 = ((1 - 1 / 100 : ℝ), 2 + 2 * (1 / 100 : ℝ)) ∧
        (∀ t ∈ Ioo (-δ) δ, HasDerivAt γ (bryantVF (γ t)) t) ∧
          ∀ t ∈ Ioo (-δ) δ, γ t ∈ bryantRegion := by
  let p : State := ((1 - 1 / 100 : ℝ), 2 + 2 * (1 / 100 : ℝ))
  have hp : p ∈ bryantRegion := by
    refine mem_bryantRegion_of (by norm_num [p]) (by norm_num [p]) ?_
    norm_num [p]
  have hF : ContDiffAt ℝ 1 (fun r : ℝ × State => bryantVF r.2) (0, p) := by
    unfold bryantVF
    fun_prop
  obtain ⟨γ, hγAt, hγ0⟩ :=
    DifferentialGeometry.Analysis.ODE.Flow.exists_isIntegralCurveAt_of_contDiffAt
      (f := fun (_ : ℝ) (q : State) => bryantVF q) hF
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.eventually_nhds_iff.mp hγAt
  have hγcont : ContinuousAt γ 0 := hγAt.hasDerivAt.continuousAt
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ bryantRegion :=
    hγcont (bryantRegion_open.mem_nhds (by simpa [hγ0] using hp))
  obtain ⟨δ2, hδ2, hδ2'⟩ := Metric.eventually_nhds_iff.mp hmem
  let δ : ℝ := min δ1 δ2 / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  refine ⟨γ, δ, hδ, hγ0, ?_, ?_⟩
  · intro t ht
    have hdist : dist t 0 < δ1 := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor
      · have hδle : δ ≤ δ1 / 2 := by
          dsimp only [δ]
          have h : min δ1 δ2 ≤ δ1 := min_le_left _ _
          linarith
        linarith [ht.1]
      · have hδle : δ ≤ δ1 / 2 := by
          dsimp only [δ]
          have h : min δ1 δ2 ≤ δ1 := min_le_left _ _
          linarith
        linarith [ht.2]
    exact hδ1' hdist
  · intro t ht
    have hdist : dist t 0 < δ2 := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor
      · have hδle : δ ≤ δ2 / 2 := by
          dsimp only [δ]
          have h : min δ1 δ2 ≤ δ2 := min_le_right _ _
          linarith
        linarith [ht.1]
      · have hδle : δ ≤ δ2 / 2 := by
          dsimp only [δ]
          have h : min δ1 δ2 ≤ δ2 := min_le_right _ _
          linarith
        linarith [ht.2]
    exact hδ2' hdist

/-- The same local unstable trajectory, stated on the closed interval `[-δ, 0]`. -/
theorem exists_local_unstable_trajectory_Icc :
    ∃ γ : ℝ → State, ∃ δ > 0,
      γ 0 = ((1 - 1 / 100 : ℝ), 2 + 2 * (1 / 100 : ℝ)) ∧
        (∀ t ∈ Icc (-δ) 0, HasDerivAt γ (bryantVF (γ t)) t) ∧
          ∀ t ∈ Icc (-δ) 0, γ t ∈ bryantRegion := by
  obtain ⟨γ, δ, hδ, hγ0, hder, hR⟩ := exists_local_unstable_trajectory
  refine ⟨γ, δ / 2, by linarith, hγ0, ?_, ?_⟩
  · intro t ht
    exact hder t ⟨by linarith [ht.1], by linarith [ht.2, hδ]⟩
  · intro t ht
    exact hR t ⟨by linarith [ht.1], by linarith [ht.2, hδ]⟩

/-- **The first coordinate tends to zero.**  Every forward trajectory which stays in the
Bryant region has `x(t) -> 0` as `t -> +infinity`. -/
theorem tendsto_fst_zero_of_mem_bryantRegion {γ : ℝ → State} {t₀ : ℝ}
    (hγ : ∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, t₀ ≤ t → γ t ∈ bryantRegion) :
    Tendsto (fun t => (γ t).1) atTop (𝓝 0) := by
  let xa : ℝ → ℝ := fun s => (γ (t₀ + max s 0)).1
  let ya : ℝ → ℝ := fun s => (γ (t₀ + max s 0)).2
  have hxa_deriv : ∀ s, 0 < s → HasDerivAt xa (xa s * (xa s - ya s) + 1) s := by
    intro s hs
    have heq : xa =ᶠ[𝓝 s] fun u => (γ (t₀ + u)).1 := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      simp [xa, max_eq_left hu.le]
    have hxas : xa s = (γ (t₀ + s)).1 := by
      simp [xa, max_eq_left hs.le]
    have hya_s : ya s = (γ (t₀ + s)).2 := by
      simp [ya, max_eq_left hs.le]
    rw [hxas, hya_s]
    exact (hasDerivAt_shift_fst_of_forward hγ hs).congr_of_eventuallyEq heq
  have hya_deriv : ∀ s, 0 < s → HasDerivAt ya (xa s * (ya s - 2 * xa s)) s := by
    intro s hs
    have heq : ya =ᶠ[𝓝 s] fun u => (γ (t₀ + u)).2 := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      simp [ya, max_eq_left hu.le]
    have hxas : xa s = (γ (t₀ + s)).1 := by
      simp [xa, max_eq_left hs.le]
    have hya_s : ya s = (γ (t₀ + s)).2 := by
      simp [ya, max_eq_left hs.le]
    rw [hxas, hya_s]
    exact (hasDerivAt_shift_snd_of_forward hγ hs).congr_of_eventuallyEq heq
  have hanti := strictAntiOn_fst_of_mem_bryantRegion hγ hR
  have hxa_anti : Antitone xa := by
    intro s t hst
    rcases lt_or_eq_of_le hst with hstlt | rfl
    · dsimp only [xa]
      rcases le_or_gt t 0 with ht | ht
      · have hs : s ≤ 0 := hstlt.le.trans ht
        rw [max_eq_right hs, max_eq_right ht]
      · have ht0 : 0 ≤ t := le_of_lt ht
        rw [max_eq_left ht0]
        rcases le_or_gt s 0 with hs | hs
        · rw [max_eq_right hs]
          have hle : (γ (t₀ + t)).1 ≤ (γ t₀).1 := by
            exact le_of_lt (hanti (mem_Ici.mpr le_rfl)
              (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + t))
              (by linarith : t₀ < t₀ + t))
          simpa using hle
        · have hs0 : 0 ≤ s := le_of_lt hs
          rw [max_eq_left hs0]
          exact le_of_lt (hanti
            (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + s))
            (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + t))
            (by linarith : t₀ + s < t₀ + t))
    · rfl
  have hmono := strictMonoOn_snd_of_mem_bryantRegion hγ hR
  have hya_mono : Monotone ya := by
    intro s t hst
    rcases lt_or_eq_of_le hst with hstlt | rfl
    · dsimp only [ya]
      rcases le_or_gt t 0 with ht | ht
      · have hs : s ≤ 0 := hstlt.le.trans ht
        rw [max_eq_right hs, max_eq_right ht]
      · have ht0 : 0 ≤ t := le_of_lt ht
        rw [max_eq_left ht0]
        rcases le_or_gt s 0 with hs | hs
        · rw [max_eq_right hs]
          have hle : (γ t₀).2 ≤ (γ (t₀ + t)).2 := by
            exact le_of_lt (hmono (mem_Ici.mpr le_rfl)
              (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + t))
              (by linarith : t₀ < t₀ + t))
          simpa using hle
        · have hs0 : 0 ≤ s := le_of_lt hs
          rw [max_eq_left hs0]
          exact le_of_lt (hmono
            (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + s))
            (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + t))
            (by linarith : t₀ + s < t₀ + t))
    · rfl
  have hxa_pos : ∀ s, 0 < xa s := by
    intro s
    dsimp only [xa]
    rcases le_or_gt s 0 with hs | hs
    · rw [max_eq_right hs]
      simpa using (hR t₀ le_rfl).1
    · rw [max_eq_left hs.le]
      exact (hR (t₀ + s) (by linarith)).1
  have hxa_le : ∀ s, xa s ≤ xa 0 := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · have h : xa s = xa 0 := by
        dsimp only [xa]
        rw [max_eq_right hs, max_eq_right le_rfl]
      rw [h]
    · dsimp only [xa]
      rw [max_eq_left hs.le, max_eq_right le_rfl]
      exact le_of_lt (by
        simpa using hanti (mem_Ici.mpr le_rfl)
          (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + s)) (by linarith : t₀ < t₀ + s))
  have hx0pos : 0 < xa 0 := hxa_pos 0
  have hx0lt : xa 0 < 1 := by
    simpa [xa] using (hR t₀ le_rfl).2.1
  have hbarrier : ∀ s, 0 < s → xa s + 1 / xa s < ya s := by
    intro s hs
    have hmax : max s 0 = s := max_eq_left hs.le
    simpa [xa, ya, hmax] using
      bryantRegion_gt_add_inv (hR (t₀ + s) (by linarith))
  have hxa_neg : ∀ s, 0 < s → xa s * (xa s - ya s) + 1 < 0 := by
    intro s hs
    have hmax : max s 0 = s := max_eq_left hs.le
    have h' : (γ (t₀ + s)) ∈ bryantRegion := hR (t₀ + s) (by linarith)
    simpa [xa, ya, hmax] using bryantRegion_deriv_fst_neg h'
  rcases tendsto_atTop_of_antitone hxa_anti with hbot | ⟨xl, hxl⟩
  · exfalso
    have hlt : ∀ᶠ s in atTop, xa s < 0 := hbot.eventually (eventually_lt_atBot 0)
    have hpos : ∀ᶠ s in atTop, 0 < xa s := Filter.Eventually.of_forall hxa_pos
    obtain ⟨s, hs1, hs2⟩ := (hlt.and hpos).exists
    linarith
  · have hxl_nonneg : 0 ≤ xl :=
      ge_of_tendsto hxl (Filter.Eventually.of_forall (fun s => (hxa_pos s).le))
    have hxl0 : xl = 0 := by
      by_contra hne
      have hxlpos : 0 < xl := lt_of_le_of_ne hxl_nonneg (Ne.symm hne)
      have hy_top : Tendsto ya atTop atTop :=
        tendsto_atTop_of_tendsto_pos_of_monotone
          (y' := fun s => xa s * (ya s - 2 * xa s))
          hxl hxlpos hxa_pos hxa_le hx0lt hbarrier (fun s => rfl) hya_deriv
      have hxbig : ∀ᶠ s in atTop, 8 / xl ≤ ya s :=
        hy_top.eventually (Ici_mem_atTop (8 / xl))
      obtain ⟨s1, hs1⟩ := hxbig.exists
      let s1' : ℝ := max s1 1
      have hs1'_ge : s1 ≤ s1' := le_max_left _ _
      have hs1'_pos : 0 < s1' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hs1'' : ∀ s ≥ s1', 8 / xl ≤ ya s := by
        intro s hs
        exact le_trans hs1 (hya_mono (hs1'_ge.trans hs))
      have hxhalf : ∀ s, xl / 2 ≤ xa s := by
        intro s
        have hxl_le : xl ≤ xa s := by
          apply le_of_tendsto hxl
          filter_upwards [mem_atTop s] with u hu
          exact hxa_anti hu
        linarith
      have hx_deriv_le : ∀ s ∈ Ioi s1', xa s * (xa s - ya s) + 1 ≤ -2 := by
        intro s hs
        have hspos : 0 < s := hs1'_pos.trans hs
        have hxge : xl / 2 ≤ xa s := hxhalf s
        have hyge : 8 / xl ≤ ya s := hs1'' s hs.le
        have hx2 : xa s ^ 2 ≤ 1 := by
          nlinarith [hxa_le s, hx0pos, hx0lt]
        have hxy : 4 ≤ xa s * ya s := by
          have hmul := mul_le_mul hxge hyge
            (by positivity : (0 : ℝ) ≤ 8 / xl) (hxa_pos s).le
          have hcalc : (xl / 2) * (8 / xl) = 4 := by
            field_simp [ne_of_gt hxlpos]
            norm_num
          linarith
        nlinarith
      have hbound : ∀ t ≥ s1', xa t ≤ xa s1' + (-2) * (t - s1') :=
        le_add_of_deriv_le (f := xa) (f' := fun s => xa s * (xa s - ya s) + 1)
          (s := s1') (C := -2)
          (fun t ht => hxa_deriv t (hs1'_pos.trans_le ht)) hx_deriv_le
      let t : ℝ := s1' + xa s1' / 2 + 1
      have ht : s1' ≤ t := by
        dsimp only [t]
        linarith [hxa_pos s1']
      have hle := hbound t ht
      have hneg : xa t < 0 := by
        have hcalc : xa s1' + (-2) * (t - s1') = -2 := by
          dsimp only [t]
          ring
        linarith
      exact (not_lt_of_ge (hxa_pos t).le) hneg
    have hxa0 : Tendsto xa atTop (𝓝 0) := by simpa [hxl0] using hxl
    have hsub : Tendsto (fun t : ℝ => t - t₀) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-t₀)
          (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
    have hcomp := hxa0.comp hsub
    have heq : (fun t : ℝ => xa (t - t₀)) =ᶠ[atTop] fun t => (γ t).1 := by
      filter_upwards [mem_atTop t₀] with t ht
      have ht0 : 0 ≤ t - t₀ := by linarith
      simp [xa, max_eq_left ht0, show t₀ + (t - t₀) = t by ring]
    exact hcomp.congr' heq

/-- **The second coordinate tends to `+infinity`.**  Every forward trajectory which stays in
the Bryant region has `y(t) -> +infinity` as `t -> +infinity`. -/
theorem tendsto_snd_atTop_of_mem_bryantRegion {γ : ℝ → State} {t₀ : ℝ}
    (hγ : ∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, t₀ ≤ t → γ t ∈ bryantRegion) :
    Tendsto (fun t => (γ t).2) atTop atTop := by
  let xa : ℝ → ℝ := fun s => (γ (t₀ + max s 0)).1
  let ya : ℝ → ℝ := fun s => (γ (t₀ + max s 0)).2
  have hfst := tendsto_fst_zero_of_mem_bryantRegion hγ hR
  have hshift : Tendsto (fun s : ℝ => (γ (t₀ + s)).1) atTop (𝓝 0) := by
    have hsub : Tendsto (fun s : ℝ => s + t₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop t₀
        (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop)
    have h := hfst.comp hsub
    simpa only [Function.comp_def, add_comm] using h
  have hxa0 : Tendsto xa atTop (𝓝 0) := by
    have heq : (fun s : ℝ => (γ (t₀ + s)).1) =ᶠ[atTop] xa := by
      filter_upwards [Filter.eventually_gt_atTop 0] with s hs
      simp [xa, max_eq_left hs.le]
    exact hshift.congr' heq
  have hmono := strictMonoOn_snd_of_mem_bryantRegion hγ hR
  have hya_mono : Monotone ya := by
    intro s t hst
    rcases lt_or_eq_of_le hst with hstlt | rfl
    · dsimp only [ya]
      rcases le_or_gt t 0 with ht | ht
      · have hs : s ≤ 0 := hstlt.le.trans ht
        rw [max_eq_right hs, max_eq_right ht]
      · have ht0 : 0 ≤ t := le_of_lt ht
        rw [max_eq_left ht0]
        rcases le_or_gt s 0 with hs | hs
        · rw [max_eq_right hs]
          have hle : (γ t₀).2 ≤ (γ (t₀ + t)).2 := by
            exact le_of_lt (hmono (mem_Ici.mpr le_rfl)
              (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + t))
              (by linarith : t₀ < t₀ + t))
          simpa using hle
        · have hs0 : 0 ≤ s := le_of_lt hs
          rw [max_eq_left hs0]
          exact le_of_lt (hmono
            (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + s))
            (mem_Ici.mpr (by linarith : t₀ ≤ t₀ + t))
            (by linarith : t₀ + s < t₀ + t))
    · rfl
  have hxa_neg : ∀ s, 0 < s → xa s * (xa s - ya s) + 1 < 0 := by
    intro s hs
    have hmax : max s 0 = s := max_eq_left hs.le
    have h' : (γ (t₀ + s)) ∈ bryantRegion := hR (t₀ + s) (by linarith)
    simpa [xa, ya, hmax] using bryantRegion_deriv_fst_neg h'
  have hy_top : Tendsto ya atTop atTop :=
    tendsto_atTop_of_tendsto_zero_of_monotone hxa0 hya_mono (fun s => rfl) hxa_neg
  have hsub : Tendsto (fun t : ℝ => t - t₀) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-t₀)
        (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hcomp : Tendsto (fun t : ℝ => ya (t - t₀)) atTop atTop :=
    hy_top.comp hsub
  have heq : (fun t : ℝ => ya (t - t₀)) =ᶠ[atTop] fun t => (γ t).2 := by
    filter_upwards [mem_atTop t₀] with t ht
    have ht0 : 0 ≤ t - t₀ := by linarith
    simp [ya, max_eq_left ht0, show t₀ + (t - t₀) = t by ring]
  exact hcomp.congr' heq

/-- A positive solution of the linear equation `w' = x w` stays positive as long as `x > 0`. -/
theorem pos_of_hasDerivAt_mul_of_pos {w x : ℝ → ℝ} {t₀ : ℝ}
    (hw : ∀ t, HasDerivAt w (x t * w t) t)
    (hx : ∀ t, t₀ ≤ t → 0 < x t)
    (hw0 : 0 < w t₀) :
    ∀ t, t₀ ≤ t → 0 < w t := by
  intro t ht
  by_contra h
  have hle : w t ≤ 0 := le_of_not_gt h
  let S : Set ℝ := {s | t₀ ≤ s ∧ w s ≤ 0}
  have hwcont : Continuous w := continuous_iff_continuousAt.mpr (fun s => (hw s).continuousAt)
  have hclosed : IsClosed S :=
    isClosed_Ici.inter (isClosed_le hwcont continuous_const)
  have hSne : S.Nonempty := ⟨t, ht, hle⟩
  have hbdd : BddBelow S := ⟨t₀, fun s hs => hs.1⟩
  have hT : sInf S ∈ S := hclosed.csInf_mem hSne hbdd
  have hTpos : t₀ < sInf S := by
    by_contra hcon
    have hTeq : sInf S = t₀ := le_antisymm (not_lt.mp hcon) hT.1
    have : w t₀ ≤ 0 := by simpa [hTeq] using hT.2
    linarith
  have hbefore : ∀ s ∈ Ioo t₀ (sInf S), 0 < w s := by
    intro s hs
    by_contra hws
    have hsS : s ∈ S := ⟨hs.1.le, le_of_not_gt hws⟩
    have := csInf_le hbdd hsS
    linarith [hs.2]
  have hmono : MonotoneOn w (Icc t₀ (sInf S)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ (sInf S))
      hwcont.continuousOn ?_ ?_
    · intro s hs
      exact (hw s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsI : s ∈ Ioo t₀ (sInf S) := by simpa [interior_Icc] using hs
      rw [(hw s).deriv]
      exact mul_nonneg (hx s hsI.1.le).le (hbefore s hsI).le
  have hle' : w t₀ ≤ w (sInf S) :=
    hmono (left_mem_Icc.mpr hTpos.le) (right_mem_Icc.mpr hTpos.le) hTpos.le
  have : w (sInf S) ≤ 0 := hT.2
  linarith

/-- A positive solution of `w' = x w` stays positive as long as `x > 0`, forward-only form. -/
theorem pos_of_hasDerivAt_mul_of_pos_forward {w x : ℝ → ℝ} {t₀ : ℝ}
    (hw : ∀ t, t₀ ≤ t → HasDerivAt w (x t * w t) t)
    (hx : ∀ t, t₀ ≤ t → 0 < x t)
    (hw0 : 0 < w t₀) :
    ∀ t, t₀ ≤ t → 0 < w t := by
  intro T hT
  by_contra h
  have hle : w T ≤ 0 := le_of_not_gt h
  have hTpos : t₀ < T := by
    rcases lt_or_eq_of_le hT with h' | h'
    · exact h'
    · rw [← h'] at hle
      linarith
  let ζ : ℝ → ℝ := fun s => w (t₀ + s)
  have hmaps : MapsTo (fun s : ℝ => t₀ + s) (Icc 0 (T - t₀)) (Icc t₀ T) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hζcont : ContinuousOn ζ (Icc 0 (T - t₀)) := by
    have hcont : ContinuousOn w (Icc t₀ T) :=
      fun s hs => (hw s hs.1).continuousAt.continuousWithinAt
    exact hcont.comp ((continuous_const.add continuous_id).continuousOn) hmaps
  obtain ⟨τ', hτ'Ioc, hbefore', hfront'⟩ :=
    exists_first_exit_frontier_of_not_mem_interior
      (K := Ioi (0 : ℝ)) (γ := ζ) (b := T - t₀) (by linarith) hζcont
      (by simpa [ζ] using hw0) (by
        intro hin
        have hpos : 0 < w T := by simpa [ζ] using hin
        linarith)
  let τ : ℝ := t₀ + τ'
  have hτ : τ ∈ Ioc t₀ T := by
    constructor
    · dsimp only [τ]
      linarith [hτ'Ioc.1]
    · dsimp only [τ]
      linarith [hτ'Ioc.2]
  have hbefore : ∀ s ∈ Ico t₀ τ, 0 < w s := by
    intro s hs
    have hs' : s - t₀ ∈ Ico 0 τ' := by
      constructor <;> linarith [hs.1, hs.2]
    have hmem := hbefore' (s - t₀) hs'
    have hst : t₀ + (s - t₀) = s := by ring
    simpa [ζ, hst] using hmem
  have hwτ : w τ = 0 := by
    have hfront : w τ ∈ frontier (Ioi (0 : ℝ)) := by
      simpa [ζ, τ] using hfront'
    simpa [frontier_Ioi] using hfront
  have hmono : MonotoneOn w (Icc t₀ τ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ τ) ?_ ?_ ?_
    · intro s hs
      exact (hw s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      have hsI : s ∈ Ioo t₀ τ := by simpa [interior_Icc] using hs
      exact (hw s hsI.1.le).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsI : s ∈ Ioo t₀ τ := by simpa [interior_Icc] using hs
      have hwpos : 0 < w s := hbefore s ⟨hsI.1.le, hsI.2⟩
      have hxpos : 0 < x s := hx s hsI.1.le
      rw [(hw s hsI.1.le).deriv]
      exact mul_nonneg hxpos.le hwpos.le
  have hle' : w t₀ ≤ w τ :=
    hmono (left_mem_Icc.mpr hτ.1.le) (right_mem_Icc.mpr hτ.1.le) hτ.1.le
  linarith

/-- **Divergence of the completeness integral.**  If `w > 0` solves `w' = x w` along a
trajectory in the Bryant region, then `∫ w dt` diverges to `+infinity`. -/
theorem tendsto_integral_atTop_of_pos_mul {γ : ℝ → State} {w : ℝ → ℝ} {t₀ : ℝ}
    (hR : ∀ t, t₀ ≤ t → γ t ∈ bryantRegion)
    (hw : ∀ t, t₀ ≤ t → HasDerivAt w ((γ t).1 * w t) t)
    (hw0 : 0 < w t₀) :
    Tendsto (fun T => ∫ t in t₀..T, w t) atTop atTop := by
  have hwpos : ∀ t, t₀ ≤ t → 0 < w t :=
    pos_of_hasDerivAt_mul_of_pos_forward hw (fun t ht => (hR t ht).1) hw0
  have hmono : ∀ s, t₀ ≤ s → w t₀ ≤ w s := by
    intro s hs
    have hmonoOn : MonotoneOn w (Icc t₀ s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ s) ?_ ?_ ?_
      · intro u hu
        exact (hw u hu.1).continuousAt.continuousWithinAt
      · intro u hu
        have huI : u ∈ Ioo t₀ s := by simpa [interior_Icc] using hu
        exact (hw u huI.1.le).differentiableAt.differentiableWithinAt
      · intro u hu
        have huI : u ∈ Ioo t₀ s := by simpa [interior_Icc] using hu
        rw [(hw u huI.1.le).deriv]
        exact mul_nonneg (hR u huI.1.le).1.le (hwpos u huI.1.le).le
    exact hmonoOn (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have hbound : ∀ T ≥ t₀, w t₀ * (T - t₀) ≤ ∫ t in t₀..T, w t := by
    intro T hT
    have hmono_int : (∫ t in t₀..T, w t₀) ≤ ∫ t in t₀..T, w t := by
      have hcont : ContinuousOn w (Icc t₀ T) :=
        fun t ht => (hw t ht.1).continuousAt.continuousWithinAt
      refine intervalIntegral.integral_mono_on hT intervalIntegrable_const
        (hcont.intervalIntegrable_of_Icc hT) ?_
      intro t ht
      exact hmono t ht.1
    simpa [mul_comm] using hmono_int
  have hlin : Tendsto (fun T : ℝ => w t₀ * (T - t₀)) atTop atTop := by
    have h1 : Tendsto (fun T : ℝ => T - t₀) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-t₀)
          (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop)
    exact (tendsto_const_mul_atTop_of_pos hw0).2 h1
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [mem_atTop t₀] with T hT
  exact hbound T hT

/-- **Global forward existence in the Bryant region.**  Every point of the Bryant region is the
initial value of a forward integral curve of `bryantVF` which stays in the region.  This is the
existence part of the phase-plane analysis; it is proved by `bryantForwardTrajectoryExists`. -/
def BryantForwardTrajectoryExistsStatement : Prop :=
  ∀ p : State, p ∈ bryantRegion →
    ∃ γ : ℝ → State,
      γ 0 = p ∧
        (∀ t, 0 ≤ t → HasDerivAt γ (bryantVF (γ t)) t) ∧
          ∀ t, 0 ≤ t → γ t ∈ bryantRegion

/-- **Global forward existence in the Bryant region.**  Every point of the Bryant region
is the initial value of a forward integral curve of `bryantVF` which stays in the region. -/
theorem exists_forward_trajectory_of_mem_bryantRegion (p : State) (hp : p ∈ bryantRegion) :
    ∃ γ : ℝ → State,
      γ 0 = p ∧
        (∀ t, 0 ≤ t → HasDerivAt γ (bryantVF (γ t)) t) ∧
          ∀ t, 0 ≤ t → γ t ∈ bryantRegion := by
  let v : State → State := bryantVF
  have hv : ContMDiff 𝓘(ℝ, State) (𝓘(ℝ, State)).tangent 1
      (fun y : State => (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, State) State)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    unfold v bryantVF
    fun_prop
  let γ : ℝ → State := maximalIntegralCurve (I := 𝓘(ℝ, State)) v p
  let I : Set ℝ := maximalIntegralCurveInterval (I := 𝓘(ℝ, State)) v p
  have h0 : (0 : ℝ) ∈ I :=
    zero_mem_maximalIntegralCurveInterval (v := v) (x := p) hv.contMDiffAt
  have hγM : IsMIntegralCurveOn (I := 𝓘(ℝ, State)) γ v I :=
    isMIntegralCurveOn_maximalIntegralCurve (v := v) (x := p) hv
  have hγ : IsIntegralCurveOn γ (fun _ => v) I :=
    isMIntegralCurveOn_iff_isIntegralCurveOn.mp hγM
  have hIopen : IsOpen I := isOpen_maximalIntegralCurveInterval
  have hIord : I.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have hloc : ∀ t ∈ I, HasDerivAt γ (v (γ t)) t :=
    fun t ht => (hγ t ht).hasDerivAt (hIopen.mem_nhds ht)
  have hγ0 : γ 0 = p := maximalIntegralCurve_zero h0
  have hunbdd : ¬ BddAbove I := by
    by_contra hbdd
    have hb : IsLUB I (sSup I) := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha_neg, hbpos, hsub⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hb
    let y0 : ℝ := p.2
    let K : Set State := Icc (0 : ℝ) 1 ×ˢ Icc (2 : ℝ) (y0 * Real.exp (sSup I))
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hev_out : ∀ᶠ t in 𝓝[<] (sSup I), γ t ∉ K :=
      eventually_notMem_nhdsLT_maximalIntegralCurve (v := v) (x := p) hv h0 hb hK
    have hev_in : ∀ᶠ t in 𝓝[<] (sSup I), γ t ∈ K := by
      have hnear : ∀ᶠ t in 𝓝[<] (sSup I), t ∈ Ioo (0 : ℝ) (sSup I) :=
        Ioo_mem_nhdsLT hbpos
      filter_upwards [hnear] with t ht
      have htI : t ∈ I := hsub ⟨by linarith [ha_neg, ht.1], ht.2⟩
      have ht0 : 0 ≤ t := ht.1.le
      have hder : ∀ s ∈ Icc 0 t, HasDerivAt γ (v (γ s)) s := by
        intro s hs
        exact hloc s (hIord.out h0 htI ⟨hs.1, hs.2⟩)
      have hcont : ContinuousOn γ (Icc 0 t) := by
        intro s hs
        exact (hloc s (hIord.out h0 htI ⟨hs.1, hs.2⟩)).continuousAt.continuousWithinAt
      have hR : ∀ s ∈ Icc 0 t, γ s ∈ bryantRegion :=
        mapsTo_bryantRegion_of_hasDerivAt_on_Icc hder hcont (by simpa [hγ0] using hp)
      have hcont_y : ContinuousOn (fun s => (γ s).2) (Icc 0 t) :=
        (continuous_snd.comp_continuousOn hcont)
      have hder_y : ∀ s ∈ Icc 0 t,
          HasDerivAt (fun u => (γ u).2)
            ((γ s).1 * ((γ s).2 - 2 * (γ s).1)) s := by
        intro s hs
        exact hasDerivAt_snd_at (hder s hs)
      have hy0le : (γ 0).2 ≤ y0 := by
        simp [y0, hγ0]
      have hybound : ∀ s ∈ Ico 0 t,
          (γ s).1 * ((γ s).2 - 2 * (γ s).1) ≤ 1 * (γ s).2 + 0 := by
        intro s hs
        have hsR : γ s ∈ bryantRegion := hR s ⟨hs.1, hs.2.le⟩
        have hxpos : 0 < (γ s).1 := hsR.1
        have hxle : (γ s).1 ≤ 1 := le_of_lt hsR.2.1
        have h2x : 2 * (γ s).1 < (γ s).2 := hsR.2.2.1
        have hfac : 0 ≤ (γ s).1 * ((γ s).2 - 2 * (γ s).1) :=
          mul_nonneg hxpos.le (sub_nonneg.mpr h2x.le)
        nlinarith
      have hlim : ∀ x ∈ Ico 0 t, ∀ r,
          (γ x).1 * ((γ x).2 - 2 * (γ x).1) < r →
            ∃ᶠ z in 𝓝[>] x,
              (z - x)⁻¹ * ((γ z).2 - (γ x).2) < r := by
        intro x hx r hr
        exact (hder_y x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hr
      have hgr := le_gronwallBound_of_liminf_deriv_right_le
        (f := fun s => (γ s).2) (f' := fun s => (γ s).1 * ((γ s).2 - 2 * (γ s).1))
        (δ := y0) (K := 1) (ε := 0) (a := 0) (b := t)
        hcont_y hlim (by simpa using hy0le) hybound
      have hy_le : (γ t).2 ≤ y0 * Real.exp t := by
        have := hgr t ⟨ht0, le_rfl⟩
        simpa [gronwallBound_ε0, sub_zero] using this
      have hexp : Real.exp t ≤ Real.exp (sSup I) := Real.exp_le_exp.mpr ht.2.le
      have htR : γ t ∈ bryantRegion := hR t ⟨ht0, le_rfl⟩
      have hy_ub : (γ t).2 ≤ y0 * Real.exp (sSup I) := by
        have hy0pos : 0 < y0 := by
          have h2 : 2 < p.2 := bryantRegion_gt_two hp
          dsimp only [y0]
          linarith
        calc
          (γ t).2 ≤ y0 * Real.exp t := hy_le
          _ ≤ y0 * Real.exp (sSup I) := by gcongr
      exact ⟨⟨le_of_lt htR.1, le_of_lt htR.2.1⟩,
        ⟨le_of_lt (bryantRegion_gt_two htR), hy_ub⟩⟩
    obtain ⟨t, ht1, ht2⟩ := (hev_out.and hev_in).exists
    exact ht1 ht2
  have hI_unbdd : ∀ t : ℝ, 0 ≤ t → t ∈ I := by
    intro t ht
    obtain ⟨s, hsI, hts⟩ := not_bddAbove_iff.mp hunbdd t
    exact hIord.out h0 hsI ⟨ht, hts.le⟩
  refine ⟨γ, hγ0, ?_, ?_⟩
  · intro t ht
    exact hloc t (hI_unbdd t ht)
  · intro t ht
    have htI : t ∈ I := hI_unbdd t ht
    have hder : ∀ s ∈ Icc 0 t, HasDerivAt γ (v (γ s)) s := by
      intro s hs
      exact hloc s (hIord.out h0 htI ⟨hs.1, hs.2⟩)
    have hcont : ContinuousOn γ (Icc 0 t) := by
      intro s hs
      exact (hloc s (hIord.out h0 htI ⟨hs.1, hs.2⟩)).continuousAt.continuousWithinAt
    have hR : ∀ s ∈ Icc 0 t, γ s ∈ bryantRegion :=
      mapsTo_bryantRegion_of_hasDerivAt_on_Icc hder hcont (by simpa [hγ0] using hp)
    exact hR t ⟨ht, le_rfl⟩

/-- Global forward existence from an arbitrary initial time `t₀`. -/
theorem exists_forward_trajectory_from (p : State) (hp : p ∈ bryantRegion) (t₀ : ℝ) :
    ∃ γ : ℝ → State,
      γ t₀ = p ∧
        (∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t) ∧
          ∀ t, t₀ ≤ t → γ t ∈ bryantRegion := by
  obtain ⟨γ, hγ0, hγder, hγR⟩ := exists_forward_trajectory_of_mem_bryantRegion p hp
  refine ⟨fun t => γ (t - t₀), ?_, ?_, ?_⟩
  · simpa using hγ0
  · intro t ht
    have h := (hγder (t - t₀) (by linarith)).comp_sub_const t t₀
    simpa [sub_add_cancel] using h
  · intro t ht
    exact hγR (t - t₀) (by linarith)

/-- **Composition of existence, asymptotics and completeness.**  For every point `p` of the
Bryant region and every initial time `t₀`, there is a forward trajectory from `p` at `t₀`, and
that same trajectory has `x -> 0`, `y -> +infty`, and divergent `∫ w dt` for every positive
solution of `w' = x w`. -/
theorem exists_forward_trajectory_with_asymptotics (p : State) (hp : p ∈ bryantRegion)
    (t₀ : ℝ) :
    ∃ γ : ℝ → State,
      γ t₀ = p ∧
        (∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t) ∧
          (∀ t, t₀ ≤ t → γ t ∈ bryantRegion) ∧
            Tendsto (fun t => (γ t).1) atTop (𝓝 0) ∧
              Tendsto (fun t => (γ t).2) atTop atTop ∧
                ∀ w : ℝ → ℝ,
                  (∀ t, t₀ ≤ t → HasDerivAt w ((γ t).1 * w t) t) →
                    0 < w t₀ →
                      Tendsto (fun T => ∫ t in t₀..T, w t) atTop atTop := by
  obtain ⟨γ, hγ0, hγder, hγR⟩ := exists_forward_trajectory_from p hp t₀
  exact ⟨γ, hγ0, hγder, hγR,
    tendsto_fst_zero_of_mem_bryantRegion hγder hγR,
    tendsto_snd_atTop_of_mem_bryantRegion hγder hγR,
    fun w hw hw0 => tendsto_integral_atTop_of_pos_mul hγR hw hw0⟩

/-- The global forward existence statement, proved. -/
theorem bryantForwardTrajectoryExists : BryantForwardTrajectoryExistsStatement :=
  fun p hp => exists_forward_trajectory_of_mem_bryantRegion p hp

/-- The two asymptotic limits of a forward trajectory in the Bryant region, combined. -/
theorem tendsto_fst_zero_and_snd_atTop_of_mem_bryantRegion {γ : ℝ → State} {t₀ : ℝ}
    (hγ : ∀ t, t₀ ≤ t → HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, t₀ ≤ t → γ t ∈ bryantRegion) :
    Tendsto (fun t => (γ t).1) atTop (𝓝 0) ∧
      Tendsto (fun t => (γ t).2) atTop atTop :=
  ⟨tendsto_fst_zero_of_mem_bryantRegion hγ hR,
    tendsto_snd_atTop_of_mem_bryantRegion hγ hR⟩

/-- If the unstable trajectory exists, its forward asymptotics are the ones required by the
construction: `x -> 0` and `y -> +infinity`. -/
theorem unstable_trajectory_forward_limits {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF))
    (hR : ∀ t, γ t ∈ bryantRegion) :
    Tendsto (fun t => (γ t).1) atTop (𝓝 0) ∧
      Tendsto (fun t => (γ t).2) atTop atTop :=
  tendsto_fst_zero_and_snd_atTop_of_mem_bryantRegion (t₀ := 0)
    (fun t _ => hγ t) (fun t _ => hR t)

theorem tendsto_atBot_one_two_of_mem_bryantRegion {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF))
    (hR : ∀ t, t ≤ 0 → γ t ∈ bryantRegion) :
    Tendsto γ atBot (𝓝 (1, 2)) := by
  have hxanti : StrictAntiOn (fun t => (γ t).1) (Iic 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (D := Iic 0) (convex_Iic 0)
      (f' := fun s => (γ s).1 * ((γ s).1 - (γ s).2) + 1)
      ((continuous_fst : Continuous (Prod.fst : State → ℝ)).comp_continuousOn
        (fun s _ => (hγ s).continuousAt.continuousWithinAt)) ?_ ?_
    · intro s hs
      have hs' : s < 0 := by simpa [interior_Iic] using hs
      exact (hasDerivAt_fst_at (hγ s)).hasDerivWithinAt.mono interior_subset
    · intro s hs
      have hs' : s < 0 := by simpa [interior_Iic] using hs
      exact bryantRegion_deriv_fst_neg (hR s hs'.le)
  have hymono : StrictMonoOn (fun t => (γ t).2) (Iic 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (D := Iic 0) (convex_Iic 0)
      (f' := fun s => (γ s).1 * ((γ s).2 - 2 * (γ s).1))
      ((continuous_snd : Continuous (Prod.snd : State → ℝ)).comp_continuousOn
        (fun s _ => (hγ s).continuousAt.continuousWithinAt)) ?_ ?_
    · intro s hs
      have hs' : s < 0 := by simpa [interior_Iic] using hs
      exact (hasDerivAt_snd_at (hγ s)).hasDerivWithinAt.mono interior_subset
    · intro s hs
      have hs' : s < 0 := by simpa [interior_Iic] using hs
      exact bryantRegion_deriv_snd_pos (hR s hs'.le)
  let xe : ℝ → ℝ := fun t => if t ≤ 0 then (γ t).1 else (γ 0).1
  let ye : ℝ → ℝ := fun t => if t ≤ 0 then (γ t).2 else (γ 0).2
  have hxe_anti : Antitone xe := by
    intro s t hst
    dsimp only [xe]
    rcases le_or_gt t 0 with ht | ht
    · have hs : s ≤ 0 := hst.trans ht
      rw [ite_eq_left hs, ite_eq_left ht]
      rcases lt_or_eq_of_le hst with hlt | rfl
      · exact le_of_lt (hxanti hs ht hlt)
      · rfl
    · rw [ite_eq_right (not_le.mpr ht)]
      rcases le_or_gt s 0 with hs | hs
      · rw [ite_eq_left hs]
        rcases lt_or_eq_of_le hs with hslt | rfl
        · exact le_of_lt (hxanti hslt.le (le_refl 0) hslt)
        · rfl
      · rw [ite_eq_right (not_le.mpr hs)]
  have hye_mono : Monotone ye := by
    intro s t hst
    dsimp only [ye]
    rcases le_or_gt t 0 with ht | ht
    · have hs : s ≤ 0 := hst.trans ht
      rw [ite_eq_left hs, ite_eq_left ht]
      rcases lt_or_eq_of_le hst with hlt | rfl
      · exact le_of_lt (hymono hs ht hlt)
      · rfl
    · rw [ite_eq_right (not_le.mpr ht)]
      rcases le_or_gt s 0 with hs | hs
      · rw [ite_eq_left hs]
        rcases lt_or_eq_of_le hs with hslt | rfl
        · exact le_of_lt (hymono hslt.le (le_refl 0) hslt)
        · rfl
      · rw [ite_eq_right (not_le.mpr hs)]
  have hxe_pos : ∀ t, 0 < xe t := by
    intro t
    dsimp only [xe]
    split_ifs with ht
    · exact (hR t ht).1
    · exact (hR 0 le_rfl).1
  have hye_gt : ∀ t, 2 < ye t := by
    intro t
    dsimp only [ye]
    split_ifs with ht
    · exact bryantRegion_gt_two (hR t ht)
    · exact bryantRegion_gt_two (hR 0 le_rfl)
  have hxe_exists : ∃ xl, Tendsto xe atBot (𝓝 xl) := by
    rcases tendsto_atBot_of_antitone hxe_anti with hbot | hfin
    · exfalso
      have hlt : ∀ᶠ t in atBot, 1 < xe t := hbot.eventually (eventually_gt_atTop (1:ℝ))
      have hlt' : ∀ᶠ t in atBot, xe t < 1 := by
        filter_upwards [mem_atBot (0 : ℝ)] with t ht
        dsimp only [xe]
        rw [ite_eq_left ht]
        exact (hR t ht).2.1
      obtain ⟨t, ht1, ht2⟩ := (hlt.and hlt').exists
      linarith
    · exact hfin
  obtain ⟨xl, hxlim⟩ := hxe_exists
  have hye_exists : ∃ yl, Tendsto ye atBot (𝓝 yl) := by
    rcases tendsto_atBot_of_monotone hye_mono with hbot | hfin
    · exfalso
      have hlt : ∀ᶠ t in atBot, ye t < 2 := hbot.eventually (Iio_mem_atBot (2:ℝ))
      obtain ⟨t, ht⟩ := (hlt.and (Filter.Eventually.of_forall hye_gt)).exists
      linarith
    · exact hfin
  obtain ⟨yl, hylim⟩ := hye_exists
  have hγlim : Tendsto γ atBot (𝓝 (xl, yl)) := by
    have heq : γ =ᶠ[atBot] fun t => (xe t, ye t) := by
      filter_upwards [eventually_le_atBot 0] with t ht
      simp [xe, ye, ht]
    have hprod : Tendsto (fun t => (xe t, ye t)) atBot (𝓝 (xl, yl)) := by
      simpa [nhds_prod_eq] using hxlim.prodMk hylim
    exact hprod.congr' heq.symm
  have hV1 : (bryantVF (xl, yl)).1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg' : xl * (xl - yl) + 1 < 0 := by simpa [bryantVF] using hneg
      let c : ℝ := -(xl * (xl - yl) + 1) / 2
      have hc : 0 < c := by dsimp [c]; linarith
      have hV1lim : Tendsto (fun t => (bryantVF (γ t)).1) atBot
          (𝓝 (bryantVF (xl, yl)).1) := by
        have hcont : Continuous (fun p : State => (bryantVF p).1) :=
          continuous_fst.comp continuous_bryantVF
        exact (hcont.tendsto (xl, yl)).comp hγlim
      have hlt : (bryantVF (xl, yl)).1 < -c := by
        dsimp [c]
        linarith
      have hev : ∀ᶠ t in atBot, (bryantVF (γ t)).1 ≤ -c := by
        have := hV1lim.eventually (Iic_mem_nhds hlt)
        filter_upwards [this] with t ht
        exact ht
      obtain ⟨T, hT⟩ := eventually_atBot.mp hev
      have htop : Tendsto (fun t => (γ t).1) atBot atTop :=
        tendsto_atBot_atTop_of_eventually_deriv_le hc
          (fun s => hasDerivAt_fst_of_isIntegralCurve hγ s) hT
      have hlt : ∀ᶠ t in atBot, 1 < (γ t).1 :=
        htop.eventually (eventually_gt_atTop (1:ℝ))
      have hlt1 : ∀ᶠ t in atBot, (γ t).1 < 1 := by
        filter_upwards [mem_atBot (0 : ℝ)] with t ht
        exact (hR t ht).2.1
      obtain ⟨t, ht1, ht2⟩ := (hlt.and hlt1).exists
      linarith
    · have hpos' : 0 < xl * (xl - yl) + 1 := by simpa [bryantVF] using hpos
      let c : ℝ := (xl * (xl - yl) + 1) / 2
      have hc : 0 < c := by dsimp [c]; linarith
      have hV1lim : Tendsto (fun t => (bryantVF (γ t)).1) atBot
          (𝓝 (bryantVF (xl, yl)).1) := by
        have hcont : Continuous (fun p : State => (bryantVF p).1) :=
          continuous_fst.comp continuous_bryantVF
        exact (hcont.tendsto (xl, yl)).comp hγlim
      have hlt : c < (bryantVF (xl, yl)).1 := by
        dsimp [c]
        linarith
      have hev : ∀ᶠ t in atBot, c ≤ (bryantVF (γ t)).1 := by
        have := hV1lim.eventually (Ici_mem_nhds hlt)
        filter_upwards [this] with t ht
        exact ht
      obtain ⟨T, hT⟩ := eventually_atBot.mp hev
      have hbot : Tendsto (fun t => (γ t).1) atBot atBot :=
        tendsto_atBot_atBot_of_eventually_deriv_ge hc
          (fun s => hasDerivAt_fst_of_isIntegralCurve hγ s) hT
      have hneg : ∀ᶠ t in atBot, (γ t).1 < 0 :=
        hbot.eventually (Iio_mem_atBot (0 : ℝ))
      have hpos : ∀ᶠ t in atBot, 0 < (γ t).1 := by
        filter_upwards [mem_atBot (0 : ℝ)] with t ht
        exact (hR t ht).1
      obtain ⟨t, ht1, ht2⟩ := (hneg.and hpos).exists
      linarith
  have hV2 : (bryantVF (xl, yl)).2 = 0 := by
    have hybound : ∀ t, t ≤ 0 → (γ t).2 ≤ (γ 0).2 := by
      intro t ht
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact le_of_lt (hymono hlt.le (le_refl 0) hlt)
      · rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg' : xl * (yl - 2 * xl) < 0 := by simpa [bryantVF] using hneg
      let c : ℝ := -(xl * (yl - 2 * xl)) / 2
      have hc : 0 < c := by dsimp [c]; linarith
      have hV2lim : Tendsto (fun t => (bryantVF (γ t)).2) atBot
          (𝓝 (bryantVF (xl, yl)).2) := by
        have hcont : Continuous (fun p : State => (bryantVF p).2) :=
          continuous_snd.comp continuous_bryantVF
        exact (hcont.tendsto (xl, yl)).comp hγlim
      have hlt : (bryantVF (xl, yl)).2 < -c := by dsimp [c]; linarith
      have hev : ∀ᶠ t in atBot, (bryantVF (γ t)).2 ≤ -c := by
        have := hV2lim.eventually (Iic_mem_nhds hlt)
        filter_upwards [this] with t ht
        exact ht
      obtain ⟨T, hT⟩ := eventually_atBot.mp hev
      have htop : Tendsto (fun t => (γ t).2) atBot atTop :=
        tendsto_atBot_atTop_of_eventually_deriv_le hc
          (fun s => hasDerivAt_snd_of_isIntegralCurve hγ s) hT
      have hgt : ∀ᶠ t in atBot, (γ 0).2 < (γ t).2 :=
        htop.eventually (eventually_gt_atTop ((γ 0).2))
      have hle : ∀ᶠ t in atBot, (γ t).2 ≤ (γ 0).2 := by
        filter_upwards [mem_atBot (0 : ℝ)] with t ht
        exact hybound t ht
      obtain ⟨t, ht1, ht2⟩ := (hgt.and hle).exists
      linarith
    · have hpos' : 0 < xl * (yl - 2 * xl) := by simpa [bryantVF] using hpos
      let c : ℝ := (xl * (yl - 2 * xl)) / 2
      have hc : 0 < c := by dsimp [c]; linarith
      have hV2lim : Tendsto (fun t => (bryantVF (γ t)).2) atBot
          (𝓝 (bryantVF (xl, yl)).2) := by
        have hcont : Continuous (fun p : State => (bryantVF p).2) :=
          continuous_snd.comp continuous_bryantVF
        exact (hcont.tendsto (xl, yl)).comp hγlim
      have hlt : c < (bryantVF (xl, yl)).2 := by dsimp [c]; linarith
      have hev : ∀ᶠ t in atBot, c ≤ (bryantVF (γ t)).2 := by
        have := hV2lim.eventually (Ici_mem_nhds hlt)
        filter_upwards [this] with t ht
        exact ht
      obtain ⟨T, hT⟩ := eventually_atBot.mp hev
      have hbot : Tendsto (fun t => (γ t).2) atBot atBot :=
        tendsto_atBot_atBot_of_eventually_deriv_ge hc
          (fun s => hasDerivAt_snd_of_isIntegralCurve hγ s) hT
      have hlt2 : ∀ᶠ t in atBot, (γ t).2 < 2 :=
        hbot.eventually (Iio_mem_atBot (2:ℝ))
      have hgt2 : ∀ᶠ t in atBot, 2 < (γ t).2 := by
        filter_upwards [mem_atBot (0 : ℝ)] with t ht
        exact bryantRegion_gt_two (hR t ht)
      obtain ⟨t, ht1, ht2⟩ := (hlt2.and hgt2).exists
      linarith
  have hL : (xl, yl) = (1, 2) := by
    have hV0 : bryantVF (xl, yl) = (0, 0) := Prod.ext hV1 hV2
    rcases (bryantVF_eq_zero_iff _).mp hV0 with h | h
    · exact h
    · exfalso
      have hx0 : 0 ≤ xl :=
        ge_of_tendsto hxlim (Filter.Eventually.of_forall (fun t => (hxe_pos t).le))
      have hxeq : xl = -1 := congrArg Prod.fst h
      rw [hxeq] at hx0
      norm_num at hx0
  rw [hL] at hγlim
  exact hγlim


/-- **Target: the unstable trajectory.**  There is an integral curve defined for all real times,
lying in the Bryant region, and asymptotic to the saddle `(1, 2)` as `t -> -infinity`.  This is
the trajectory whose existence follows from the unstable-manifold theorem at the saddle; the
unconditional results above do not use it. -/
def BryantUnstableTrajectoryExistsStatement : Prop :=
  ∃ γ : ℝ → State,
    IsIntegralCurve γ (fun _ => bryantVF) ∧
      (∀ t, γ t ∈ bryantRegion) ∧ Tendsto γ atBot (𝓝 (1, 2))

/-- If *any* integral curve exists for all real times and lies in the Bryant region for
`t <= 0`, then the full unstable-trajectory target holds: the atBot limit is supplied by
`tendsto_atBot_one_two_of_mem_bryantRegion`, while forward invariance of the region extends
membership from `t = 0` to all `t >= 0`.  Thus the only remaining existence issue is the
backward-global trajectory, not the limit or the forward extension. -/
theorem bryantUnstableTrajectoryExists_of_backward_global
    (h : ∃ γ : ℝ → State,
      IsIntegralCurve γ (fun _ => bryantVF) ∧ ∀ t, t ≤ 0 → γ t ∈ bryantRegion) :
    BryantUnstableTrajectoryExistsStatement := by
  obtain ⟨γ, hγ, hRback⟩ := h
  refine ⟨γ, hγ, ?_, tendsto_atBot_one_two_of_mem_bryantRegion hγ hRback⟩
  intro t
  by_cases ht : t ≤ 0
  · exact hRback t ht
  · exact mapsTo_bryantRegion_of_isIntegralCurve hγ (le_of_lt (lt_of_not_ge ht))
      (hRback 0 le_rfl)

/-- **Correct statement for the opposite branch: no global forward solution.**  A global
integral curve cannot satisfy `x > 1` and `y < 2` for all `t >= 0`; the source's right-hand
trajectory is defined only up to a finite blow-up time, so the earlier formulation with
`Tendsto x (𝓝[<] T) atTop` for a globally defined `γ` was incorrectly quantified. -/
def BryantRightBranchNoGlobalStatement : Prop :=
  ∀ γ : ℝ → State,
    IsIntegralCurve γ (fun _ => bryantVF) →
      (∀ t, 0 ≤ t → 1 < (γ t).1 ∧ (γ t).2 < 2) → False

/-- A scalar ODE with `x' ≥ x² + 1` cannot have a global forward solution.  Indeed
`u = arctan x` satisfies `u' ≥ 1`, hence `u(t) ≥ u(t₀) + (t - t₀)`, which is impossible because
`arctan` is bounded above by `π/2`. -/
theorem no_global_of_deriv_ge_sq {x x' : ℝ → ℝ} {t₀ : ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t)
    (hge : ∀ t, t₀ ≤ t → x t ^ 2 + 1 ≤ x' t) : False := by
  let u : ℝ → ℝ := fun t => Real.arctan (x t)
  have hu_deriv : ∀ t, HasDerivAt u ((1 / (1 + x t ^ 2)) * x' t) t := by
    intro t
    have h := (Real.hasDerivAt_arctan (x t)).comp t (hx t)
    convert h using 1
    ext s
    rfl
  have hu_ge : ∀ t ∈ Ioi t₀, (1 : ℝ) ≤ (1 / (1 + x t ^ 2)) * x' t := by
    intro t ht
    have hpos : 0 < 1 / (1 + x t ^ 2) := by positivity
    have hxge : x t ^ 2 + 1 ≤ x' t := hge t ht.le
    have hbase : (1 / (1 + x t ^ 2)) * (x t ^ 2 + 1) = 1 := by
      field_simp
      ring
    calc
      1 = (1 / (1 + x t ^ 2)) * (x t ^ 2 + 1) := hbase.symm
      _ ≤ (1 / (1 + x t ^ 2)) * x' t := mul_le_mul_of_nonneg_left hxge hpos.le
  have hbound : ∀ t ≥ t₀, u t₀ + 1 * (t - t₀) ≤ u t :=
    le_add_of_deriv_ge (f := u) (f' := fun t => (1 / (1 + x t ^ 2)) * x' t)
      (s := t₀) (c := 1) (fun t _ => hu_deriv t) hu_ge
  let T : ℝ := t₀ + (Real.pi / 2 - u t₀) + 1
  have hT : T ≥ t₀ := by
    dsimp only [T]
    linarith [Real.arctan_lt_pi_div_two (x t₀)]
  have hle := hbound T hT
  have hlt : u T < Real.pi / 2 := Real.arctan_lt_pi_div_two (x T)
  have hcalc : u t₀ + 1 * (T - t₀) = Real.pi / 2 + 1 := by
    dsimp only [T]
    ring
  linarith

/-- The right-hand branch of the Bryant ODE cannot exist for all forward time once `y ≤ 0`:
then `x' = x (x - y) + 1 ≥ x² + 1`, so `x` blows up in finite time. -/
theorem rightBranch_not_global_of_y_nonpos {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF)) {t₀ : ℝ}
    (hx1 : ∀ t, t₀ ≤ t → 1 ≤ (γ t).1)
    (hy0 : ∀ t, t₀ ≤ t → (γ t).2 ≤ 0) : False := by
  apply no_global_of_deriv_ge_sq
    (x := fun t => (γ t).1)
    (x' := fun t => (γ t).1 * ((γ t).1 - (γ t).2) + 1) (t₀ := t₀)
  · exact hasDerivAt_fst_of_isIntegralCurve hγ
  · intro t ht
    have hx := hx1 t ht
    have hy := hy0 t ht
    have hxpos : 0 < (γ t).1 := by linarith
    have hdiff : (γ t).1 - (γ t).2 ≥ (γ t).1 := by linarith
    have hprod : (γ t).1 * ((γ t).1 - (γ t).2) ≥ (γ t).1 ^ 2 := by
      nlinarith
    nlinarith

/-- The right-hand branch cannot exist globally if `x ≥ 1` and `y - 2 x` stays strictly
negative: then `y' = x (y - 2 x) ≤ -c`, so `y` becomes nonpositive in finite time, after which
`x' ≥ x² + 1` forces finite-time blow-up. -/
theorem rightBranch_not_global_of_gap {γ : ℝ → State}
    (hγ : IsIntegralCurve γ (fun _ => bryantVF)) {t₀ c : ℝ} (hc : 0 < c)
    (hx1 : ∀ t, t₀ ≤ t → 1 ≤ (γ t).1)
    (hgap : ∀ t, t₀ ≤ t → (γ t).2 - 2 * (γ t).1 ≤ -c) : False := by
  have hy_le : ∀ t ≥ t₀, (γ t).2 ≤ (γ t₀).2 + (-c) * (t - t₀) := by
    refine le_add_of_deriv_le (f := fun t => (γ t).2)
      (f' := fun t => (γ t).1 * ((γ t).2 - 2 * (γ t).1))
      (s := t₀) (C := -c) (fun t _ => hasDerivAt_snd_of_isIntegralCurve hγ t) ?_
    intro t ht
    have hx := hx1 t ht.le
    have hg := hgap t ht.le
    have hxpos : 0 < (γ t).1 := by linarith
    have : (γ t).1 * ((γ t).2 - 2 * (γ t).1) ≤ (γ t).1 * (-c) :=
      mul_le_mul_of_nonneg_left hg hxpos.le
    have hx1c : (γ t).1 * (-c) ≤ 1 * (-c) := by
      nlinarith [hx, hc]
    linarith
  let t₁ : ℝ := max t₀ (t₀ + ((γ t₀).2 + 1) / c)
  have ht₁ : t₀ ≤ t₁ := le_max_left _ _
  have hy_nonpos : ∀ t, t₁ ≤ t → (γ t).2 ≤ 0 := by
    intro t ht
    have hle := hy_le t (ht₁.trans ht)
    have htbig : t₀ + ((γ t₀).2 + 1) / c ≤ t := (le_max_right _ _).trans ht
    have hneg : (γ t₀).2 + (-c) * (t - t₀) ≤ -1 := by
      have ht_sub : ((γ t₀).2 + 1) / c ≤ t - t₀ := by linarith [htbig]
      have hmul : (-c) * (t - t₀) ≤ (-c) * (((γ t₀).2 + 1) / c) :=
        mul_le_mul_of_nonpos_left ht_sub (by linarith : -c ≤ 0)
      have heq : (γ t₀).2 + (-c) * (((γ t₀).2 + 1) / c) = -1 := by
        field_simp [ne_of_gt hc]
        ring
      linarith
    linarith
  exact rightBranch_not_global_of_y_nonpos hγ (t₀ := t₁) (fun t ht => hx1 t (ht₁.trans ht))
    hy_nonpos

/-- The corrected right-branch statement, proved: no global forward solution stays in
`x > 1`, `y < 2`.  For such a solution `x' = (x-1)^2 + x(2-y) > 0` and
`y' = x(y-2x) < 0`; hence `x >= x(0) > 1`, `y <= y(0) < 2`, and
`(y - 2x)' = y' - 2x' < 0`, so `y - 2x <= y(0) - 2x(0) < 0`.  The gap theorem then applies. -/
theorem bryantRightBranchNoGlobal : BryantRightBranchNoGlobalStatement := by
  intro γ hγ hright
  let x0 : ℝ := (γ 0).1
  let y0 : ℝ := (γ 0).2
  have hx0 : 1 < x0 := (hright 0 le_rfl).1
  have hy0 : y0 < 2 := (hright 0 le_rfl).2
  have hc : 0 < 2 * x0 - y0 := by linarith
  have hxmono : ∀ t, 0 ≤ t → x0 ≤ (γ t).1 := by
    intro t ht
    have hder : ∀ s, 0 ≤ s →
        HasDerivAt (fun s => (γ s).1) ((γ s).1 * ((γ s).1 - (γ s).2) + 1) s :=
      fun s _ => hasDerivAt_fst_of_isIntegralCurve hγ s
    have hge : ∀ s ∈ Ioi (0 : ℝ),
        0 ≤ (γ s).1 * ((γ s).1 - (γ s).2) + 1 := by
      intro s hs
      have hx := (hright s hs.le).1
      have hy := (hright s hs.le).2
      have hform : (γ s).1 * ((γ s).1 - (γ s).2) + 1 =
          ((γ s).1 - 1) ^ 2 + (γ s).1 * (2 - (γ s).2) := by ring
      rw [hform]
      positivity
    have := le_add_of_deriv_ge
      (f := fun s => (γ s).1)
      (f' := fun s => (γ s).1 * ((γ s).1 - (γ s).2) + 1)
      (s := 0) (c := 0) hder hge t ht
    simpa [x0] using this
  have hymono : ∀ t, 0 ≤ t → (γ t).2 ≤ y0 := by
    intro t ht
    have hder : ∀ s, 0 ≤ s →
        HasDerivAt (fun s => (γ s).2) ((γ s).1 * ((γ s).2 - 2 * (γ s).1)) s :=
      fun s _ => hasDerivAt_snd_of_isIntegralCurve hγ s
    have hle : ∀ s ∈ Ioi (0 : ℝ),
        (γ s).1 * ((γ s).2 - 2 * (γ s).1) ≤ 0 := by
      intro s hs
      have hx := (hright s hs.le).1
      have hy := (hright s hs.le).2
      have hform : (γ s).1 * ((γ s).2 - 2 * (γ s).1) =
          (γ s).1 * ((γ s).2 - 2) - 2 * (γ s).1 * ((γ s).1 - 1) := by ring
      rw [hform]
      nlinarith
    have := le_add_of_deriv_le
      (f := fun s => (γ s).2)
      (f' := fun s => (γ s).1 * ((γ s).2 - 2 * (γ s).1))
      (s := 0) (C := 0) hder hle t ht
    simpa [y0] using this
  have hgap : ∀ t, 0 ≤ t → (γ t).2 - 2 * (γ t).1 ≤ -(2 * x0 - y0) := by
    intro t ht
    have hder : ∀ s, 0 ≤ s →
        HasDerivAt (fun s => (γ s).2 - 2 * (γ s).1)
          (((γ s).1 * ((γ s).2 - 2 * (γ s).1)) -
            2 * ((γ s).1 * ((γ s).1 - (γ s).2) + 1)) s := by
      intro s _
      have hx := hasDerivAt_fst_of_isIntegralCurve hγ s
      have hy := hasDerivAt_snd_of_isIntegralCurve hγ s
      have h := hy.sub (hx.const_mul 2)
      convert h using 1
    have hle : ∀ s ∈ Ioi (0 : ℝ),
        ((γ s).1 * ((γ s).2 - 2 * (γ s).1)) -
          2 * ((γ s).1 * ((γ s).1 - (γ s).2) + 1) ≤ 0 := by
      intro s hs
      have hx := (hright s hs.le).1
      have hy := (hright s hs.le).2
      have hxpos : 0 < (γ s).1 := by linarith
      have hx' : 0 < (γ s).1 * ((γ s).1 - (γ s).2) + 1 := by
        have hform : (γ s).1 * ((γ s).1 - (γ s).2) + 1 =
            ((γ s).1 - 1) ^ 2 + (γ s).1 * (2 - (γ s).2) := by ring
        rw [hform]
        positivity
      have hy' : (γ s).1 * ((γ s).2 - 2 * (γ s).1) < 0 := by
        have hform : (γ s).1 * ((γ s).2 - 2 * (γ s).1) =
            (γ s).1 * ((γ s).2 - 2) - 2 * (γ s).1 * ((γ s).1 - 1) := by ring
        rw [hform]
        nlinarith
      nlinarith
    have := le_add_of_deriv_le
      (f := fun s => (γ s).2 - 2 * (γ s).1)
      (f' := fun s => ((γ s).1 * ((γ s).2 - 2 * (γ s).1)) -
        2 * ((γ s).1 * ((γ s).1 - (γ s).2) + 1))
      (s := 0) (C := 0) hder hle t ht
    have h0 : (γ 0).2 - 2 * (γ 0).1 = y0 - 2 * x0 := by simp [x0, y0]
    simpa [h0, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  exact rightBranch_not_global_of_gap hγ hc
    (fun t ht => le_trans hx0.le (hxmono t ht)) hgap

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

open DifferentialGeometry.Analysis.ODE.GeodesicLimits

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

/-- The lower comparison line `y = 2 + 2 (1 - x)` used in the barrier-strip argument for
the unstable trajectory; it is the linearized unstable direction through the saddle `(1,2)`.
The source is the phase-plane analysis of the Bryant ODE in Chow--Knopf--Lu,
*The Ricci Flow: Techniques and Applications, Part I*, Chapter 1. -/
noncomputable def lowerBarrier (p : State) : ℝ := p.2 - 2 - 2 * (1 - p.1)
/-- The upper comparison line `y = 2 + 3 (1 - x)` used in the barrier-strip argument; it
contains the forward trajectory of the saddle into the Bryant region and keeps the strip
inside the region.  Source: Chow--Knopf--Lu, *The Ricci Flow: Techniques and Applications,
Part I*, Chapter 1, phase-plane analysis of the Bryant ODE. -/
noncomputable def upperBarrier (p : State) : ℝ := p.2 - 2 - 3 * (1 - p.1)

/-- The compact box `[1/2,1] × [2,7/2]` containing the barrier strip; it is the compact set
used in the Gronwall/compactness construction of the unstable trajectory.  The bounds are
read off from the two comparison lines of the Bryant phase-plane analysis in
Chow--Knopf--Lu, *The Ricci Flow: Techniques and Applications, Part I*, Chapter 1. -/
def box : Set State := {p | 1 / 2 ≤ p.1 ∧ p.1 ≤ 1 ∧ 2 ≤ p.2 ∧ p.2 ≤ 7 / 2}

/-- The open-ended barrier strip between `lowerBarrier` and `upperBarrier` on
`x ∈ [1/2,1)`.  It is forward invariant and lies in the Bryant region; this is the trapping
strip used to construct the unstable trajectory, following the phase-plane analysis in
Chow--Knopf--Lu, *The Ricci Flow: Techniques and Applications, Part I*, Chapter 1. -/
def strip : Set State := {p | 1 / 2 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ lowerBarrier p ∧ upperBarrier p ≤ 0}

lemma barrier_deriv_upper {p : State} (hx1 : (1 / 2 : ℝ) ≤ p.1) (hx2 : p.1 < 1)
    (hL : upperBarrier p = 0) :
    (bryantVF p).2 + 3 * (bryantVF p).1 < 0 := by
  have hy : p.2 = 2 + 3 * (1 - p.1) := by
    dsimp [upperBarrier] at hL; linarith
  have hform : (bryantVF p).2 + 3 * (bryantVF p).1 =
      (1 - p.1) * (7 * (1 - p.1) - 4) := by
    simp only [bryantVF]
    rw [hy]
    ring
  rw [hform]
  have hu0 : 0 < 1 - p.1 := by linarith
  have hu1 : 1 - p.1 ≤ 1 / 2 := by linarith
  nlinarith [hu0, hu1]

lemma barrier_deriv_lower {p : State} (hx2 : p.1 < 1)
    (hL : lowerBarrier p = 0) :
    0 < (bryantVF p).2 + 2 * (bryantVF p).1 := by
  have hy : p.2 = 2 + 2 * (1 - p.1) := by
    dsimp [lowerBarrier] at hL; linarith
  have hform : (bryantVF p).2 + 2 * (bryantVF p).1 =
      2 * (1 - p.1) ^ 2 := by
    simp only [bryantVF]
    rw [hy]
    ring
  rw [hform]
  have hu0 : 0 < 1 - p.1 := by linarith
  positivity

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma strip_subset_bryantRegion : strip ⊆ bryantRegion := by
  intro p hp
  have hx1 : (1 / 2 : ℝ) ≤ p.1 := hp.1
  have hx2 : p.1 < 1 := hp.2.1
  have hlow : 0 ≤ lowerBarrier p := hp.2.2.1
  have hupp : upperBarrier p ≤ 0 := hp.2.2.2
  have hy_low : 2 + 2 * (1 - p.1) ≤ p.2 := by
    dsimp [lowerBarrier] at hlow; linarith
  have hy_upp : p.2 ≤ 2 + 3 * (1 - p.1) := by
    dsimp [upperBarrier] at hupp; linarith
  have hxpos : 0 < p.1 := by linarith
  have h2x : 2 * p.1 < p.2 := by nlinarith
  have hK : p.1 * (p.1 - p.2) + 1 < 0 := by
    have hu : 1 - p.1 ≤ 1 / 2 := by linarith
    have hquad : p.1 * (p.1 - (2 + 2 * (1 - p.1))) + 1 =
        (1 - p.1) * (3 * (1 - p.1) - 2) := by ring
    have hle : p.1 * (p.1 - p.2) + 1 ≤
        p.1 * (p.1 - (2 + 2 * (1 - p.1))) + 1 := by
      nlinarith
    rw [hquad] at hle
    have hu0 : 0 < 1 - p.1 := by linarith
    nlinarith
  exact mem_bryantRegion_of hxpos hx2 hK

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma hasDerivAt_lowerBarrier_comp {η : ℝ → State} {v : State} {t : ℝ}
    (hη : HasDerivAt η v t) :
    HasDerivAt (fun s => lowerBarrier (η s)) (v.2 + 2 * v.1) t := by
  have h1 : HasDerivAt (fun s => (η s).1) v.1 t := hη.fst
  have h2 : HasDerivAt (fun s => (η s).2) v.2 t := hη.snd
  have h := (h2.add (h1.const_mul 2)).sub_const 4
  convert h using 1
  ext s
  dsimp [lowerBarrier]
  ring

lemma hasDerivAt_upperBarrier_comp {η : ℝ → State} {v : State} {t : ℝ}
    (hη : HasDerivAt η v t) :
    HasDerivAt (fun s => upperBarrier (η s)) (v.2 + 3 * v.1) t := by
  have h1 : HasDerivAt (fun s => (η s).1) v.1 t := hη.fst
  have h2 : HasDerivAt (fun s => (η s).2) v.2 t := hη.snd
  have h := (h2.add (h1.const_mul 3)).sub_const 5
  convert h using 1
  ext s
  dsimp [upperBarrier]
  ring

lemma lowerBarrier_nonneg_of_trajectory {η : ℝ → State} {T : ℝ}
    (hη : ∀ t ∈ Icc 0 T, HasDerivAt η (bryantVF (η t)) t)
    (hx : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) ≤ (η t).1 ∧ (η t).1 < 1)
    (h0 : 0 < lowerBarrier (η 0)) :
    ∀ t ∈ Icc 0 T, 0 ≤ lowerBarrier (η t) := by
  have hderiv : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => lowerBarrier (η s))
        ((bryantVF (η t)).2 + 2 * (bryantVF (η t)).1) t :=
    fun t ht => hasDerivAt_lowerBarrier_comp (hη t ht)
  have hzero : ∀ t ∈ Icc 0 T, lowerBarrier (η t) = 0 →
      0 < (bryantVF (η t)).2 + 2 * (bryantVF (η t)).1 := by
    intro t ht hz
    exact barrier_deriv_lower (hx t ht).2 hz
  have hpos : ∀ t ∈ Icc 0 T, 0 < lowerBarrier (η t) :=
    pos_of_forall_zero_deriv_pos hderiv hzero h0
  exact fun t ht => (hpos t ht).le

lemma upperBarrier_nonpos_of_trajectory {η : ℝ → State} {T : ℝ}
    (hη : ∀ t ∈ Icc 0 T, HasDerivAt η (bryantVF (η t)) t)
    (hx : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) ≤ (η t).1 ∧ (η t).1 < 1)
    (h0 : upperBarrier (η 0) < 0) :
    ∀ t ∈ Icc 0 T, upperBarrier (η t) ≤ 0 := by
  let g : ℝ → ℝ := fun t => -upperBarrier (η t)
  have hderiv_g : ∀ t ∈ Icc 0 T,
      HasDerivAt g (-((bryantVF (η t)).2 + 3 * (bryantVF (η t)).1)) t := by
    intro t ht
    have h := (hasDerivAt_upperBarrier_comp (hη t ht)).neg
    have h' : HasDerivAt (fun s => -upperBarrier (η s))
        (-((bryantVF (η t)).2 + 3 * (bryantVF (η t)).1)) t := by
      convert h using 1
    simpa [g] using h'
  have hzero : ∀ t ∈ Icc 0 T, g t = 0 →
      0 < -((bryantVF (η t)).2 + 3 * (bryantVF (η t)).1) := by
    intro t ht hz
    have hz' : upperBarrier (η t) = 0 := by
      dsimp [g] at hz; linarith
    have hlt := barrier_deriv_upper (hx t ht).1 (hx t ht).2 hz'
    linarith
  have h0g : 0 < g 0 := by dsimp [g]; linarith
  have hpos : ∀ t ∈ Icc 0 T, 0 < g t :=
    pos_of_forall_zero_deriv_pos hderiv_g hzero h0g
  intro t ht
  have := hpos t ht
  dsimp [g] at this
  linarith

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma strip_subset_box : strip ⊆ box := by
  intro p hp
  have hx1 : (1 / 2 : ℝ) ≤ p.1 := hp.1
  have hx2 : p.1 < 1 := hp.2.1
  have hlow : 0 ≤ lowerBarrier p := hp.2.2.1
  have hupp : upperBarrier p ≤ 0 := hp.2.2.2
  have hy_low : 2 + 2 * (1 - p.1) ≤ p.2 := by
    dsimp [lowerBarrier] at hlow; linarith
  have hy_upp : p.2 ≤ 2 + 3 * (1 - p.1) := by
    dsimp [upperBarrier] at hupp; linarith
  have hu0 : 0 < 1 - p.1 := by linarith
  have hu1 : 1 - p.1 ≤ 1 / 2 := by linarith
  refine ⟨hx1, hx2.le, ?_, ?_⟩
  · linarith
  · nlinarith

/-- The starting point `(1 - ε, 2 + (5/2) ε)` on the middle comparison line of the barrier
strip.  Starting the forward Bryant flow here produces the long trajectories whose limit
gives the unstable manifold; the construction follows the saddle analysis of
Chow--Knopf--Lu, *The Ricci Flow: Techniques and Applications, Part I*, Chapter 1. -/
noncomputable def unstableStart (ε : ℝ) : State := (1 - ε, 2 + (5 / 2) * ε)

lemma unstableStart_mem_strip {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    unstableStart ε ∈ strip := by
  have hx1 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
  have hx2 : 1 - ε < 1 := by linarith
  have hlow : 0 ≤ lowerBarrier (unstableStart ε) := by
    dsimp [lowerBarrier, unstableStart]; linarith
  have hupp : upperBarrier (unstableStart ε) ≤ 0 := by
    dsimp [upperBarrier, unstableStart]; linarith
  exact ⟨hx1, hx2, hlow, hupp⟩

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma exists_first_crossing_half {γ : ℝ → State}
    (hγ : ∀ t, 0 ≤ t → HasDerivAt γ (bryantVF (γ t)) t)
    (hR : ∀ t, 0 ≤ t → γ t ∈ bryantRegion)
    (h0 : (1 / 2 : ℝ) < (γ 0).1) :
    ∃ T : ℝ, 0 < T ∧ (γ T).1 = 1 / 2 ∧
      ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) ≤ (γ t).1 ∧ (γ t).1 < 1 := by
  have hanti : StrictAntiOn (fun t => (γ t).1) (Ici 0) :=
    strictAntiOn_fst_of_mem_bryantRegion hγ hR
  have htend : Tendsto (fun t => (γ t).1) atTop (𝓝 0) :=
    tendsto_fst_zero_of_mem_bryantRegion hγ hR
  have hev : ∀ᶠ t in atTop, (γ t).1 < 1 / 2 :=
    htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let Tbig : ℝ := max N 0
  have hTbig0 : 0 ≤ Tbig := le_max_right _ _
  have hTbigN : N ≤ Tbig := le_max_left _ _
  have hbig : (γ Tbig).1 < 1 / 2 := hN Tbig hTbigN
  have hcont : ContinuousOn (fun t => (γ t).1) (Icc 0 Tbig) := by
    intro t ht
    exact ((continuous_fst : Continuous (Prod.fst : State → ℝ)).continuousAt.comp
      (hγ t ht.1).continuousAt).continuousWithinAt
  have hmem : (1 / 2 : ℝ) ∈ Icc ((γ Tbig).1) ((γ 0).1) :=
    ⟨hbig.le, h0.le⟩
  obtain ⟨T, hTmem, hTval⟩ := intermediate_value_Icc' hTbig0 hcont hmem
  have hT0 : 0 < T := by
    rcases lt_or_eq_of_le hTmem.1 with hlt | heq
    · exact hlt
    · exfalso
      have : (γ 0).1 = 1 / 2 := by simpa [heq] using hTval
      linarith
  refine ⟨T, hT0, hTval, ?_⟩
  intro t ht
  have hxge : (1 / 2 : ℝ) ≤ (γ t).1 := by
    rw [← hTval]
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact (hanti (show t ∈ Ici (0 : ℝ) from ht.1)
        (show T ∈ Ici (0 : ℝ) from hT0.le) hlt).le
    · exact le_rfl
  have hxlt : (γ t).1 < 1 := (hR t ht.1).2.1
  exact ⟨hxge, hxlt⟩

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma half_u_le_neg_deriv_fst {p : State} (hp : p ∈ strip) :
    (1 / 2 : ℝ) * (1 - p.1) ≤ -(bryantVF p).1 := by
  have hx1 : (1 / 2 : ℝ) ≤ p.1 := hp.1
  have hx2 : p.1 < 1 := hp.2.1
  have hlow : 0 ≤ lowerBarrier p := hp.2.2.1
  have hy_low : 2 + 2 * (1 - p.1) ≤ p.2 := by
    dsimp [lowerBarrier] at hlow; linarith
  have hu0 : 0 < 1 - p.1 := by linarith
  have hu1 : 1 - p.1 ≤ 1 / 2 := by linarith
  have hK : (bryantVF p).1 ≤ (1 - p.1) * (3 * (1 - p.1) - 2) := by
    have hform : p.1 * (p.1 - (2 + 2 * (1 - p.1))) + 1 =
        (1 - p.1) * (3 * (1 - p.1) - 2) := by ring
    have hle : p.1 * (p.1 - p.2) + 1 ≤
        p.1 * (p.1 - (2 + 2 * (1 - p.1))) + 1 := by nlinarith
    simpa [bryantVF, hform] using hle
  nlinarith

lemma exp_growth_of_deriv_ge {u u' : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t)
    (hpos : ∀ t ∈ Icc 0 T, 0 < u t)
    (hge : ∀ t ∈ Icc 0 T, c * u t ≤ u' t) :
    u 0 * Real.exp (c * T) ≤ u T := by
  let g : ℝ → ℝ := fun t => Real.log (u t)
  have hgderiv : ∀ t ∈ Icc 0 T, HasDerivAt g (u' t / u t) t := by
    intro t ht
    exact (hu t ht).log (ne_of_gt (hpos t ht))
  have hcont : ContinuousOn g (Icc 0 T) :=
    fun t ht => (hgderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Icc 0 T)) := by
    intro t ht
    have htI : t ∈ Icc 0 T := interior_subset ht
    exact (hgderiv t htI).differentiableAt.differentiableWithinAt
  have hderivge : ∀ t ∈ interior (Icc 0 T), c ≤ deriv g t := by
    intro t ht
    have htI : t ∈ Icc 0 T := interior_subset ht
    rw [(hgderiv t htI).deriv]
    have hp := hpos t htI
    rw [le_div_iff₀ hp]
    simpa [mul_comm] using hge t htI
  have hgrowth' : c * (T - 0) ≤ g T - g 0 :=
    (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hcont hdiff hderivge
      0 (mem_Icc.mpr ⟨le_rfl, hT⟩) T (mem_Icc.mpr ⟨hT, le_rfl⟩) hT
  have hgrowth : g 0 + c * (T - 0) ≤ g T := by linarith
  have hexp : Real.exp (g 0 + c * (T - 0)) ≤ Real.exp (g T) :=
    Real.exp_le_exp.mpr hgrowth
  have h0 : Real.exp (g 0) = u 0 := by
    dsimp [g]
    exact Real.exp_log (hpos 0 (mem_Icc.mpr ⟨le_rfl, hT⟩))
  have hTv : Real.exp (g T) = u T := by
    dsimp [g]
    exact Real.exp_log (hpos T (mem_Icc.mpr ⟨hT, le_rfl⟩))
  rw [Real.exp_add, h0, hTv] at hexp
  simpa [mul_comm] using hexp

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma neg_deriv_fst_le_three_u {p : State} (hp : p ∈ strip) :
    -(bryantVF p).1 ≤ 3 * (1 - p.1) := by
  have hx1 : (1 / 2 : ℝ) ≤ p.1 := hp.1
  have hx2 : p.1 < 1 := hp.2.1
  have hupp : upperBarrier p ≤ 0 := hp.2.2.2
  have hy_upp : p.2 ≤ 2 + 3 * (1 - p.1) := by
    dsimp [upperBarrier] at hupp; linarith
  have hu0 : 0 < 1 - p.1 := by linarith
  have hu1 : 1 - p.1 ≤ 1 / 2 := by linarith
  have hK : (1 - p.1) * (4 * (1 - p.1) - 3) ≤ (bryantVF p).1 := by
    have hform : p.1 * (p.1 - (2 + 3 * (1 - p.1))) + 1 =
        (1 - p.1) * (4 * (1 - p.1) - 3) := by ring
    have hle : p.1 * (p.1 - (2 + 3 * (1 - p.1))) + 1 ≤
        p.1 * (p.1 - p.2) + 1 := by nlinarith
    simpa [bryantVF, hform] using hle
  nlinarith

lemma exp_bound_of_deriv_le {u u' : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t)
    (hpos : ∀ t ∈ Icc 0 T, 0 < u t)
    (hle : ∀ t ∈ Icc 0 T, u' t ≤ c * u t) :
    u T ≤ u 0 * Real.exp (c * T) := by
  let g : ℝ → ℝ := fun t => Real.log (u t)
  have hgderiv : ∀ t ∈ Icc 0 T, HasDerivAt g (u' t / u t) t := by
    intro t ht
    exact (hu t ht).log (ne_of_gt (hpos t ht))
  have hcont : ContinuousOn g (Icc 0 T) :=
    fun t ht => (hgderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Icc 0 T)) := by
    intro t ht
    have htI : t ∈ Icc 0 T := interior_subset ht
    exact (hgderiv t htI).differentiableAt.differentiableWithinAt
  have hderivle : ∀ t ∈ interior (Icc 0 T), deriv g t ≤ c := by
    intro t ht
    have htI : t ∈ Icc 0 T := interior_subset ht
    rw [(hgderiv t htI).deriv]
    have hp := hpos t htI
    rw [div_le_iff₀ hp]
    simpa [mul_comm] using hle t htI
  have hgrowth' : g T - g 0 ≤ c * (T - 0) :=
    (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le hcont hdiff hderivle
      0 (mem_Icc.mpr ⟨le_rfl, hT⟩) T (mem_Icc.mpr ⟨hT, le_rfl⟩) hT
  have hgrowth : g T ≤ g 0 + c * (T - 0) := by linarith
  have hexp : Real.exp (g T) ≤ Real.exp (g 0 + c * (T - 0)) :=
    Real.exp_le_exp.mpr hgrowth
  have h0 : Real.exp (g 0) = u 0 := by
    dsimp [g]
    exact Real.exp_log (hpos 0 (mem_Icc.mpr ⟨le_rfl, hT⟩))
  have hTv : Real.exp (g T) = u T := by
    dsimp [g]
    exact Real.exp_log (hpos T (mem_Icc.mpr ⟨hT, le_rfl⟩))
  rw [Real.exp_add, h0, hTv] at hexp
  simpa [mul_comm] using hexp

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma exists_strip_trajectory_to_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ η : ℝ → State, ∃ T : ℝ,
      0 < T ∧
      η 0 = unstableStart ε ∧
      (∀ t ∈ Icc 0 T, HasDerivAt η (bryantVF (η t)) t) ∧
      (∀ t ∈ Icc 0 T, η t ∈ strip) ∧
      (η T).1 = 1 / 2 ∧
      (1 / 3 : ℝ) * Real.log (1 / (2 * ε)) ≤ T := by
  have hpR : unstableStart ε ∈ bryantRegion :=
    strip_subset_bryantRegion (unstableStart_mem_strip hε0 hε1.le)
  obtain ⟨η, hη0, hηderiv, hηR⟩ := exists_forward_trajectory_of_mem_bryantRegion _ hpR
  have hx0 : (1 / 2 : ℝ) < (η 0).1 := by
    rw [hη0]
    dsimp [unstableStart]
    linarith
  obtain ⟨T, hT0, hTx, hxI⟩ := exists_first_crossing_half hηderiv hηR hx0
  have hηI : ∀ t ∈ Icc 0 T, HasDerivAt η (bryantVF (η t)) t :=
    fun t ht => hηderiv t ht.1
  have hηRI : ∀ t ∈ Icc 0 T, η t ∈ bryantRegion :=
    fun t ht => hηR t ht.1
  have hlow0 : 0 < lowerBarrier (η 0) := by
    rw [hη0]
    dsimp [lowerBarrier, unstableStart]
    linarith
  have hupp0 : upperBarrier (η 0) < 0 := by
    rw [hη0]
    dsimp [upperBarrier, unstableStart]
    linarith
  have hlow : ∀ t ∈ Icc 0 T, 0 ≤ lowerBarrier (η t) :=
    lowerBarrier_nonneg_of_trajectory hηI hxI hlow0
  have hupp : ∀ t ∈ Icc 0 T, upperBarrier (η t) ≤ 0 :=
    upperBarrier_nonpos_of_trajectory hηI hxI hupp0
  have hstrip : ∀ t ∈ Icc 0 T, η t ∈ strip := by
    intro t ht
    exact ⟨(hxI t ht).1, (hxI t ht).2, hlow t ht, hupp t ht⟩
  let u : ℝ → ℝ := fun t => 1 - (η t).1
  let u' : ℝ → ℝ := fun t => -(bryantVF (η t)).1
  have hu : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t := by
    intro t ht
    have h := (hηI t ht).fst
    have h' : HasDerivAt (fun s => 1 - (η s).1) (-(bryantVF (η t)).1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub h using 1
      ring
    simpa [u, u'] using h'
  have hpos : ∀ t ∈ Icc 0 T, 0 < u t := by
    intro t ht
    dsimp [u]
    have hxlt : (η t).1 < 1 := hηRI t ht |>.2.1
    linarith
  have hle : ∀ t ∈ Icc 0 T, u' t ≤ 3 * u t := by
    intro t ht
    exact neg_deriv_fst_le_three_u (hstrip t ht)
  have hgrowth : u T ≤ u 0 * Real.exp (3 * T) :=
    exp_bound_of_deriv_le hT0.le hu hpos hle
  have huT : u T = 1 / 2 := by dsimp [u]; linarith [hTx]
  have hu0 : u 0 = ε := by
    dsimp [u, unstableStart] at *
    rw [hη0]
    ring
  rw [huT, hu0] at hgrowth
  have hExp : 1 / (2 * ε) ≤ Real.exp (3 * T) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlog : Real.log (1 / (2 * ε)) ≤ 3 * T :=
    (Real.log_le_iff_le_exp (by positivity)).mpr hExp
  refine ⟨η, T, hT0, hη0, hηI, hstrip, hTx, ?_⟩
  nlinarith

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma box_eq : box = Icc (1 / 2 : ℝ) 1 ×ˢ Icc 2 (7 / 2) := by
  ext p
  rcases p with ⟨x, y⟩
  simp [box, Prod.mk_le_mk, and_assoc, and_left_comm, and_comm]

lemma convex_box : Convex ℝ box := by
  rw [box_eq]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

lemma isCompact_box : IsCompact box := by
  rw [box_eq]
  exact isCompact_Icc.prod isCompact_Icc

lemma contDiff_bryantVF : ContDiff ℝ 1 bryantVF := by
  unfold bryantVF
  fun_prop

lemma exists_lipschitz_bryantVF_box :
    ∃ K : NNReal, LipschitzOnWith K bryantVF box :=
  ContDiffOn.exists_lipschitzOnWith contDiff_bryantVF.contDiffOn
    (by norm_num) convex_box isCompact_box

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma dist_le_exp_of_same_ode_on_box {v : State → State} {f g : ℝ → State} {a b δ : ℝ} {K : NNReal}
    (hK : LipschitzOnWith K v box)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (v (f t)) t)
    (hfb : ∀ t ∈ Icc a b, f t ∈ box)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (v (g t)) t)
    (hgb : ∀ t ∈ Icc a b, g t ∈ box)
    (ha : dist (f a) (g a) ≤ δ) :
    ∀ t ∈ Icc a b, dist (f t) (g t) ≤ δ * Real.exp (K * (b - a)) := by
  have hcontf : ContinuousOn f (Icc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hmain : ∀ t ∈ Icc a b, dist (f t) (g t) ≤
      gronwallBound δ K 0 (t - a) := by
    have h := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ p => v p) (s := fun _ => box) (K := K)
      (f' := fun t => v (f t)) (g' := fun t => v (g t))
      (εf := 0) (εg := 0)
      (fun t _ => hK) hcontf
      (fun t ht => (hf t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun t _ => by simp) (fun t ht => hfb t ⟨ht.1, ht.2.le⟩)
      hcontg
      (fun t ht => (hg t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun t _ => by simp) (fun t ht => hgb t ⟨ht.1, ht.2.le⟩) ha
    simpa using h
  intro t ht
  have hle := hmain t ht
  rw [gronwallBound_ε0] at hle
  have hK0 : (0 : ℝ) ≤ K := K.2
  have ht_sub : t - a ≤ b - a := by linarith [ht.2]
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp (K * (b - a)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ht_sub hK0
  calc
    dist (f t) (g t) ≤ δ * Real.exp (K * (t - a)) := hle
    _ ≤ δ * Real.exp (K * (b - a)) := by
      exact mul_le_mul_of_nonneg_left hexp (by
        by_contra h
        have hneg : δ < 0 := lt_of_not_ge h
        have hdist0 : 0 ≤ dist (f a) (g a) := dist_nonneg
        linarith)

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

/-- The sequence `ε_n = 1/(n+3)` of distances from the saddle used for the long forward
trajectories in the compactness construction of the unstable manifold.  It is a proof device
for the Bryant phase-plane analysis of Chow--Knopf--Lu, *The Ricci Flow: Techniques and
Applications, Part I*, Chapter 1. -/
noncomputable def seqEps (n : ℕ) : ℝ := 1 / (n + 3)

lemma seqEps_pos (n : ℕ) : 0 < seqEps n := by
  dsimp [seqEps]; positivity

lemma seqEps_lt_half (n : ℕ) : seqEps n < 1 / 2 := by
  dsimp [seqEps]
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 3)]
  linarith

lemma exists_sequence :
    ∃ η : ℕ → ℝ → State, ∃ T : ℕ → ℝ,
      (∀ n, 0 < T n) ∧
      (∀ n, η n 0 = unstableStart (seqEps n)) ∧
      (∀ n t, t ∈ Icc 0 (T n) → HasDerivAt (η n) (bryantVF (η n t)) t) ∧
      (∀ n t, t ∈ Icc 0 (T n) → η n t ∈ strip) ∧
      (∀ n, (η n (T n)).1 = 1 / 2) ∧
      (∀ n, (1 / 3 : ℝ) * Real.log (1 / (2 * seqEps n)) ≤ T n) := by
  have h : ∀ n : ℕ, ∃ η : ℝ → State, ∃ T : ℝ,
      0 < T ∧ η 0 = unstableStart (seqEps n) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt η (bryantVF (η t)) t) ∧
      (∀ t ∈ Icc 0 T, η t ∈ strip) ∧
      (η T).1 = 1 / 2 ∧
      (1 / 3 : ℝ) * Real.log (1 / (2 * seqEps n)) ≤ T :=
    fun n => exists_strip_trajectory_to_half (seqEps_pos n) (seqEps_lt_half n)
  choose η T hT0 hη0 hderiv hstrip hTx hbound using h
  exact ⟨η, T, hT0, hη0, hderiv, hstrip, hTx, hbound⟩

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma exists_sequence_gamma :
    ∃ γ : ℕ → ℝ → State, ∃ T : ℕ → ℝ,
      (∀ n, 0 < T n) ∧
      (∀ n t, -T n ≤ t → t ≤ 0 → HasDerivAt (γ n) (bryantVF (γ n t)) t) ∧
      (∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ box) ∧
      (∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ strip) ∧
      (∀ n, (γ n 0).1 = 1 / 2) ∧
      (∀ n, γ n 0 ∈ strip) ∧
      (∀ n, (1 / 3 : ℝ) * Real.log (1 / (2 * seqEps n)) ≤ T n) := by
  obtain ⟨η, T, hT0, hη0, hderiv, hstrip, hTx, hbound⟩ := exists_sequence
  let γ : ℕ → ℝ → State := fun n t => η n (t + T n)
  have hγderiv : ∀ n t, -T n ≤ t → t ≤ 0 →
      HasDerivAt (γ n) (bryantVF (γ n t)) t := by
    intro n t ht0 ht1
    have hs : t + T n ∈ Icc 0 (T n) := by
      constructor <;> linarith [hT0 n]
    have h := (hderiv n (t + T n) hs).comp_add_const t (T n)
    simpa [γ] using h
  have hγbox : ∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ box := by
    intro n t ht0 ht1
    have hs : t + T n ∈ Icc 0 (T n) := by
      constructor <;> linarith [hT0 n]
    exact strip_subset_box (hstrip n (t + T n) hs)
  have hγstrip : ∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ strip := by
    intro n t ht0 ht1
    have hs : t + T n ∈ Icc 0 (T n) := by
      constructor <;> linarith [hT0 n]
    simpa [γ] using hstrip n (t + T n) hs
  have hγx : ∀ n, (γ n 0).1 = 1 / 2 := by
    intro n
    dsimp [γ]
    simpa using hTx n
  have hγstrip0 : ∀ n, γ n 0 ∈ strip := by
    intro n
    dsimp [γ]
    simpa using hstrip n (T n) ⟨(hT0 n).le, le_rfl⟩
  exact ⟨γ, T, hT0, hγderiv, hγbox, hγstrip, hγx, hγstrip0, hbound⟩

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma exists_convergent_cross_section {γ : ℕ → ℝ → State}
    (hx : ∀ n, (γ n 0).1 = 1 / 2)
    (hstrip : ∀ n, γ n 0 ∈ strip) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℝ,
      3 ≤ y ∧ y ≤ 7 / 2 ∧ Tendsto (fun k => γ (φ k) 0) atTop (𝓝 ((1 / 2 : ℝ), y)) := by
  let qy : ℕ → ℝ := fun n => (γ n 0).2
  have hqy_mem : ∀ n, qy n ∈ Icc (3 : ℝ) (7 / 2) := by
    intro n
    have hs := hstrip n
    have hlow : 0 ≤ lowerBarrier (γ n 0) := hs.2.2.1
    have hupp : upperBarrier (γ n 0) ≤ 0 := hs.2.2.2
    have hy_low : 2 + 2 * (1 - (γ n 0).1) ≤ (γ n 0).2 := by
      dsimp [lowerBarrier] at hlow; linarith
    have hy_upp : (γ n 0).2 ≤ 2 + 3 * (1 - (γ n 0).1) := by
      dsimp [upperBarrier] at hupp; linarith
    rw [hx n] at hy_low hy_upp
    exact ⟨by linarith, by linarith⟩
  obtain ⟨y, hy_mem, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (3 : ℝ) (7 / 2)) hqy_mem
  have hy : 3 ≤ y ∧ y ≤ 7 / 2 := by
    simpa [closure_Icc] using hy_mem
  refine ⟨φ, hφ, y, hy.1, hy.2, ?_⟩
  have hxconst : Tendsto (fun k => (γ (φ k) 0).1) atTop (𝓝 (1 / 2 : ℝ)) := by
    simp [hx]
  have hprod : Tendsto (fun k => ((γ (φ k) 0).1, (γ (φ k) 0).2)) atTop
      (𝓝 ((1 / 2 : ℝ), y)) := by
    simpa [nhds_prod_eq] using hxconst.prodMk hlim
  simpa [qy] using hprod

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma exists_tendstoUniformlyOn_of_cauchy {F : ℕ → ℝ → State} {T : ℝ}
    (hcont : ∀ k, ContinuousOn (F k) (Icc 0 T))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ s ∈ Icc 0 T,
      dist (F k s) (F l s) ≤ ε) :
    ∃ f : ℝ → State, TendstoUniformlyOn F f atTop (Icc 0 T) := by
  let G : ℕ → BoundedContinuousFunction (Icc (0 : ℝ) T) State := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun s : Icc (0 : ℝ) T => F k s,
        continuousOn_iff_continuous_domRestrict.mp (hcont k)⟩
  have hc : CauchySeq G := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (by positivity)
    refine ⟨N, ?_⟩
    intro k hk l hl
    have hle : dist (G k) (G l) ≤ ε / 2 := by
      rw [BoundedContinuousFunction.dist_le (by positivity)]
      intro s
      exact hN k hk l hl s s.2
    linarith
  obtain ⟨Glim, hGlim⟩ := cauchySeq_tendsto_of_complete hc
  let f : ℝ → State := fun s => if h : s ∈ Icc 0 T then Glim ⟨s, h⟩ else 0
  refine ⟨f, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdist : Tendsto (fun k => dist (G k) Glim) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hGlim
  filter_upwards [hdist.eventually (Iio_mem_nhds hε)] with k hk
  intro s hs
  have hGk : (G k) ⟨s, hs⟩ = F k s := rfl
  have hle : dist (F k s) (Glim ⟨s, hs⟩) ≤ dist (G k) Glim := by
    rw [← hGk]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := G k) (g := Glim) ⟨s, hs⟩
  have hval : f s = Glim ⟨s, hs⟩ := by
    dsimp [f]
    rw [dite_eq_left hs]
  rw [hval]
  rw [dist_comm]
  exact lt_of_le_of_lt hle hk

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma tendsto_seqEps_atTop :
    Tendsto (fun n : ℕ => (1 : ℝ) / (2 * seqEps n)) atTop atTop := by
  have h : (fun n : ℕ => (1 : ℝ) / (2 * seqEps n)) = fun n : ℕ => ((n : ℝ) + 3) / 2 := by
    funext n
    dsimp [seqEps]
    have hn : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hn]
  rw [h]
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    hnat.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3))
  exact h1.atTop_div_const (by norm_num : (0 : ℝ) < 2)

lemma tendsto_seqT_atTop {T : ℕ → ℝ}
    (hbound : ∀ n, (1 / 3 : ℝ) * Real.log (1 / (2 * seqEps n)) ≤ T n) :
    Tendsto T atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => (1 / 3 : ℝ) * Real.log (1 / (2 * seqEps n))) atTop atTop := by
    have h := Real.tendsto_log_atTop.comp tendsto_seqEps_atTop
    exact h.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  exact tendsto_atTop_mono hbound hlog

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma lipschitz_neg_bryantVF_box {K : NNReal}
    (hK : LipschitzOnWith K bryantVF box) :
    LipschitzOnWith K (fun p : State => -bryantVF p) box := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro a ha b hb
  rw [dist_eq_norm, dist_eq_norm]
  have hneg : -bryantVF a - -bryantVF b = -(bryantVF a - bryantVF b) := by abel
  rw [hneg, norm_neg]
  exact hK.dist_le_mul a ha b hb

lemma rev_cauchy_bound {γ : ℕ → ℝ → State} {T : ℕ → ℝ} {T0 : ℝ} {K : NNReal}
    (hK : LipschitzOnWith K bryantVF box)
    (hderiv : ∀ n t, -T n ≤ t → t ≤ 0 → HasDerivAt (γ n) (bryantVF (γ n t)) t)
    (hbox : ∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ box)
    {k l : ℕ} (hk : T0 ≤ T k) (hl : T0 ≤ T l) :
    ∀ s ∈ Icc 0 T0, dist (γ k (-s)) (γ l (-s)) ≤
      dist (γ k 0) (γ l 0) * Real.exp (K * T0) := by
  have hKneg := lipschitz_neg_bryantVF_box hK
  have hderiv_k : ∀ s ∈ Icc 0 T0, HasDerivAt (fun u => γ k (-u))
      (-bryantVF (γ k (-s))) s := by
    intro s hs
    have ht : -s ∈ Icc (-T k) 0 := by
      constructor <;> linarith [hs.1, hs.2, hk]
    have h := (hderiv k (-s) ht.1 ht.2).scomp s (hasDerivAt_neg' s)
    simpa [Function.comp_def] using h
  have hderiv_l : ∀ s ∈ Icc 0 T0, HasDerivAt (fun u => γ l (-u))
      (-bryantVF (γ l (-s))) s := by
    intro s hs
    have ht : -s ∈ Icc (-T l) 0 := by
      constructor <;> linarith [hs.1, hs.2, hl]
    have h := (hderiv l (-s) ht.1 ht.2).scomp s (hasDerivAt_neg' s)
    simpa [Function.comp_def] using h
  have hbox_k : ∀ s ∈ Icc 0 T0, γ k (-s) ∈ box := by
    intro s hs
    exact hbox k (-s) (by linarith [hs.1, hs.2, hk]) (by linarith [hs.1])
  have hbox_l : ∀ s ∈ Icc 0 T0, γ l (-s) ∈ box := by
    intro s hs
    exact hbox l (-s) (by linarith [hs.1, hs.2, hl]) (by linarith [hs.1])
  have h := dist_le_exp_of_same_ode_on_box (v := fun p : State => -bryantVF p) (K := K)
    hKneg hderiv_k hbox_k hderiv_l hbox_l (a := 0) (b := T0)
    (δ := dist (γ k 0) (γ l 0)) (by simp)
  simpa using h

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma cauchySeq_gamma_at {γ : ℕ → ℝ → State} {T : ℕ → ℝ} {φ : ℕ → ℕ} {qstar : State}
    {K : NNReal} (hK : LipschitzOnWith K bryantVF box)
    (hderiv : ∀ n t, -T n ≤ t → t ≤ 0 → HasDerivAt (γ n) (bryantVF (γ n t)) t)
    (hbox : ∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ box)
    (hT : Tendsto T atTop atTop) (hφ : StrictMono φ)
    (hq : Tendsto (fun k => γ (φ k) 0) atTop (𝓝 qstar))
    {t : ℝ} (ht : t ≤ 0) :
    CauchySeq (fun k => γ (φ k) t) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hexp : 0 < Real.exp (K * (-t)) := Real.exp_pos _
  have hqcauchy : CauchySeq (fun k => γ (φ k) 0) := hq.cauchySeq
  rw [Metric.cauchySeq_iff] at hqcauchy
  obtain ⟨Nq, hNq⟩ := hqcauchy (ε / Real.exp (K * (-t))) (by positivity)
  have hTφ : Tendsto (fun k => T (φ k)) atTop atTop := hT.comp hφ.tendsto_atTop
  obtain ⟨NT, hNT⟩ := eventually_atTop.mp (hTφ.eventually (eventually_ge_atTop (-t)))
  refine ⟨max Nq NT, ?_⟩
  intro k hk l hl
  have hkq : k ≥ Nq := le_trans (le_max_left _ _) hk
  have hlq : l ≥ Nq := le_trans (le_max_left _ _) hl
  have hkT : -t ≤ T (φ k) := hNT k (le_trans (le_max_right _ _) hk)
  have hlT : -t ≤ T (φ l) := hNT l (le_trans (le_max_right _ _) hl)
  have hbound := rev_cauchy_bound hK hderiv hbox hkT hlT (T0 := -t) (k := φ k) (l := φ l)
    (s := -t) ⟨by linarith, le_rfl⟩
  have hdist0 : dist (γ (φ k) 0) (γ (φ l) 0) < ε / Real.exp (K * (-t)) := hNq k hkq l hlq
  have hdist : dist (γ (φ k) (-(-t))) (γ (φ l) (-(-t))) < ε := by
    calc
      dist (γ (φ k) (-(-t))) (γ (φ l) (-(-t)))
          ≤ dist (γ (φ k) 0) (γ (φ l) 0) * Real.exp (K * (-t)) := hbound
      _ < (ε / Real.exp (K * (-t))) * Real.exp (K * (-t)) := by
        exact mul_lt_mul_of_pos_right hdist0 hexp
      _ = ε := by field_simp [ne_of_gt hexp]
  simpa using hdist

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma exists_pointwise_limit {γ : ℕ → ℝ → State} {T : ℕ → ℝ} {φ : ℕ → ℕ} {qstar : State}
    {K : NNReal} (hK : LipschitzOnWith K bryantVF box)
    (hderiv : ∀ n t, -T n ≤ t → t ≤ 0 → HasDerivAt (γ n) (bryantVF (γ n t)) t)
    (hbox : ∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ box)
    (hT : Tendsto T atTop atTop) (hφ : StrictMono φ)
    (hq : Tendsto (fun k => γ (φ k) 0) atTop (𝓝 qstar)) :
    ∃ γstar : ℝ → State,
      (∀ t ≤ 0, Tendsto (fun k => γ (φ k) t) atTop (𝓝 (γstar t))) ∧
      γstar 0 = qstar := by
  let γstar : ℝ → State := fun t =>
    if ht : t ≤ 0 then
      Classical.choose (cauchySeq_tendsto_of_complete
        (cauchySeq_gamma_at hK hderiv hbox hT hφ hq ht))
    else qstar
  have hconv : ∀ t ≤ 0, Tendsto (fun k => γ (φ k) t) atTop (𝓝 (γstar t)) := by
    intro t ht
    dsimp [γstar]
    rw [dite_eq_left ht]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete
      (cauchySeq_gamma_at hK hderiv hbox hT hφ hq ht))
  have h0 : γstar 0 = qstar := by
    have hlim := hconv 0 le_rfl
    exact tendsto_nhds_unique hlim hq
  exact ⟨γstar, hconv, h0⟩

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma exists_uniform_rev_limit {γ : ℕ → ℝ → State} {T : ℕ → ℝ} {φ : ℕ → ℕ} {qstar : State}
    {K : NNReal} (hK : LipschitzOnWith K bryantVF box)
    (hderiv : ∀ n t, -T n ≤ t → t ≤ 0 → HasDerivAt (γ n) (bryantVF (γ n t)) t)
    (hbox : ∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ box)
    (hT : Tendsto T atTop atTop) (hφ : StrictMono φ)
    (hq : Tendsto (fun k => γ (φ k) 0) atTop (𝓝 qstar))
    (T0 : ℝ) :
    ∃ N : ℕ, (∀ k, T0 ≤ T (φ (k + N))) ∧
      ∃ f : ℝ → State,
        TendstoUniformlyOn (fun k s => γ (φ (k + N)) (-s)) f atTop (Icc 0 T0) := by
  have hTφ : Tendsto (fun k => T (φ k)) atTop atTop := hT.comp hφ.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hTφ.eventually (eventually_ge_atTop T0))
  have hN' : ∀ k, T0 ≤ T (φ (k + N)) := by
    intro k
    exact hN (k + N) (Nat.le_add_left N k)
  have hq' : Tendsto (fun k => γ (φ (k + N)) 0) atTop (𝓝 qstar) := by
    simpa [Function.comp_def] using hq.comp (tendsto_add_atTop_nat N)
  have hcont : ∀ k, ContinuousOn (fun s => γ (φ (k + N)) (-s)) (Icc 0 T0) := by
    intro k
    have hder : ∀ t ∈ Icc (-T (φ (k + N))) 0,
        HasDerivAt (γ (φ (k + N))) (bryantVF (γ (φ (k + N)) t)) t := by
      intro t ht
      exact hderiv (φ (k + N)) t ht.1 ht.2
    have hcontγ : ContinuousOn (γ (φ (k + N))) (Icc (-T (φ (k + N))) 0) :=
      fun t ht => (hder t ht).continuousAt.continuousWithinAt
    have hmap : MapsTo (fun s : ℝ => -s) (Icc 0 T0) (Icc (-T (φ (k + N))) 0) := by
      intro s hs
      constructor <;> linarith [hs.1, hs.2, hN' k]
    exact hcontγ.comp continuous_neg.continuousOn hmap
  have hcauchy : ∀ ε > 0, ∃ M, ∀ k ≥ M, ∀ l ≥ M, ∀ s ∈ Icc 0 T0,
      dist (γ (φ (k + N)) (-s)) (γ (φ (l + N)) (-s)) ≤ ε := by
    intro ε hε
    have hexp : 0 < Real.exp (K * T0) := Real.exp_pos _
    have hqcauchy : CauchySeq (fun k => γ (φ (k + N)) 0) := hq'.cauchySeq
    rw [Metric.cauchySeq_iff] at hqcauchy
    obtain ⟨M, hM⟩ := hqcauchy (ε / Real.exp (K * T0)) (by positivity)
    refine ⟨M, ?_⟩
    intro k hk l hl s hs
    have hbound := rev_cauchy_bound hK hderiv hbox (T0 := T0)
      (k := φ (k + N)) (l := φ (l + N)) (hN' k) (hN' l) s hs
    have hdist0 : dist (γ (φ (k + N)) 0) (γ (φ (l + N)) 0) <
        ε / Real.exp (K * T0) := hM k hk l hl
    have hlt : dist (γ (φ (k + N)) (-s)) (γ (φ (l + N)) (-s)) < ε := by
      calc
        dist (γ (φ (k + N)) (-s)) (γ (φ (l + N)) (-s))
            ≤ dist (γ (φ (k + N)) 0) (γ (φ (l + N)) 0) * Real.exp (K * T0) := hbound
        _ < (ε / Real.exp (K * T0)) * Real.exp (K * T0) :=
          mul_lt_mul_of_pos_right hdist0 hexp
        _ = ε := by field_simp [ne_of_gt hexp]
    exact hlt.le
  obtain ⟨f, hf⟩ := exists_tendstoUniformlyOn_of_cauchy hcont hcauchy
  exact ⟨N, hN', f, hf⟩

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma hasDerivAt_rev_gamma {γ : ℝ → State} {s : ℝ}
    (h : HasDerivAt γ (bryantVF (γ (-s))) (-s)) :
    HasDerivAt (fun u => γ (-u)) (-bryantVF (γ (-s))) s := by
  have h' := HasDerivAt.scomp (x := s) h (hasDerivAt_neg' s)
  simpa [Function.comp_def] using h'

lemma exists_uniform_rev_limit_with_deriv {γ : ℕ → ℝ → State} {T : ℕ → ℝ} {φ : ℕ → ℕ}
    {qstar : State} {K : NNReal} (hK : LipschitzOnWith K bryantVF box)
    (hderiv : ∀ n t, -T n ≤ t → t ≤ 0 → HasDerivAt (γ n) (bryantVF (γ n t)) t)
    (hbox : ∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ box)
    (hT : Tendsto T atTop atTop) (hφ : StrictMono φ)
    (hq : Tendsto (fun k => γ (φ k) 0) atTop (𝓝 qstar))
    (T0 : ℝ) :
    ∃ N : ℕ, (∀ k, T0 ≤ T (φ (k + N))) ∧
      ∃ f : ℝ → State,
        TendstoUniformlyOn (fun k s => γ (φ (k + N)) (-s)) f atTop (Icc 0 T0) ∧
        ContinuousOn f (Icc 0 T0) ∧
        (∀ s ∈ Icc 0 T0, HasDerivWithinAt f (-bryantVF (f s)) (Icc 0 T0) s) := by
  obtain ⟨N, hN, f, hf⟩ := exists_uniform_rev_limit hK hderiv hbox hT hφ hq T0
  have hcontF : ∀ k, ContinuousOn (fun s => γ (φ (k + N)) (-s)) (Icc 0 T0) := by
    intro k
    have hder : ∀ t ∈ Icc (-T (φ (k + N))) 0,
        HasDerivAt (γ (φ (k + N))) (bryantVF (γ (φ (k + N)) t)) t :=
      fun t ht => hderiv (φ (k + N)) t ht.1 ht.2
    have hcontγ : ContinuousOn (γ (φ (k + N))) (Icc (-T (φ (k + N))) 0) :=
      fun t ht => (hder t ht).continuousAt.continuousWithinAt
    have hmap : MapsTo (fun s : ℝ => -s) (Icc 0 T0) (Icc (-T (φ (k + N))) 0) := by
      intro s hs
      constructor <;> linarith [hs.1, hs.2, hN k]
    exact hcontγ.comp continuous_neg.continuousOn hmap
  have hfcont : ContinuousOn f (Icc 0 T0) :=
    hf.continuousOn (Eventually.of_forall hcontF).frequently
  have hfbox : ∀ s ∈ Icc 0 T0, f s ∈ box := by
    intro s hs
    exact isCompact_box.isClosed.mem_of_tendsto (hf.tendsto_at hs)
      (Eventually.of_forall fun k => hbox (φ (k + N)) (-s)
        (by linarith [hs.1, hs.2, hN k]) (by linarith [hs.1]))
  have hderivF : ∀ k, ∀ s ∈ Icc 0 T0,
      HasDerivWithinAt (fun u => γ (φ (k + N)) (-u))
        (-bryantVF (γ (φ (k + N)) (-s))) (Icc 0 T0) s := by
    intro k s hs
    have ht : -s ∈ Icc (-T (φ (k + N))) 0 := by
      constructor <;> linarith [hs.1, hs.2, hN k]
    exact (hasDerivAt_rev_gamma (hderiv (φ (k + N)) (-s) ht.1 ht.2)).hasDerivWithinAt
  have hΨ : ContinuousOn (fun p : State => -bryantVF p) box :=
    (continuous_neg.comp contDiff_bryantVF.continuous).continuousOn
  have hderivconv : TendstoUniformlyOn
      (fun k s => -bryantVF (γ (φ (k + N)) (-s)))
      (fun s => -bryantVF (f s)) atTop (Icc 0 T0) :=
    hf.comp_continuousOn_of_isCompact isCompact_box
      (fun k s hs => hbox (φ (k + N)) (-s) (by linarith [hs.1, hs.2, hN k]) (by linarith [hs.1]))
      hfbox hΨ
  have hlim : ∀ s ∈ Icc 0 T0,
      Tendsto (fun k => γ (φ (k + N)) (-s)) atTop (𝓝 (f s)) :=
    fun s hs => hf.tendsto_at hs
  have hg'cont : ContinuousOn (fun s => -bryantVF (f s)) (Icc 0 T0) :=
    hΨ.comp hfcont hfbox
  have hfd :=
    hasDerivWithinAt_of_tendsto_of_tendstoUniformlyOn_deriv
      (f := fun k s => γ (φ (k + N)) (-s))
    (f' := fun k s => -bryantVF (γ (φ (k + N)) (-s)))
    (g := f) (g' := fun s => -bryantVF (f s))
    hderivF hlim hderivconv hg'cont
  exact ⟨N, hN, f, hf, hfcont, hfd⟩

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma gammaStar_mem_closed_strip {γ : ℕ → ℝ → State} {T : ℕ → ℝ} {φ : ℕ → ℕ}
    {γstar : ℝ → State}
    (hγstar : ∀ t ≤ 0, Tendsto (fun k => γ (φ k) t) atTop (𝓝 (γstar t)))
    (hstrip : ∀ n t, -T n ≤ t → t ≤ 0 → γ n t ∈ strip)
    (hTφ : Tendsto (fun k => T (φ k)) atTop atTop) :
    ∀ t ≤ 0, (1 / 2 : ℝ) ≤ (γstar t).1 ∧ (γstar t).1 ≤ 1 ∧
      0 ≤ lowerBarrier (γstar t) ∧ upperBarrier (γstar t) ≤ 0 := by
  intro t ht
  have hxlim : Tendsto (fun k => (γ (φ k) t).1) atTop (𝓝 (γstar t).1) :=
    (continuous_fst.tendsto (γstar t)).comp (hγstar t ht)
  have hylim : Tendsto (fun k => lowerBarrier (γ (φ k) t)) atTop
      (𝓝 (lowerBarrier (γstar t))) := by
    have hcont : Continuous lowerBarrier := by
      unfold lowerBarrier; fun_prop
    exact hcont.tendsto (γstar t) |>.comp (hγstar t ht)
  have huplim : Tendsto (fun k => upperBarrier (γ (φ k) t)) atTop
      (𝓝 (upperBarrier (γstar t))) := by
    have hcont : Continuous upperBarrier := by
      unfold upperBarrier; fun_prop
    exact hcont.tendsto (γstar t) |>.comp (hγstar t ht)
  have hevT : ∀ᶠ k in atTop, -t ≤ T (φ k) :=
    hTφ.eventually (eventually_ge_atTop (-t))
  have hx1 : (1 / 2 : ℝ) ≤ (γstar t).1 := by
    apply ge_of_tendsto hxlim
    filter_upwards [hevT] with k hk
    exact (hstrip (φ k) t (by linarith [hk]) ht).1
  have hx2 : (γstar t).1 ≤ 1 := by
    apply le_of_tendsto hxlim
    filter_upwards [hevT] with k hk
    exact (hstrip (φ k) t (by linarith [hk]) ht).2.1.le
  have hlow : 0 ≤ lowerBarrier (γstar t) := by
    apply ge_of_tendsto hylim
    filter_upwards [hevT] with k hk
    exact (hstrip (φ k) t (by linarith [hk]) ht).2.2.1
  have hupp : upperBarrier (γstar t) ≤ 0 := by
    apply le_of_tendsto huplim
    filter_upwards [hevT] with k hk
    exact (hstrip (φ k) t (by linarith [hk]) ht).2.2.2
  exact ⟨hx1, hx2, hlow, hupp⟩

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma gammaStar_hasDerivAt_of_uniform {γstar f : ℝ → State} {T0 : ℝ}
    (hagree : ∀ t ∈ Icc (-T0) 0, γstar t = f (-t))
    (hfderiv : ∀ s ∈ Icc 0 T0, HasDerivWithinAt f (-bryantVF (f s)) (Icc 0 T0) s)
    {t : ℝ} (ht1 : -T0 < t) (ht2 : t < 0) :
    HasDerivAt γstar (bryantVF (γstar t)) t := by
  have hs : -t ∈ Ioo (0 : ℝ) T0 := ⟨by linarith, by linarith⟩
  have hmem : Icc (0 : ℝ) T0 ∈ 𝓝 (-t) := Icc_mem_nhds hs.1 hs.2
  have hfd : HasDerivAt f (-bryantVF (f (-t))) (-t) :=
    (hfderiv (-t) ⟨hs.1.le, hs.2.le⟩).hasDerivAt hmem
  have hcomp := HasDerivAt.scomp (x := t) hfd (hasDerivAt_neg' t)
  have hder : HasDerivAt (fun u => f (-u)) (bryantVF (f (-t))) t := by
    convert hcomp using 1
    · funext u
      rfl
    · simp
  have heq : (fun u => f (-u)) =ᶠ[𝓝 t] γstar := by
    filter_upwards [Ioo_mem_nhds ht1 ht2] with u hu
    exact (hagree u ⟨hu.1.le, hu.2.le⟩).symm
  have h := hder.congr_of_eventuallyEq heq.symm
  have hval : f (-t) = γstar t := (hagree t ⟨ht1.le, ht2.le⟩).symm
  simpa [hval] using h

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma gammaStar_continuousOn_of_uniform {γstar f : ℝ → State} {T0 : ℝ}
    (hagree : ∀ t ∈ Icc (-T0) 0, γstar t = f (-t))
    (hfcont : ContinuousOn f (Icc 0 T0)) :
    ContinuousOn γstar (Icc (-T0) 0) := by
  have hmap : MapsTo (fun t : ℝ => -t) (Icc (-T0) 0) (Icc 0 T0) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun t => f (-t)) (Icc (-T0) 0) :=
    hfcont.comp continuous_neg.continuousOn hmap
  exact hcont.congr (fun t ht => hagree t ht)

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma box_saddle : ((1 : ℝ), (2 : ℝ)) ∈ box := by
  dsimp [box]
  norm_num

lemma bryantVF_saddle : bryantVF ((1 : ℝ), (2 : ℝ)) = 0 := by
  norm_num [bryantVF]

lemma gammaStar_ne_saddle {γstar : ℝ → State} {qstar : State} {K : NNReal}
    (hK : LipschitzOnWith K bryantVF box)
    (hcont : ∀ T0 : ℝ, ContinuousOn γstar (Icc (-T0) 0))
    (hclosed : ∀ t ≤ 0, (1 / 2 : ℝ) ≤ (γstar t).1 ∧ (γstar t).1 ≤ 1 ∧
      0 ≤ lowerBarrier (γstar t) ∧ upperBarrier (γstar t) ≤ 0)
    (hderiv : ∀ t, t < 0 → HasDerivAt γstar (bryantVF (γstar t)) t)
    (h0 : γstar 0 = qstar) (hq : qstar ≠ ((1 : ℝ), (2 : ℝ))) :
    ∀ t, t < 0 → γstar t ≠ ((1 : ℝ), (2 : ℝ)) := by
  intro t0 ht0 heq
  have hx1 : (γstar t0).1 = 1 := by rw [heq]
  have hlow := (hclosed t0 ht0.le).2.2.1
  have hupp := (hclosed t0 ht0.le).2.2.2
  have hy_ge : 2 ≤ (γstar t0).2 := by
    dsimp [lowerBarrier] at hlow
    linarith
  have hy_le : (γstar t0).2 ≤ 2 := by
    dsimp [upperBarrier] at hupp
    linarith
  have hts : γstar t0 = ((1 : ℝ), (2 : ℝ)) := by
    exact Prod.ext hx1 (le_antisymm hy_le hy_ge)
  let a : ℝ := -(1 - t0)
  have ht0I : t0 ∈ Ioo a 0 := by
    dsimp [a]
    constructor <;> linarith
  have hcont' : ContinuousOn γstar (Icc a 0) := by
    dsimp [a]
    simpa using hcont (1 - t0)
  have hderiv' : ∀ t ∈ Ioo a 0, HasDerivAt γstar (bryantVF (γstar t)) t := by
    intro t ht
    exact hderiv t ht.2
  have hbox' : ∀ t ∈ Ioo a 0, γstar t ∈ box := by
    intro t ht
    have hs := hclosed t ht.2.le
    have hlow : 2 + 2 * (1 - (γstar t).1) ≤ (γstar t).2 := by
      dsimp [lowerBarrier] at hs; linarith [hs.2.2.1]
    have hupp : (γstar t).2 ≤ 2 + 3 * (1 - (γstar t).1) := by
      dsimp [upperBarrier] at hs; linarith [hs.2.2.2]
    have hu : 1 - (γstar t).1 ≤ 1 / 2 := by linarith [hs.1]
    refine ⟨hs.1, hs.2.1, ?_, ?_⟩
    · linarith
    · nlinarith
  have hconst_deriv : ∀ t ∈ Ioo a 0,
      HasDerivAt (fun _ : ℝ => ((1 : ℝ), (2 : ℝ))) (bryantVF ((1 : ℝ), (2 : ℝ))) t := by
    intro t ht
    have h : HasDerivAt (fun _ : ℝ => ((1 : ℝ), (2 : ℝ))) ((0 : ℝ), (0 : ℝ)) t :=
      hasDerivAt_const t ((1 : ℝ), (2 : ℝ))
    simpa [bryantVF_saddle] using h
  have heqOn := ODE_solution_unique_of_mem_Icc
    (v := fun _ p => bryantVF p) (s := fun _ => box) (K := K)
    (fun t _ => hK) ht0I hcont' hderiv' hbox'
    continuous_const.continuousOn hconst_deriv
    (fun t _ => box_saddle) hts
  have h0eq : γstar 0 = ((1 : ℝ), (2 : ℝ)) :=
    heqOn ⟨by dsimp [a]; linarith, le_rfl⟩
  exact hq (h0.symm.trans h0eq)

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

lemma gammaStar_hasDerivWithinAt_Iic_zero {γstar : ℝ → State} {qstar : State}
    (hderiv : ∀ t, t < 0 → HasDerivAt γstar (bryantVF (γstar t)) t)
    (hcont : ContinuousWithinAt γstar (Iio 0) 0)
    (hγ0 : γstar 0 = qstar) :
    HasDerivWithinAt γstar (bryantVF qstar) (Iic 0) 0 := by
  apply hasDerivWithinAt_Iic_of_tendsto_deriv
    (s := Iio 0) (f := γstar) (e := bryantVF qstar)
  · intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · exact hcont
  · exact self_mem_nhdsWithin
  · have hlim : Tendsto (fun t => bryantVF (γstar t)) (𝓝[Iio (0 : ℝ)] 0) (𝓝 (bryantVF qstar)) := by
      have hγ : Tendsto γstar (𝓝[Iio (0 : ℝ)] 0) (𝓝 qstar) := by
        simpa [ContinuousWithinAt, hγ0] using hcont
      exact contDiff_bryantVF.continuous.continuousAt.tendsto.comp hγ
    have heq : (fun t => deriv γstar t) =ᶠ[𝓝[Iio (0 : ℝ)] 0] fun t => bryantVF (γstar t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hderiv t ht).deriv
    exact hlim.congr' heq.symm

end DifferentialGeometry.RicciFlow.Soliton.BryantODE

namespace DifferentialGeometry.RicciFlow.Soliton.BryantODE

theorem bryantUnstableTrajectoryExists : BryantUnstableTrajectoryExistsStatement := by
  obtain ⟨γ, T, hT0, hderiv, hbox, hstrip, hx, hstrip0, hbound⟩ := exists_sequence_gamma
  have hT : Tendsto T atTop atTop := tendsto_seqT_atTop hbound
  obtain ⟨φ, hφ, y, hy3, hy35, hq⟩ := exists_convergent_cross_section hx hstrip0
  let qstar : State := ((1 / 2 : ℝ), y)
  have hq' : Tendsto (fun k => γ (φ k) 0) atTop (𝓝 qstar) := hq
  obtain ⟨K, hK⟩ := exists_lipschitz_bryantVF_box
  obtain ⟨γstar, hγstar, hγstar0⟩ :=
    exists_pointwise_limit hK hderiv hbox hT hφ hq'
  have hTφ : Tendsto (fun k => T (φ k)) atTop atTop := hT.comp hφ.tendsto_atTop
  have hclosed := gammaStar_mem_closed_strip hγstar hstrip hTφ
  have hderiv_star : ∀ t, t < 0 → HasDerivAt γstar (bryantVF (γstar t)) t := by
    intro t ht
    let T0 : ℝ := 1 - t
    obtain ⟨N, hN, f, hf, hfcont, hfderiv⟩ :=
      exists_uniform_rev_limit_with_deriv hK hderiv hbox hT hφ hq' T0
    have hagree : ∀ u ∈ Icc (-T0) 0, γstar u = f (-u) := by
      intro u hu
      have h1 : Tendsto (fun k => γ (φ (k + N)) u) atTop (𝓝 (γstar u)) := by
        have := (hγstar u hu.2).comp (tendsto_add_atTop_nat N)
        simpa [Function.comp_def] using this
      have h2 : Tendsto (fun k => γ (φ (k + N)) u) atTop (𝓝 (f (-u))) := by
        have hmem : -u ∈ Icc (0 : ℝ) T0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have := hf.tendsto_at hmem
        simpa using this
      exact tendsto_nhds_unique h1 h2
    exact gammaStar_hasDerivAt_of_uniform hagree hfderiv (by dsimp [T0]; linarith) ht
  have hcont_star : ∀ T0 : ℝ, ContinuousOn γstar (Icc (-T0) 0) := by
    intro T0
    obtain ⟨N, hN, f, hf, hfcont, hfderiv⟩ :=
      exists_uniform_rev_limit_with_deriv hK hderiv hbox hT hφ hq' T0
    have hagree : ∀ u ∈ Icc (-T0) 0, γstar u = f (-u) := by
      intro u hu
      have h1 : Tendsto (fun k => γ (φ (k + N)) u) atTop (𝓝 (γstar u)) := by
        have := (hγstar u hu.2).comp (tendsto_add_atTop_nat N)
        simpa [Function.comp_def] using this
      have h2 : Tendsto (fun k => γ (φ (k + N)) u) atTop (𝓝 (f (-u))) := by
        have hmem : -u ∈ Icc (0 : ℝ) T0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have := hf.tendsto_at hmem
        simpa using this
      exact tendsto_nhds_unique h1 h2
    exact gammaStar_continuousOn_of_uniform hagree hfcont
  have hq_ne : qstar ≠ ((1 : ℝ), (2 : ℝ)) := by
    intro h
    have hfst := congrArg Prod.fst h
    dsimp [qstar] at hfst
    norm_num at hfst
  have hne_saddle : ∀ t, t < 0 → γstar t ≠ ((1 : ℝ), (2 : ℝ)) :=
    gammaStar_ne_saddle hK hcont_star hclosed hderiv_star hγstar0 hq_ne
  have hqR : qstar ∈ bryantRegion := by
    dsimp [qstar]
    refine mem_bryantRegion_of (by norm_num) (by norm_num) ?_
    have hKq : (1 / 2 : ℝ) * (1 / 2 - y) + 1 < 0 := by nlinarith [hy3]
    simpa using hKq
  have hR_star : ∀ t ≤ 0, γstar t ∈ bryantRegion := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      rw [hγstar0]
      exact hqR
    · have htlt : t < 0 := lt_of_le_of_ne ht ht0
      have hs := hclosed t ht
      have hxlt : (γstar t).1 < 1 := by
        by_contra hxnot
        have hx1 : (γstar t).1 = 1 := le_antisymm hs.2.1 (le_of_not_gt hxnot)
        have hlow := hs.2.2.1
        have hupp := hs.2.2.2
        have hy_ge : 2 ≤ (γstar t).2 := by
          dsimp [lowerBarrier] at hlow; linarith
        have hy_le : (γstar t).2 ≤ 2 := by
          dsimp [upperBarrier] at hupp; linarith
        have heq : γstar t = ((1 : ℝ), (2 : ℝ)) :=
          Prod.ext hx1 (le_antisymm hy_le hy_ge)
        exact hne_saddle t htlt heq
      exact strip_subset_bryantRegion ⟨hs.1, hxlt, hs.2.2.1, hs.2.2.2⟩
  have hcont_left : ContinuousWithinAt γstar (Iio 0) 0 := by
    have hc : ContinuousWithinAt γstar (Icc (-1 : ℝ) 0) 0 :=
      (hcont_star 1).continuousWithinAt (by norm_num : (0 : ℝ) ∈ Icc (-1) 0)
    have hmem : Icc (-1 : ℝ) 0 ∈ 𝓝[Iic (0 : ℝ)] 0 := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩, ?_⟩
      intro x hx
      exact ⟨hx.1.1.le, hx.2⟩
    have hc' : ContinuousWithinAt γstar (Iic 0) 0 := hc.mono_of_mem_nhdsWithin hmem
    exact hc'.mono Iio_subset_Iic_self
  have hleft : HasDerivWithinAt γstar (bryantVF qstar) (Iic 0) 0 :=
    gammaStar_hasDerivWithinAt_Iic_zero hderiv_star hcont_left hγstar0
  obtain ⟨η, hη0, hηderiv, hηR⟩ :=
    exists_forward_trajectory_of_mem_bryantRegion qstar hqR
  let γfull : ℝ → State := fun t => if t ≤ 0 then γstar t else η t
  have hγfull_deriv : ∀ t, HasDerivAt γfull (bryantVF (γfull t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have heq : γfull =ᶠ[𝓝 t] γstar := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        dsimp [γfull]
        rw [ite_eq_left hs.le]
      have h := (hderiv_star t ht).congr_of_eventuallyEq heq
      simpa [γfull, heq.eq_of_nhds] using h
    · have hleft' : HasDerivWithinAt γfull (bryantVF qstar) (Iic 0) 0 := by
        refine hleft.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with s hs
          have hs' : s ≤ 0 := hs
          dsimp [γfull]; rw [ite_eq_left hs']
        · simp [γfull]
      have hright' : HasDerivWithinAt γfull (bryantVF qstar) (Ici 0) 0 := by
        have hη : HasDerivWithinAt η (bryantVF qstar) (Ici 0) 0 := by
          have h := (hηderiv 0 le_rfl)
          simpa [hη0] using h.hasDerivWithinAt
        refine hη.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with s hs
          by_cases hs0 : s = 0
          · subst s; simp [γfull, hγstar0, hη0]
          · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            dsimp [γfull]; rw [ite_eq_right (not_le.mpr hspos)]
        · simp [γfull, hγstar0, hη0]
      have hunion := hleft'.union hright'
      have hγfull0 : γfull 0 = qstar := by
        simp [γfull, hγstar0]
      rw [← hasDerivWithinAt_univ]
      simpa only [Iic_union_Ici, hγfull0] using hunion
    · have heq : γfull =ᶠ[𝓝 t] η := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        dsimp [γfull]
        rw [ite_eq_right (not_le.mpr hs)]
      have h := (hηderiv t ht.le).congr_of_eventuallyEq heq
      simpa [γfull, heq.eq_of_nhds] using h
  have hγfull_R : ∀ t, γfull t ∈ bryantRegion := by
    intro t
    by_cases ht : t ≤ 0
    · dsimp [γfull]; rw [ite_eq_left ht]; exact hR_star t ht
    · have ht0 : 0 ≤ t := le_of_lt (lt_of_not_ge ht)
      dsimp [γfull]; rw [ite_eq_right ht]; exact hηR t ht0
  refine ⟨γfull, hγfull_deriv, hγfull_R, ?_⟩
  exact tendsto_atBot_one_two_of_mem_bryantRegion hγfull_deriv (fun t ht => hγfull_R t)

end DifferentialGeometry.RicciFlow.Soliton.BryantODE
