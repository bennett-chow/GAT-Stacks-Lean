import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KL70C1Neck_O48
/-
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TruncatedNeckScalar

/-!
# A neck clock in distance-to-end units

A strong neck already has a genuine time interval in scalar units. If its
scalar multiplied by squared physical length is at most 2A, that interval
contains [−1/(2A),0] in the new time. The cylinder scalar profile is
1-Lipschitz in its positive terminal scalar at every nonpositive time.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff

namespace RicciFlow.Book.ConeMark

/-- Scalar at time s≤0 of a shrinking round cylinder with terminal scalar A. -/
def cylinderScalar (A s : ℝ) := A / (1 - A * s)

/-- At each earlier time the scalar profile contracts errors in the terminal scalar. -/
theorem cylinder_scalar_lipschitz {A μ s : ℝ} (hA : 0 ≤ A) (hμ : 0 ≤ μ) (hs : s ≤ 0) :
    |cylinderScalar μ s - cylinderScalar A s| ≤ |μ - A| := by
  have h1 : 1 ≤ 1 - μ * s := by linarith only [mul_nonpos_of_nonneg_of_nonpos hμ hs]
  have h2 : 1 ≤ 1 - A * s := by linarith only [mul_nonpos_of_nonneg_of_nonpos hA hs]
  have h1p : 0 < 1 - μ * s := lt_of_lt_of_le zero_lt_one h1
  have h2p : 0 < 1 - A * s := lt_of_lt_of_le zero_lt_one h2
  have heq : cylinderScalar μ s - cylinderScalar A s = (μ - A) / ((1 - μ * s) * (1 - A * s)) := by
    unfold cylinderScalar
    rw [div_sub_div _ _ h1p.ne' h2p.ne']
    congr 1
    ring
  rw [heq, abs_div, abs_of_pos (mul_pos h1p h2p)]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le h1 h2)

/-- A common time interval after converting from scalar units to distance units. -/
theorem common_clock {μ A s : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hupper : μ ≤ 2 * A)
    (hs : s ∈ Icc (-1 / (2 * A)) 0) : s * μ ∈ Icc (-1 : ℝ) 0 := by
  refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg hs.2 hμ.le⟩
  have h := (div_le_iff₀ (by positivity : 0 < 2 * A)).mp hs.1
  exact h.trans (mul_le_mul_of_nonpos_left hupper hs.2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
  {D : RealTimeInterval}
  {S : SolutionOn (I := ThreeModel) (M := M) D} {T eps : ℝ} {x : M}

/-- A genuine strong neck carries every physical time in the indicated
distance-normalized interval. The stage's actual carrier appears in the conclusion. -/
theorem time_in_strong_neck (N : StrongNeck S eps x T) {ℓ A s : ℝ} (hℓ : 0 < ℓ) (hA : 0 < A)
    (hupper : S.scalar T x * ℓ ^ 2 ≤ 2 * A) (hs : s ∈ Icc (-1 / (2 * A)) 0) :
    s * (S.scalar T x * ℓ ^ 2) ∈ Icc (-1 : ℝ) 0 ∧ T + s * ℓ ^ 2 ∈ D.carrier := by
  have hc := common_clock (mul_pos N.Q_pos (sq_pos_of_pos hℓ)) hA hupper hs
  refine ⟨hc, N.time_domain ⟨?_, ?_⟩⟩
  · have hlo : -(S.scalar T x)⁻¹ ≤ s * ℓ ^ 2 := by
      rw [← one_div, ← neg_div]
      apply (div_le_iff₀ N.Q_pos).mpr
      simpa only [mul_left_comm, mul_comm, mul_assoc] using hc.1
    nlinarith
  · linarith only [mul_nonpos_of_nonpos_of_nonneg hs.2 (sq_nonneg ℓ)]

/-- Scalar comparison in units ℓ takes the cylinder profile with terminal
value μ = Qℓ². A further finite change of terminal value costs at most |μ−A|. -/
theorem transfer_cylinder_error {Q ℓ A s R e : ℝ} (hQ : 0 < Q) (hℓ : 0 < ℓ) (hA : 0 < A)
    (hs : s ≤ 0) (herr : |Q⁻¹ * R - (1 - s * (Q * ℓ ^ 2))⁻¹| ≤ e) :
    |ℓ ^ 2 * R - cylinderScalar A s| ≤ (Q * ℓ ^ 2)*e + |Q * ℓ ^ 2 - A| := by
  let μ := Q * ℓ ^ 2
  have hμ : 0 < μ := mul_pos hQ (sq_pos_of_pos hℓ)
  have hdiff : ℓ ^ 2 * R - cylinderScalar μ s = μ * (Q⁻¹ * R - (1 - s * μ)⁻¹) := by
    dsimp only [μ,cylinderScalar]
    rw [show s * (Q * ℓ ^ 2) = Q * ℓ ^ 2*s by ring]
    field_simp [hQ.ne']
  have first : |ℓ ^ 2 * R - cylinderScalar μ s| ≤ μ * e := by
    rw [hdiff,abs_mul,abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left herr hμ.le
  exact (abs_sub_le _ (cylinderScalar μ s) _).trans
    (add_le_add first (cylinder_scalar_lipschitz hA.le hμ.le hs))

end RicciFlow.Book.ConeMark

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.ConeMark

section OneNeck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
  [T2Space M] {D : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := M) D}
  {T eps : ℝ} {x : M}

/-- On every point of the genuine neck chart and every time in a common
distance-normalized interval, the original stage obeys the cylinder law with
a quantified scalar error. -/
theorem strong_chart_in_distance_time (N : StrongNeck S eps x T) {ℓ A : ℝ}
    (hℓ : 0 < ℓ) (hA : 0 < A) (hupper : S.scalar T x * ℓ ^ 2 ≤ 2 * A)
    (s : ℝ) (hs : s ∈ Icc (-1 / (2 * A)) 0) :
    T + s * ℓ ^ 2 ∈ D.carrier ∧
    ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹,
      |ℓ ^ 2 * S.scalar (T + s * ℓ ^ 2) (N.map z) - cylinderScalar A s| ≤
        (S.scalar T x * ℓ ^ 2) * (2400 * eps) + |S.scalar T x * ℓ ^ 2 - A| := by
  obtain ⟨hw, ht⟩ := time_in_strong_neck N hℓ hA hupper hs
  refine ⟨ht, ?_⟩
  intro z hz
  have hn := GC.LongTime.Ch12.strongNeck_scalar_sub_le_O48 N hw z hz
  have heq : s * (S.scalar T x * ℓ ^ 2) / S.scalar T x = s * ℓ ^ 2 := by
    apply (div_eq_iff N.Q_pos.ne').mpr
    ring
  rw [heq] at hn
  exact transfer_cylinder_error N.Q_pos hℓ hA hs.2 hn

end OneNeck

section Family

universe u
variable (M : ℕ → Type u) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace ThreeSpace (M n)]
  [∀ n, IsManifold ThreeModel ∞ (M n)] [∀ n, T2Space (M n)]
  (D : ℕ → RealTimeInterval) (S : ∀ n, SolutionOn (I := ThreeModel) (M := M n) (D n))
  (T ℓ eps : ℕ → ℝ) (x : ∀ n, M n)

/-- If the selected original physical points carry strong necks of improving
accuracy, the scalar law converges uniformly in time and in every point of
each neck chart. The whole time interval is in the actual stage carrier. -/
theorem uniform_law_of_improving_strong_necks {A : ℝ} (hA : 0 < A) (hℓ : ∀ n, 0 < ℓ n)
    (hμ : Tendsto (fun n => (S n).scalar (T n) (x n) * (ℓ n) ^ 2) atTop (𝓝 A))
    (heps : Tendsto eps atTop (𝓝 0))
    (hnecks : ∀ᶠ n in atTop, Nonempty (StrongNeck (S n) (eps n) (x n) (T n))) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∃ N : StrongNeck (S n) (eps n) (x n) (T n),
      ∀ s ∈ Icc (-1 / (2 * A)) 0, T n + s * (ℓ n) ^ 2 ∈ (D n).carrier ∧
      ∀ z ∈ univ ×ˢ Ioo (-(eps n)⁻¹) (eps n)⁻¹,
        |(ℓ n) ^ 2 * (S n).scalar (T n + s * (ℓ n) ^ 2) (N.map z) - cylinderScalar A s| < η := by
  intro η hη
  let μ := fun n => (S n).scalar (T n) (x n) * (ℓ n) ^ 2
  have herr : Tendsto (fun n => μ n * (2400 * eps n) + |μ n - A|) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self, abs_zero, add_zero] using
      (hμ.mul (heps.const_mul 2400)).add ((hμ.sub_const A).abs)
  filter_upwards [herr.eventually (eventually_lt_nhds hη),
    hμ.eventually (eventually_lt_nhds (by linarith : A < 2 * A)), hnecks] with n hsmall high hN
  let N := hN.some
  refine ⟨N, fun s hs => ?_⟩
  have near := strong_chart_in_distance_time N (hℓ n) hA high.le s hs
  exact ⟨near.1, fun z hz => (near.2 z hz).trans_lt hsmall⟩

end Family

end RicciFlow.Book.ConeMark
