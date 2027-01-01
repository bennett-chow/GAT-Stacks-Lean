/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MatrixHarnack
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.PeriodicComparison

/-!
# The two squares and the first contact in Hamilton's matrix Harnack proof

The pointwise geometric heat identity is evaluated on smooth test fields that
extend arbitrary data at one regular spacetime point. The final calculations
use the cigar times a line at Cartesian radius one and time zero.
-/

noncomputable section

open Bundle Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators Topology

namespace RicciFlow.HamiltonMatrixPositivity

/-- A positive semidefinite matrix block admits skew Gram factors. Its entire
four-term reaction is their nonnegative Gram reaction on every skew test. -/
theorem reaction_square_of_positive_block {ι : Type*} [Fintype ι]
    {K : ι → ι → ι → ι → ℝ} {P : ι → ι → ι → ℝ} {M : ι → ι → ℝ}
    (hpair : ∀ a b c d, K a b c d = K c d a b)
    (hskew : ∀ a b c d, K a b c d = -K b a c d)
    (hP : ∀ a b c, P a b c = -P b a c) (hM : ∀ a b, M a b = M b a)
    (hpos : hamiltonBlockPSD K P M) :
    ∃ (m : ℕ) (Y : Fin m → ι → ι → ℝ) (X : Fin m → ι → ℝ),
      (∀ r a b, Y r a b = -Y r b a) ∧ K = hamiltonGramK Y ∧
      P = hamiltonGramP Y X ∧ M = hamiltonGramM X ∧
      ∀ (U : ι → ι → ℝ) (W : ι → ℝ), (∀ a b, U a b = -U b a) →
        hamiltonBlockJ K P M U W = hamiltonGramReaction Y X U W ∧
          0 ≤ hamiltonBlockJ K P M U W := by
  obtain ⟨m, Y, X, hY, rfl, rfl, rfl⟩ :=
    (hamiltonBlockPSD_iff_exists_gram_factorization hpair hskew hP hM).mp hpos
  exact ⟨m, Y, X, hY, rfl, rfl, rfl, fun U W hU ↦
    ⟨hamiltonBlockJ_eq_gram_reaction Y X U W hY hU,
      hamiltonBlockJ_nonneg_of_gram Y X U W hY hU⟩⟩

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Contract all three Harnack coefficient tensors with the smooth test fields,
using the time-dependent metric and the sectional ordering of curvature. -/
def testValue [CompleteSpace E] [T2Space M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (b : ℝ)
    (U : ℝ → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : ℝ → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (s : ℝ) (y : M) : ℝ :=
  inner0S (I := I) (S.base.metric s) y 4
      (Tensor0SField.domDomCongr ∞ curvatureSlotSwap (S.base.rm04 s) y)
      ((U s y).product (U s y)) +
    2 * inner0S (I := I) (S.base.metric s) y 3 (hamiltonPField (I := I) (S.base.metric s) y)
      ((U s y).product (W s y)) +
    inner0S (I := I) (S.base.metric s) y 2
      (hamiltonMOriginField (I := I) b s (S.base.metric s) y) ((W s y).product (W s y))

set_option maxHeartbeats 800000 in
-- Elaborating both forms of the geometric scalar heat operator reduces nested tensor contractions.
/-- Extend any pair supplied at one regular event. The actual scalar test has
heat operator exactly J plus the squared second block, and hence at least J. -/
theorem geometric_test_heat [CompleteSpace E] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (S.base.metric clock.time).inner x (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0)
    (U₀ : HamiltonHarnackTwoForm (TangentSpace I x)) (W₀ : StrongDual ℝ (TangentSpace I x)) :
    let t := clock.time
    let K := fun a b c d ↦ S.base.rm04 t x
      (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))
    let P := fun a b c ↦ hamiltonPField (I := I) (S.base.metric t) x
      (vec3 (I := I) (basis a) (basis b) (basis c))
    let M' := fun a b ↦ hamiltonMOriginField (I := I) clock.origin t (S.base.metric t) x
      (vec2 (I := I) (basis a) (basis b))
    let u := fun a b ↦ U₀ ![basis a, basis b]
    let w := fun a ↦ W₀ (basis a)
    ∃ (U : ℝ → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
      (W : ℝ → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1),
      U t x = U₀.toTensor0S ∧ (∀ v, W t x (fun _ : Fin 1 ↦ v) = W₀ v) ∧
        let q := testValue (I := I) S clock.origin U W
        let heat := deriv (fun s : ℝ ↦ q s x) t -
          laplacianAt (I := I) (flowG (I := I) S) t (q t) x
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧
          heat = hamiltonBlockJ K P M' u w + hamiltonBlockSigmaSquare K P u w ∧
          hamiltonBlockJ K P M' u w ≤ heat := by
  obtain ⟨U, W, hU, hW, htime, hheat⟩ :=
    hamilton_harnack_block_exact_evolution (I := I) S hS clock ht x basis horth U₀ W₀
  refine ⟨U, W, hU, hW, htime.differentiableAt, hheat, ?_⟩
  refine le_trans ?_ hheat.symm.le
  apply le_add_of_nonneg_right
  unfold hamiltonBlockSigmaSquare
  positivity

/-- A one-sided time minimum and an interior spatial minimum give the two
opposing derivative signs for the smooth scalar test at first contact. -/
theorem first_contact_heat_nonpositive
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (hmc : IsMetricCompatible (I := I) cov g)
    (z : ℝ → M → ℝ) (t : ℝ) (x : M)
    (ht : DifferentiableAt ℝ (fun s ↦ z s x) t) (hleft : ∀ᶠ s in 𝓝[<] t, z t x ≤ z s x)
    (hmin : IsLocalMin (z t) x) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (z t) x)
    (hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (z t) y)
    (hgrad : MDiffAt (T% fun y : M ↦ gradientFun (I := I) g (z t) y) x) :
    deriv (fun s ↦ z s x) t ≤ 0 ∧ 0 ≤ laplacian (I := I) cov g (z t) x ∧
      deriv (fun s ↦ z s x) t - laplacian (I := I) cov g (z t) x ≤ 0 := by
  have htime := deriv_nonpos_of_eventually_le_left ht hleft
  have hspace := laplacian_nonneg_at_spatial_min_of_metricCompatible
    (I := I) cov g hmc hmin hf hnear hgrad
  exact ⟨htime, hspace, sub_nonpos.mpr (htime.trans hspace)⟩

end Geometry

/-- The two strictly positive barrier coefficients force a positive increment
on every nonzero pair of norms, including tests with either block zero. -/
theorem barrier_strict_push {σ C φ ψ Lφ ψ' u w : ℝ} (hσ : 0 < σ)
    (hφ : C * φ < Lφ) (hψ : C * ψ ≤ φ) (hψ' : C * ψ < ψ') (huw : u ≠ 0 ∨ w ≠ 0) :
    0 < ((Lφ - C * φ) / σ + (φ - C * ψ) / σ ^ 2) * w ^ 2 + (ψ' - C * ψ) * u ^ 2 := by
  have hW := add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr hφ) hσ)
    (div_nonneg (sub_nonneg.mpr hψ) (sq_nonneg σ))
  have hU := sub_pos.mpr hψ'
  rcases huw with hu | hw
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hW.le (sq_nonneg _))
      (mul_pos hU (sq_pos_of_ne_zero hu))
  · exact add_pos_of_pos_of_nonneg (mul_pos hW (sq_pos_of_ne_zero hw))
      (mul_nonneg hU.le (sq_nonneg _))

/-- Hamilton's matrix restricted to W = w e² and U₁₂ = u/2 on the cigar
at radius one and time zero, with elapsed time σ. -/
def cigarBlock (σ w u : ℝ) : ℝ := (u - Real.sqrt 2 * w) ^ 2 + w ^ 2 / (2 * σ)

/-- The parametrized finite ellipses are genuine level-one curves. At finite
time the zero set is the origin, and the ancient zero set is an entire line. -/
theorem cigar_matrix_level_curve {σ : ℝ} (hσ : 0 < σ) (θ w u : ℝ) :
    (let a := Real.sqrt (2 * σ) * Real.cos θ
     cigarBlock σ a (Real.sqrt 2 * a + Real.sin θ) = 1) ∧
    (cigarBlock σ w u = 0 ↔ w = 0 ∧ u = 0) ∧
    ((u - Real.sqrt 2 * w) ^ 2 = 0 ↔ u = Real.sqrt 2 * w) := by
  have hroot := Real.sq_sqrt (by positivity : 0 ≤ 2 * σ)
  constructor
  · dsimp only [cigarBlock]
    rw [add_sub_cancel_left, mul_pow, hroot, mul_div_cancel_left₀ _ (by positivity)]
    exact Real.sin_sq_add_cos_sq θ
  constructor
  · constructor
    · intro hz
      change (u - Real.sqrt 2 * w) ^ 2 + w ^ 2 / (2 * σ) = 0 at hz
      have hsum := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).mp hz
      have hw : w = 0 := by simpa [div_eq_zero_iff, hσ.ne'] using hsum.2
      exact ⟨hw, by simpa [hw] using hsum.1⟩
    · rintro ⟨rfl, rfl⟩
      simp [cigarBlock]
  · simp [sub_eq_zero]

/-- The two nonzero clock contributions in the spatial trace recover the
finite scalar parabola at every radial test speed on Figure 8.9. -/
theorem cigar_matrix_trace_slice {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    2 * (cigarBlock σ 1 (v / Real.sqrt 2) + 1 / (2 * σ)) = (v - 2) ^ 2 + 2 / σ := by
  have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  unfold cigarBlock
  field_simp [hne, hσ.ne']
  rw [hroot]
  ring

end RicciFlow.HamiltonMatrixPositivity
