/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Topology.FirstExit
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

/-!
# Compact Riemannian balls from uniformly compact small neighborhoods

Finite propagation along short C1 paths turns uniformly compact small
neighborhoods into compactness of a given finite-radius closed ball. The
normal-window corollary uses compact closed `2*ρ` balls obtained from the
strictly larger `4*ρ` window. Neither result assumes global completeness,
connectedness, sigma compactness, or positive dimension.
-/

noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem isCompact_riemannianClosedBallOf_add_of_compact_neighborhoods
    (g : SmoothRiemannianMetric I M) (p : M) {R ρ : ℝ}
    (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hc : IsCompact (riemannianClosedBallOf g p R))
    (hlocal : ∀ x ∈ riemannianClosedBallOf g p R,
      IsCompact (riemannianClosedBallOf g x (2 * ρ))) :
    IsCompact (riemannianClosedBallOf g p (R + ρ)) := by
  classical
  let U : M → Set M := fun x => riemannianBallOf g x (ρ / 2)
  have hU (x : M) : IsOpen (U x) :=
    isOpen_lt (Riemannian.continuous_riemannianEDist g x) continuous_const
  have hcover : riemannianClosedBallOf g p R ⊆
      ⋃ x ∈ riemannianClosedBallOf g p R, U x := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    change riemannianEDistOf g x x < ENNReal.ofReal (ρ / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨C, hCsub, hCfinite, hCcover⟩ := hc.elim_finite_subcover_image
    (fun x _ => hU x) hcover
  have hbig : IsCompact (⋃ x ∈ C, riemannianClosedBallOf g x (2 * ρ)) :=
    hCfinite.isCompact_biUnion fun x hx => hlocal x (hCsub hx)
  apply hbig.of_isClosed_subset (isClosed_riemannianClosedBallOf g p (R + ρ))
  intro q hq
  by_cases hqR : q ∈ riemannianClosedBallOf g p R
  · obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp (hCcover hqR)
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    exact hqx.le.trans (ENNReal.ofReal_le_ofReal (by linarith : ρ / 2 ≤ 2 * ρ))
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hshort : riemannianEDist I p q < ENNReal.ofReal (R + 5 * ρ / 4) := by
    change riemannianEDistOf g p q < ENNReal.ofReal (R + 5 * ρ / 4)
    exact hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨γ, hγ0, hγ1, hγ, hlength⟩ := exists_lt_of_riemannianEDist_lt hshort
  have hpR : p ∈ riemannianClosedBallOf g p R := by
    change riemannianEDistOf g p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le
  obtain ⟨t, ht, _, hfront⟩ := exists_first_exit_frontier_of_mem
    (isClosed_riemannianClosedBallOf g p R) zero_lt_one hγ.continuousOn
    (hγ0 ▸ hpR) (hγ1 ▸ hqR)
  have htR : γ t ∈ riemannianClosedBallOf g p R :=
    (isClosed_riemannianClosedBallOf g p R).closure_eq ▸ frontier_subset_closure hfront
  have hleft : ENNReal.ofReal R ≤ pathELength I γ 0 t := by
    have h := riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl ht.2.le)) hγ0 rfl ht.1
    change riemannianEDistOf g p (γ t) ≤ pathELength I γ 0 t at h
    rwa [riemannianEDistOf_eq_of_mem_frontier_riemannianClosedBallOf g p hfront] at h
  have hright : riemannianEDistOf g (γ t) q ≤ pathELength I γ t 1 :=
    riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl hγ1 ht.2.le
  have htail : riemannianEDistOf g (γ t) q < ENNReal.ofReal (5 * ρ / 4) := by
    by_contra hnot
    have htotal := add_le_add hleft ((le_of_not_gt hnot).trans hright)
    rw [pathELength_add ht.1 ht.2.le,
      ← ENNReal.ofReal_add hR (by positivity : 0 ≤ 5 * ρ / 4)] at htotal
    exact (not_lt_of_ge htotal) hlength
  obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hCcover htR)
  refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
  calc
    riemannianEDistOf g x q
        ≤ riemannianEDistOf g x (γ t) + riemannianEDistOf g (γ t) q :=
      riemannianEDistOf_triangle g x (γ t) q
    _ ≤ ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (5 * ρ / 4) :=
      add_le_add htx.le htail.le
    _ = ENNReal.ofReal (7 * ρ / 4) := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ρ / 2) (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (2 * ρ) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Uniform compact neighborhoods on an original finite-radius closed ball
make that ball compact. Only Riemannian path distance and finite propagation
are used; no global completeness or connectedness hypothesis is introduced. -/
theorem isCompact_riemannianClosedBallOf_of_uniform_local_compactness
    (g : SmoothRiemannianMetric I M) (p : M) {R ρ : ℝ}
    (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hlocal : ∀ x ∈ riemannianClosedBallOf g p R,
      IsCompact (riemannianClosedBallOf g x (2 * ρ))) :
    IsCompact (riemannianClosedBallOf g p R) := by
  have hpR : p ∈ riemannianClosedBallOf g p R := by
    change riemannianEDistOf g p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le
  have hzero : IsCompact (riemannianClosedBallOf g p 0) :=
    (hlocal p hpR).of_isClosed_subset (isClosed_riemannianClosedBallOf g p 0)
      (riemannianClosedBallOf_mono g p (by positivity : (0 : ℝ) ≤ 2 * ρ))
  let a : ℕ → ℝ := fun n => min ((n : ℝ) * ρ) R
  have ha0 (n : ℕ) : 0 ≤ a n := le_min (by positivity) hR
  have haR (n : ℕ) : a n ≤ R := min_le_right _ _
  have hasucc (n : ℕ) : a (n + 1) ≤ a n + ρ := by
    dsimp only [a]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    by_cases hn : (n : ℝ) * ρ ≤ R
    · rw [min_eq_left hn]
      exact min_le_left _ _
    · rw [min_eq_right (le_of_not_ge hn)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right hρ.le)
  have hc (n : ℕ) : IsCompact (riemannianClosedBallOf g p (a n)) := by
    induction n with
    | zero => simpa only [a, Nat.cast_zero, zero_mul, min_eq_left hR] using hzero
    | succ n ih =>
        have hstep := isCompact_riemannianClosedBallOf_add_of_compact_neighborhoods
          g p (ha0 n) hρ ih
          (fun x hx => hlocal x (riemannianClosedBallOf_mono g p (haR n) hx))
        exact hstep.of_isClosed_subset (isClosed_riemannianClosedBallOf g p (a (n + 1)))
          (riemannianClosedBallOf_mono g p (hasucc n))
  obtain ⟨N, hN⟩ := exists_nat_gt (R / ρ)
  have hNR : R ≤ (N : ℝ) * ρ := ((div_lt_iff₀ hρ).mp hN).le
  simpa only [a, min_eq_right hNR] using hc N

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The actual uniform normal neighborhoods make every closed ball strictly
inside the interior-center window compact, including the original unit ball.
The compact local `2*rho` input comes from the strict outer `4*rho` window. -/
theorem isCompact_riemannianClosedBallOf_of_uniform_normal_window
    (g : SmoothRiemannianMetric I M) (p : M) {K ι R : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ x ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g x)
    (hsec : ∀ x ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2)
    (hR : 0 ≤ R) (hRlt : R < 3 / 2) :
    IsCompact (riemannianClosedBallOf g p R) := by
  obtain ⟨hρ, _, hwindow⟩ := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  apply Geometry.Metric.isCompact_riemannianClosedBallOf_of_uniform_local_compactness
    g p hR hρ
  intro x hx
  have hx' : x ∈ riemannianBallOf g p (3 / 2) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3 / 2)).mpr hRlt)
  exact (hwindow x hx').2.1

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
