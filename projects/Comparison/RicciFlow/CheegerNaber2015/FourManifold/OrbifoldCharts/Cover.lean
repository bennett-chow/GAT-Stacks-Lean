import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.MarkedChart
import RicciFlow.CheegerNaber2015.FourManifold.ShellVolume.Fibers
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-! Cartesian lifts for positive-radius quotient parameters and the intrinsic metric estimate. -/
noncomputable section
open Manifold Metric Set Function
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- A nonzero Euclidean lift exists at every quotient polar parameter. -/
theorem exists_nonzero_roundShellCover_preimage (Q : RoundSphereQuotient V 3)
    (z : positiveRadius × Q.Q) : ∃ x : V, x ≠ 0 ∧ roundShellCover Q x = z := by
  have h : z ∈ openRoundShell Q 0 (z.1.val+1) := ⟨z.1.property,lt_add_one _⟩
  rw [← image_roundShellCover_openCartesianAnnulus Q le_rfl] at h
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,norm_pos_iff.mp hx.1,he⟩

/-- The Euclidean radial cover gives local smooth quotient parameters at each nonzero lift. -/
theorem isLocalDiffeomorphAt_roundShellCover (Q : RoundSphereQuotient V 3) {x : V} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 4) J ∞ (roundShellCover Q) x := by
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    puncturedFourSpace.isOpen hx (roundShellCover_smooth Q)
  let D := mfderiv (𝓡 4) J (roundShellCover Q) x
  have hnorm (v : V) : (smoothConeMetric Q.gQuot).inner _ (D v) (D v) = ‖v‖ ^ 2 := by
    have h := DFunLike.congr_fun (DFunLike.congr_fun
      (pullbackMetricCoefficients_roundShellCover Q hx) v) v
    exact h.trans (real_inner_self_eq_norm_sq v)
  have hi : Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have h := hnorm v
    rw [hv,map_zero] at h
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h.symm)
  have hd : Module.finrank ℝ V = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod]
  exact ⟨(D.toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv,rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    {Q : RoundSphereQuotient V 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {a b ε : ℝ}
    {P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

theorem IsInwardQuotientChart.cartesian_bilinear (h : IsInwardQuotientChart g p Q a b ε P)
    {x : V} (hx : x ≠ 0) (hs : roundShellCover Q x ∈ P.source) (v w : V) :
    |pullbackMetricCoefficients g (P ∘ roundShellCover Q) x v w - ⟪v,w⟫_ℝ| ≤ ε * ‖v‖ * ‖w‖ := by
  let G := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
  let T := G x - cartesianFlatMetric
  have hT : ‖T‖ ≤ ε := (le_add_of_nonneg_right
    (mul_nonneg (norm_nonneg x) (norm_nonneg (fderiv ℝ G x)))).trans (h.cartesian x hx hs)
  exact ((T v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg v))) (norm_nonneg w))

/-- The full-domain Cartesian estimate descends to the normalized bilinear error on the
actual quotient cone. This also applies outside the specified interval of captured radii. -/
theorem IsInwardQuotientChart.metric (h : IsInwardQuotientChart g p Q a b ε P) :
    IsRoundShellMetricApproximation Q g P ε := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := exists_nonzero_roundShellCover_preimage Q z
  let f := roundShellCover Q
  let D := mfderiv (𝓡 4) J f x
  let q := smoothConeMetric Q.gQuot
  have hD : Surjective D :=
    ((isLocalDiffeomorphAt_roundShellCover Q hx).mfderivToContinuousLinearEquiv
      (by simp)).surjective
  have he (u v : V) : q.inner (roundShellCover Q x) (D u) (D v) = ⟪u,v⟫_ℝ :=
    DFunLike.congr_fun (DFunLike.congr_fun (pullbackMetricCoefficients_roundShellCover Q hx) u) v
  have hn (v : V) : Real.sqrt (q.inner (roundShellCover Q x) (D v) (D v)) = ‖v‖ := by
    rw [he v v,real_inner_self_eq_norm_sq v,Real.sqrt_sq (norm_nonneg v)]
  intro u v
  obtain ⟨w,rfl⟩ := hD u
  obtain ⟨t,rfl⟩ := hD v
  change |_ - q.inner _ _ _| ≤ ε * Real.sqrt (q.inner _ _ _) * Real.sqrt (q.inner _ _ _)
  rw [he w t,hn w,hn t]
  have hb := h.cartesian_bilinear hx hz w t
  change |g.inner ((P ∘ f) x) (mfderiv (𝓡 4) (𝓡 4) (P ∘ f) x w)
    (mfderiv (𝓡 4) (𝓡 4) (P ∘ f) x t) - _| ≤ _ at hb
  rw [mfderiv_comp x (P.mdifferentiableAt (by simp) hz)
    ((isLocalDiffeomorphAt_roundShellCover Q hx).mdifferentiableAt (by simp))] at hb
  exact hb

end DifferentialGeometry.FourManifold
