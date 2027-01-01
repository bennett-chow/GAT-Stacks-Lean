/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.QuotientDiffeo
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.QuotientIntegral
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetricDescent
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-! # The order of the link group from original Riemannian area -/

noncomputable section
open Set Function Manifold Metric MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [NeZero n]
local notation "S" => sphere (0:E) 1

/-- The free orthogonal group acts simply transitively on each fiber of the quotient map. -/
theorem round_quotient_fiber_encard (D : RoundSphereQuotient E n) (q : D.Q) :
    {x : S | D.proj x = q}.encard = Nat.card D.Γ := by
  classical
  obtain ⟨u,rfl⟩ := D.proj_surjective q
  let f (γ : D.Γ) : {x : S | D.proj x = D.proj u} :=
    ⟨sphereDiffeo (n := n) (D.ρ γ) u,D.proj_smul γ u⟩
  have hinj : Injective f := by
    intro γ δ hh
    have h := congrArg (fun z : {x : S | D.proj x = D.proj u} => z.val.val) hh
    change D.ρ γ u.val = D.ρ δ u.val at h
    apply inv_mul_eq_one.mp
    apply D.action_free _ u
    apply Subtype.ext
    change D.ρ (γ⁻¹*δ) u.val = u.val
    rw [map_mul,map_inv]
    change (D.ρ γ).symm (D.ρ δ u.val) = u.val
    rw [← h,(D.ρ γ).symm_apply_apply]
  have hsurj : Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨γ,hγ⟩ := D.proj_eq_imp u x hx.symm
    exact ⟨γ,Subtype.ext hγ⟩
  change ENat.card {x : S | D.proj x = D.proj u} = _
  rw [← ENat.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩),ENat.card_eq_coe_natCard]

/-- The differential of the quotient projection is invertible at every point. -/
theorem round_quotient_local_diffeomorph (D : RoundSphereQuotient E n) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ D.proj := by
  intro x
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ x) D.proj_smooth.contMDiffOn
  let A := mfderiv (𝓡 n) (𝓡 n) D.proj x
  have hinj : Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv'
    have he := D.gQuot_inner_proj x v v
    change A v = 0 at hv
    change D.gQuot.inner _ (A v) (A v) = _ at he
    rw [hv,map_zero] at he
    exact ((roundMetric (n := n) (E := E)).pos x v hv').ne' (by simpa using he.symm)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) rfl).mp hinj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv,rfl⟩

/-- Exact area ratio between the smooth quotient and the round covering sphere. -/
theorem round_area_eq_card_mul_quotient (D : RoundSphereQuotient E n) :
    riemannianVolumeMeasure (𝓡 n) S (roundMetric (n := n) (E := E)) univ =
      (Nat.card D.Γ : ℝ≥0∞) * riemannianVolumeMeasure (𝓡 n) D.Q D.gQuot univ := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : MeasurableSpace D.Q := borel D.Q
  let : BorelSpace D.Q := ⟨rfl⟩
  let hp := round_quotient_local_diffeomorph D
  have hmetric : localPullMetric D.gQuot D.proj hp = roundMetric (n := n) (E := E) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner,D.gQuot_inner_proj]
  have he := lintegral_finite_metric_cover (roundMetric (n := n) (E := E)) D.gQuot hp hmetric
    (Nat.card D.Γ) (round_quotient_fiber_encard D) (fun _ => 1) measurable_const
  simpa only [lintegral_const,one_mul,borelMetricVolume_apply] using he

/-- A fixed positive link-volume lower bound supplies a common integer group-order bound
before choosing the quotient. -/
theorem exists_order_bound_of_link_volume {v : ℝ} (hv : 0 < v) :
    ∃ N : ℕ, ∀ D : RoundSphereQuotient E n,
      v ≤ (riemannianVolumeMeasure (𝓡 n) D.Q D.gQuot).real univ → Nat.card D.Γ ≤ N := by
  let V := (riemannianVolumeMeasure (𝓡 n) S (roundMetric (n := n) (E := E))).real univ
  refine ⟨⌈V/v⌉₊,?_⟩
  intro D hvol
  have he := congrArg ENNReal.toReal (round_area_eq_card_mul_quotient D)
  change V = _ at he
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at he
  have hh : (Nat.card D.Γ : ℝ) ≤ V/v := (le_div_iff₀ hv).mpr
    ((mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg _)).trans_eq he.symm)
  exact_mod_cast hh.trans (Nat.le_ceil _)

end DifferentialGeometry.FourManifold
