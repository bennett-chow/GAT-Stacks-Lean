import RicciFlow.CheegerNaber2015.FourManifold.RadialFlow.Scalar
import RicciFlow.CheegerNaber2015.FourManifold.RadialFlow.Variation

/-! Exact spatial homothety of the radial flow between any pair of radii on the plateau. -/
noncomputable section
open Set Manifold Filter Bundle Function MeasureTheory
open scoped Manifold ContDiff Topology Interval
namespace DifferentialGeometry.FourManifold
open Analysis.ODE Geometry.Operator PDE.DeTurck
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {Y : Type*} [MetricSpace Y] {b : Y}

/-- A scalar satisfying the dilation equation on a signed time interval is exponential there. -/
theorem eq_exp_mul_of_radial_deriv {P : ℝ → ℝ} {t : ℝ}
    (hP : ∀ s ∈ uIcc 0 t, HasDerivAt P (2 * P s) s) : P t = Real.exp (2 * t) * P 0 := by
  let A := fun s => Real.exp (-(2 * s)) * P s
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt A 0 s := by
    convert ((((hasDerivAt_id s).const_mul 2).neg.exp).mul (hP s hs)) using 1
    · funext z
      rfl
    · dsimp
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
  have he : Real.exp (-(2 * t)) * P t = P 0 := by
    simpa [A,sub_eq_zero] using hi.symm
  have hh := congrArg (Real.exp (2 * t) * ·) he
  rwa [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hh

/-- Between points on the plateau the spatial differential of the flow scales the metric
by the square of its radial dilation factor. Both endpoints and both time directions are allowed. -/
theorem SmoothRadialRegion.flow_metric_homothety (S : SmoothRadialRegion b)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 16)
    (hone : β =ᶠ[𝓝ˢ (Icc a c)] 1) :
    letI := S.atlas
    letI := S.manifold
    ∀ (X : Cₛ^∞⟮𝓡 4; E, (TangentSpace (𝓡 4) : puncturedFourBall b → Type _)⟯)
      (_hX : ∀ x, X x = (β (radialPotential b x) / 2) • gradFun S.metric (radialPotential b) x)
      (H : ∀ x, ∃ γ : ℝ → puncturedFourBall b, γ 0 = x ∧ IsMIntegralCurve γ X)
      (x : puncturedFourBall b) (t : ℝ) (v w : TangentSpace (𝓡 4) x),
      radialPotential b x ∈ Icc a c → Real.exp (2 * t) * radialPotential b x ∈ Icc a c →
      let F := curveAtDiffeomorph X X.contMDiff H
      radialPotential b (F t x) = Real.exp (2 * t) * radialPotential b x ∧
        S.metric.inner (F t x) (mfderiv (𝓡 4) (𝓡 4) (F t) x v) (mfderiv (𝓡 4) (𝓡 4) (F t) x w) =
          Real.exp (2 * t) * S.metric.inner x v w := by
  let := S.atlas
  let := S.manifold
  intro X hX H x t v w hx ht
  let f := radialPotential b
  let F := curveAtDiffeomorph X X.contMDiff H
  let P := fun s => S.metric.inner (F s x) (mfderiv (𝓡 4) (𝓡 4) (F s) x v)
    (mfderiv (𝓡 4) (𝓡 4) (F s) x w)
  have hmon : Monotone (fun s : ℝ => Real.exp (2 * s) * f x) := by
    intro u z huz
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  have hrange : ∀ s ∈ uIcc 0 t, Real.exp (2 * s) * f x ∈ Icc a c := fun s hs =>
    uIcc_subset_Icc (by simpa [f] using hx) ht (hmon.mapsTo_uIcc hs)
  have hr (s : ℝ) (hs : s ∈ uIcc 0 t) : f (F s x) = Real.exp (2 * s) * f x :=
    S.radialPotential_curveAt hβ ha hc hone X hX H x s
      (fun u hu => hrange u (uIcc_subset_uIcc_left hs hu))
  refine ⟨hr t right_mem_uIcc,?_⟩
  have hP (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt P (2 * P s) s := by
    let z := F s x
    have hz : f z ∈ Icc a c := (hr s hs).symm ▸ hrange s hs
    have he := eventually_nhdsSet_iff_forall.mp hone (f z) hz
    have hit := S.smooth.continuous.continuousAt.preimage_mem_nhds he
    have hnear : ∀ᶠ y in 𝓝 z, X y = (1 / 2 : ℝ) • gradFun S.metric f y := by
      filter_upwards [hit] with y hy
      rw [hX,show β (f y) = 1 from hy]
    have hh := hasDerivAt_curveAt_metric_pairing S.metric X H x v w s
    change HasDerivAt P (lieDerivMetric S.metric X z (mfderiv (𝓡 4) (𝓡 4) (F s) x v)
      (mfderiv (𝓡 4) (𝓡 4) (F s) x w)) s at hh
    rw [lieDerivMetric_eq_twice_of_radial_germ S.metric S.smooth X z hnear (S.hessian_eq z)] at hh
    exact hh
  have he := eq_exp_mul_of_radial_deriv hP
  have hz : P 0 = S.metric.inner x v w := by
    dsimp only [P,F]
    rw [curveAtDiffeomorph_zero]
    simp
    rfl
  exact he.trans (congrArg (Real.exp (2 * t) * ·) hz)

end DifferentialGeometry.FourManifold
