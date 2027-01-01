import RicciFlow.CheegerNaber2015.FourManifold.RadialFlow.Homothety

/-! A common smooth radial dilation group for every marked subannulus with two-sided buffer. -/
noncomputable section
open Set Manifold Filter Bundle Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Analysis.ODE Geometry.Operator
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {Y : Type*} [MetricSpace Y] {b : Y}

/-- A global smooth action whose restriction to an entire prescribed band is the true
radial dilation, including its generating field and the spatial homothety. Bounds are
given for squared ambient distance. -/
structure RadialDilation (S : SmoothRadialRegion b) (a c : ℝ) where
  flow : letI := S.atlas; ℝ → (puncturedFourBall b ≃ₘ⟮𝓡 4, 𝓡 4⟯ puncturedFourBall b)
  smooth : letI := S.atlas; ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
    (fun p : ℝ × puncturedFourBall b => flow p.1 p.2)
  zero : ∀ x, flow 0 x = x
  add : ∀ s t x, flow (s + t) x = flow t (flow s x)
  radial : ∀ x t, radialPotential b x ∈ Icc a c →
    Real.exp (2 * t) * radialPotential b x ∈ Icc a c →
    radialPotential b (flow t x) = Real.exp (2 * t) * radialPotential b x
  pairing : letI := S.atlas; letI := S.manifold; ∀ x t, radialPotential b x ∈ Icc a c →
    Real.exp (2 * t) * radialPotential b x ∈ Icc a c → ∀ v w : TangentSpace (𝓡 4) x,
    S.metric.inner (flow t x) (mfderiv (𝓡 4) (𝓡 4) (flow t) x v)
      (mfderiv (𝓡 4) (𝓡 4) (flow t) x w) = Real.exp (2 * t) * S.metric.inner x v w
  velocity : letI := S.atlas; letI := S.manifold; ∀ x t, radialPotential b (flow t x) ∈ Icc a c →
    HasMFDerivAt 𝓘(ℝ) (𝓡 4) (fun s => flow s x) t ((1 : ℝ →L[ℝ] ℝ).smulRight
      ((1 / 2 : ℝ) • gradFun S.metric (radialPotential b) (flow t x)))

/-- Every compact band in a true smooth marked radial region admits a common complete
smooth family realizing the exact dilation law on that band. -/
theorem SmoothRadialRegion.nonempty_radialDilation [ProperSpace Y]
    (S : SmoothRadialRegion b) {a c : ℝ} (ha : 0 < a) (hc : c < 16) :
    Nonempty (RadialDilation S a c) := by
  let := S.atlas
  let := S.manifold
  obtain ⟨β,X,hβ,hone,_,hX,H⟩ := S.exists_radial_cutoff ha hc
  let F := curveAtDiffeomorph X X.contMDiff H
  have h := S.flow_metric_homothety hβ ha.le hc.le hone X hX H
  refine ⟨⟨F,contMDiff_curveAt X X.contMDiff H,curveAt_zero X H,
    fun s t x => curveAt_add X (X.contMDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)) H x s t,
    fun x t hx ht => (h x t 0 0 hx ht).1,fun x t hx ht v w => (h x t v w hx ht).2,?_⟩⟩
  intro x t ht
  have hh := curveAt_integralCurve X H x t
  have he : β (radialPotential b (F t x)) = 1 :=
    (eventually_nhdsSet_iff_forall.mp hone _ ht).self_of_nhds
  change HasMFDerivAt 𝓘(ℝ) (𝓡 4) (fun s => F s x) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X (F t x))) at hh
  rw [hX,he] at hh
  exact hh

end DifferentialGeometry.FourManifold
