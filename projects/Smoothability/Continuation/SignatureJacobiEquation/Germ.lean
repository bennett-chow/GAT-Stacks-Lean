import Continuation.SignatureJacobiEquation.Variation

/-! Germ invariance for the original derivative and Jacobi equation. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open CovariantDerivativeAlong AlongCurve
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem chartRep_congr_curve
    {γ γ' : ℝ → M}
    (V : ∀ s : ℝ, TangentSpace I (γ s))
    (V' : ∀ s : ℝ, TangentSpace I (γ' s)) {t : ℝ}
    (hγ : γ =ᶠ[𝓝 t] γ')
    (hV : ∀ᶠ s in 𝓝 t, (V s : E) = (V' s : E)) :
    chartRepAt (I := I) γ V t =ᶠ[𝓝 t] chartRepAt (I := I) γ' V' t := by
  have hfoot : γ t = γ' t := hγ.eq_of_nhds
  have hkey : ∀ (x y : M), x = y →
      ∀ (v : TangentSpace I x) (v' : TangentSpace I y),
        (v : E) = (v' : E) →
        (trivializationAt E (TangentSpace I) (γ' t)).continuousLinearMapAt ℝ x v =
          (trivializationAt E (TangentSpace I) (γ' t)).continuousLinearMapAt ℝ y v' := by
    intro x y hxy
    subst hxy
    intro v v' hvv'
    have hvv : v = v' := hvv'
    rw [hvv]
  filter_upwards [hγ, hV] with s hsγ hsV
  rw [chartRepAt_apply, chartRepAt_apply, hfoot]
  exact hkey _ _ hsγ _ _ hsV

theorem covDerivAlong_congr_curve
    (g : SmoothRiemannianMetric I M) {γ γ' : ℝ → M}
    (V : ∀ s : ℝ, TangentSpace I (γ s))
    (V' : ∀ s : ℝ, TangentSpace I (γ' s)) {t : ℝ}
    (hγ : γ =ᶠ[𝓝 t] γ')
    (hV : ∀ᶠ s in 𝓝 t, (V s : E) = (V' s : E)) :
    (covDerivAlong (I := I) g γ V t : E) =
      (covDerivAlong (I := I) g γ' V' t : E) := by
  have hfoot : γ t = γ' t := hγ.eq_of_nhds
  have hcurve : chartCurve (I := I) (γ' t) γ =ᶠ[𝓝 t]
      chartCurve (I := I) (γ' t) γ' := by
    filter_upwards [hγ] with s hs
    simp only [chartCurve_def]
    rw [hs]
  have hrep : chartRepAt (I := I) γ V t =ᶠ[𝓝 t]
      chartRepAt (I := I) γ' V' t :=
    chartRep_congr_curve (I := I) V V' hγ hV
  rw [covDerivAlong_def, covDerivAlong_def]
  rw [show (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t) =
        (trivializationAt E (TangentSpace I) (γ' t)).symmL ℝ (γ' t) from by
      rw [hfoot]]
  rw [show γ t = γ' t from hfoot]
  congr 1
  rw [chartCovDerivAlong_def, chartCovDerivAlong_def]
  rw [hrep.deriv_eq, hrep.eq_of_nhds, hcurve.deriv_eq, hcurve.eq_of_nhds]


namespace Variation
variable [I.Boundaryless] [T2Space M]

theorem IsJacobiAt.congr_of_eventuallyEq
    {g : SmoothRiemannianMetric I M} {γ γ' : ℝ → M}
    {J : ∀ s, TangentSpace I (γ s)} {J' : ∀ s, TangentSpace I (γ' s)} {t : ℝ}
    (hjac : IsJacobiAt (I := I) g γ J t)
    (hfield : (fun s => (TotalSpace.mk' E (γ s) (J s) : TangentBundle I M)) =ᶠ[𝓝 t]
      (fun s => (TotalSpace.mk' E (γ' s) (J' s) : TangentBundle I M))) :
    IsJacobiAt (I := I) g γ' J' t := by
  have hγ : γ =ᶠ[𝓝 t] γ' := by
    filter_upwards [hfield] with s hs
    exact congrArg TotalSpace.proj hs
  have hJ : (fun s => (J s : E)) =ᶠ[𝓝 t] (fun s => (J' s : E)) := by
    filter_upwards [hfield] with s hs
    exact congrArg (fun z : TangentBundle I M => (z.snd : E)) hs
  let D : ∀ s, TangentSpace I (γ s) := fun s => covDerivAlong (I := I) g γ J s
  let D' : ∀ s, TangentSpace I (γ' s) := fun s => covDerivAlong (I := I) g γ' J' s
  have hD : ∀ᶠ s in 𝓝 t, (D s : E) = (D' s : E) := by
    filter_upwards [hγ.eventually_nhds, hJ.eventually_nhds] with s hγs hJs
    exact covDerivAlong_congr_curve (I := I) g J J' hγs hJs
  have hD2 : (covDerivAlong (I := I) g γ D t : E) =
      (covDerivAlong (I := I) g γ' D' t : E) :=
    covDerivAlong_congr_curve (I := I) g D D' hγ hD
  have hvel : (curveVelocity (I := I) γ t : E) = (curveVelocity (I := I) γ' t : E) := by
    exact congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hγ.mfderiv_eq
  have hpoint (x y : M) (hxy : x = y) (A B C : E) :
      (riemannOp (LeviCivita (I := I) g) x A B C : E) =
        (riemannOp (LeviCivita (I := I) g) y A B C : E) := by
    subst y
    rfl
  have hcurv : (riemannOp (LeviCivita (I := I) g) (γ t)
      (J t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) : E) =
      (riemannOp (LeviCivita (I := I) g) (γ' t)
        (J' t) (curveVelocity (I := I) γ' t) (curveVelocity (I := I) γ' t) : E) := by
    rw [hJ.eq_of_nhds, hvel]
    exact hpoint _ _ hγ.eq_of_nhds _ _ _
  change (covDerivAlong (I := I) g γ D t : E) + _ = 0 at hjac
  change (covDerivAlong (I := I) g γ' D' t : E) + _ = 0
  rw [← hD2, ← hcurv]
  exact hjac


end Variation
end DifferentialGeometry.Geometry.Riemannian
