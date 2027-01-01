import Continuation.SignatureJacobiField.Smooth

/-! The original variation field starts at zero with its prescribed covariant derivative. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Exponential Variation AlongCurve CovariantDerivativeAlong Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

private theorem differential_field_smooth
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => (⟨expMap g p (show TangentSpace I p from t • x),
        mfderiv 𝓘(ℝ, E) I
          (fun v : E => expMap g p (show TangentSpace I p from v)) (t • x) w⟩ :
            TangentBundle I M)) 0 := by
  let F : E → M := fun v => expMap g p (show TangentSpace I p from v)
  let b : ℝ → E := fun t => t • x
  have hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ b := contMDiff_id.smul contMDiff_const
  have hF : ContMDiffAt 𝓘(ℝ, E) I ∞ F (b 0) :=
    contMDiffAt_expMap g p (by simpa only [b, zero_smul] using! zero_mem_expDomain g p)
  have hV : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
      (fun t => (⟨b t, w⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun t : ℝ => (b t, w)) := hb.prodMk contMDiff_const
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hc
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E))).comp hc
  have hD : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun t => ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E (TangentSpace I)
        (b 0) (b t) (F (b 0)) (F (b t)) (mfderiv 𝓘(ℝ, E) I F (b t))) 0 :=
    (hF.mfderiv_const (by simp)).comp 0 hb.contMDiffAt
  exact ContMDiffAt.clm_apply_of_inCoordinates
    (F₁ := E) (F₂ := E) (E₁ := TangentSpace 𝓘(ℝ, E)) (E₂ := TangentSpace I)
    (b₁ := b) (b₂ := fun t => F (b t))
    (ϕ := fun t => mfderiv 𝓘(ℝ, E) I F (b t)) (v := fun _ => w)
    hD hV.contMDiffAt (hF.comp 0 hb.contMDiffAt)

theorem covDerivAlong_radialJacobiField_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    (covDerivAlong g
      (fun u : ℝ => expMap g p (show TangentSpace I p from u • x))
      (radialJacobiField g p x w) 0 : E) = w := by
  let γ := radialCurve g p x
  let K : ∀ t : ℝ, TangentSpace I (γ t) := fun t =>
    mfderiv 𝓘(ℝ, E) I (fun v : E => expMap g p (show TangentSpace I p from v)) (t • x) w
  have hK : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun t => (⟨γ t, K t⟩ : TangentBundle I M)) 0 :=
    (differential_field_smooth g p x w).mdifferentiableAt (by simp)
  have hcoord : DifferentiableAt ℝ (chartRepAt γ K 0) 0 :=
    (mdifferentiableAt_tangentField_iff.mp hK).2
  have hj : (chartRepAt γ (radialJacobiField g p x w) 0) =ᶠ[𝓝 0]
      (fun t => t • chartRepAt γ K 0 t) := by
    have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ < expMapC2Radius g p :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by simpa using expMapC2Radius_pos g p)
    filter_upwards [ht] with t ht
    let e := trivializationAt E (TangentSpace I) (γ 0)
    let D : E →L[ℝ] TangentSpace I (γ t) :=
      mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap g p (show TangentSpace I p from v)) (t • x)
    have hr : radialJacobiField g p x w t = D (t • w) :=
      radialJacobiField_eq_mfderiv_expMap g p x w t
        (mem_expDomain_of_norm_lt_radius g p ht)
    change e.continuousLinearMapAt ℝ (γ t) (radialJacobiField g p x w t) =
      t • e.continuousLinearMapAt ℝ (γ t) (D w)
    exact (congrArg (fun z : TangentSpace I (γ t) =>
      e.continuousLinearMapAt ℝ (γ t) z) hr).trans
        (((e.continuousLinearMapAt ℝ (γ t)).comp D).map_smul t w)
  have hd : deriv (chartRepAt γ (radialJacobiField g p x w) 0) 0 = chartRepAt γ K 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul hcoord.hasDerivAt
    change HasDerivAt (fun t : ℝ => t • chartRepAt γ K 0 t)
      ((0 : ℝ) • deriv (chartRepAt γ K 0) 0 + (1 : ℝ) • chartRepAt γ K 0 0) 0 at h
    exact hj.deriv_eq.trans (by simpa only [zero_smul, one_smul, zero_add] using h.deriv)
  have hzero : chartRepAt γ (radialJacobiField g p x w) 0 0 = 0 := by
    change (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
      (radialJacobiField g p x w 0) = 0
    exact (congrArg
      (fun z : TangentSpace I (γ 0) =>
        (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) z)
      (radialJacobiField_zero g p x w)).trans (map_zero _)
  change ((trivializationAt E (TangentSpace I) (γ 0)).symmL ℝ (γ 0)
    (deriv (chartRepAt γ (radialJacobiField g p x w) 0) 0 +
      chartChristoffelContraction g (γ 0) (deriv (chartCurve (γ 0) γ) 0)
        (chartRepAt γ (radialJacobiField g p x w) 0 0) (chartCurve (γ 0) γ 0)) : E) = w
  rw [hd, hzero, chartChristoffelContraction_symm,
    chartChristoffelContraction_zero_left, add_zero]
  change ((trivializationAt E (TangentSpace I) (γ 0)).symmL ℝ (γ 0)
    ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) (K 0)) : E) = w
  rw [(trivializationAt E (TangentSpace I) (γ 0)).symmL_continuousLinearMapAt
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0))]
  change (mfderiv 𝓘(ℝ, E) I
    (fun v : E => expMap g p (show TangentSpace I p from v)) ((0 : ℝ) • x) w : E) = w
  rw [zero_smul]
  exact mfderiv_expMap_zero_apply g p w

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
