import Continuation.SignatureJacobiJets.CurvatureSmooth
import Continuation.SignatureJacobiJets.Linearity
import Continuation.SignatureAlongCurve.Hom

/-! The first nontrivial covariant jets of a Jacobi field at a zero. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong AlongCurve
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance tangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance tangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem curveVelocity_contMDiffAt {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun s => (⟨γ s, curveVelocity γ s⟩ : TangentBundle I M)) t := by
  have hunit : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent 1
      (fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (hγ.mfderiv_const (m := 1) (by norm_num)).clm_apply_of_inCoordinates
    hunit.contMDiffAt (hγ.of_le (by norm_num))

private theorem curvature_contraction_contMDiffAt
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (Y Z : ∀ t, TangentSpace I (γ t)) {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hY : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun s => (⟨γ s, Y s⟩ : TangentBundle I M)) t)
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun s => (⟨γ s, Z s⟩ : TangentBundle I M)) t) :
    ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun s => (⟨γ s, ((riemannOp (LeviCivita g) (γ s)).flip (Y s)).flip (Z s)⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let e := trivializationAt E (TangentSpace I) (γ t)
  have he : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ _
  have hpre : ∀ᶠ s in 𝓝 t, γ s ∈ e.baseSet :=
    hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  rw [contMDiffAt_hom_bundle]
  refine ⟨hγ, contMDiffAt_clm_of_pointwise fun v => ?_⟩
  have hv : ContMDiffAt I I.tangent 1
      (fun x => (⟨x, e.symmL ℝ x v⟩ : TangentBundle I M)) (γ t) := by
    rw [e.contMDiffAt_section_iff he]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with x hx
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx,
      e.continuousLinearMapAt_symmL hx]
  have hR := ((riemannOp_section_contMDiff g).contMDiffAt.of_le (show 1 ≤ ∞ by simp)).comp t hγ
  have hR1 := ContMDiffAt.clm_bundle_apply
    (F₁ := E) (F₂ := E →L[ℝ] E →L[ℝ] E)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (b := γ) (ϕ := fun s => riemannOp (LeviCivita g) (γ s))
    (v := fun s => e.symmL ℝ (γ s) v) hR (hv.comp t hγ)
  have hR2 := ContMDiffAt.clm_bundle_apply
    (F₁ := E) (F₂ := E →L[ℝ] E)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
    (b := γ) (ϕ := fun s => riemannOp (LeviCivita g) (γ s) (e.symmL ℝ (γ s) v))
    (v := Y) hR1 hY
  have hR3 := ContMDiffAt.clm_bundle_apply
    (F₁ := E) (F₂ := E)
    (E₁ := fun x : M => TangentSpace I x) (E₂ := fun x : M => TangentSpace I x)
    (b := γ) (ϕ := fun s => riemannOp (LeviCivita g) (γ s) (e.symmL ℝ (γ s) v) (Y s))
    (v := Z) hR2 hZ
  have hc := (Bundle.contMDiffAt_totalSpace.mp hR3).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [hpre] with s hs
  rw [ContinuousLinearMap.inCoordinates_eq hs hs]
  change e.continuousLinearEquivAt ℝ (γ s) hs
      (riemannOp (LeviCivita g) (γ s)
        ((e.continuousLinearEquivAt ℝ (γ s) hs).symm v) (Y s) (Z s)) =
    (e (⟨γ s, riemannOp (LeviCivita g) (γ s) (e.symmL ℝ (γ s) v) (Y s) (Z s)⟩ :
      TangentBundle I M)).2
  rw [e.symm_continuousLinearEquivAt_eq hs,
    Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) e hs,
    e.continuousLinearMapAt_apply_of_mem ℝ hs]

private theorem covDerivAlong_curvature_of_eq_zero
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (J Y Z : ∀ t, TangentSpace I (γ t)) {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hJ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun s => (⟨γ s, J s⟩ : TangentBundle I M)) t)
    (hY : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun s => (⟨γ s, Y s⟩ : TangentBundle I M)) t)
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun s => (⟨γ s, Z s⟩ : TangentBundle I M)) t)
    (hzero : J t = 0) :
    covDerivAlong g γ (fun s => riemannOp (LeviCivita g) (γ s) (J s) (Y s) (Z s)) t =
      riemannOp (LeviCivita g) (γ t) (covDerivAlong g γ J t) (Y t) (Z t) := by
  let A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s) :=
    fun s => ((riemannOp (LeviCivita g) (γ s)).flip (Y s)).flip (Z s)
  have hA := curvature_contraction_contMDiffAt g Y Z hγ hY hZ
  have hprod := (LeviCivita g).derivAlongWithin_clm_apply_of_eq_zero
    (LeviCivita g) γ A J (J := univ)
    (hA.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    hJ.mdifferentiableWithinAt hzero
  have hx : extChartAt I (γ t) (γ t) ∈ interior ((extChartAt I (γ t)).target : Set E) := by
    rw [(isOpen_extChartAt_target (γ t)).interior_eq]
    exact mem_extChartAt_target (γ t)
  rw [← covDerivAlong_eq_native g γ (fun s => A s (J s)) t hx
      (hγ.mdifferentiableAt (by simp)),
    ← covDerivAlong_eq_native g γ J t hx (hγ.mdifferentiableAt (by simp))] at hprod
  exact hprod

theorem jacobi_second_covariant_derivative_eq_zero
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {t : ℝ}
    (hJac : IsJacobiAt g γ J t) (hJ : J t = 0) :
    covDerivAlong g γ (fun s => covDerivAlong g γ J s) t = 0 := by
  let v : TangentSpace I (γ t) := curveVelocity (I := I) γ t
  have hr : riemannOp (LeviCivita g) (γ t) (0 : TangentSpace I (γ t)) v v = 0 := by
    have hz := (riemannOp (LeviCivita g) (γ t)).toLinearMap.map_zero
    exact congrArg (fun A => A v v) hz
  have hc := congrArg
    (fun z : TangentSpace I (γ t) => riemannOp (LeviCivita g) (γ t) z v v) hJ
  change _ + riemannOp (LeviCivita g) (γ t) (J t) v v = 0 at hJac
  rw [hc.trans hr, add_zero] at hJac
  exact hJac

theorem jacobi_third_covariant_derivative_of_eq_zero
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hJ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun s => (⟨γ s, J s⟩ : TangentBundle I M)) t)
    (hJac : ∀ᶠ s in 𝓝 t, IsJacobiAt g γ J s) (hzero : J t = 0) :
    covDerivAlong g γ
      (fun s => covDerivAlong g γ (fun r => covDerivAlong g γ J r) s) t =
      -riemannOp (LeviCivita g) (γ t) (covDerivAlong g γ J t)
        (curveVelocity γ t) (curveVelocity γ t) := by
  have heq : ∀ᶠ s in 𝓝 t,
      covDerivAlong g γ (fun r => covDerivAlong g γ J r) s =
        (-1 : ℝ) • riemannOp (LeviCivita g) (γ s) (J s)
          (curveVelocity γ s) (curveVelocity γ s) := by
    filter_upwards [hJac] with s hs
    simpa only [neg_one_smul] using eq_neg_iff_add_eq_zero.mpr hs
  rw [covDerivAlong_congr_of_eventuallyEq g γ heq, covDerivAlong_smul]
  have hv := curveVelocity_contMDiffAt hγ
  rw [covDerivAlong_curvature_of_eq_zero g J (curveVelocity γ) (curveVelocity γ)
    (hγ.of_le (by norm_num)) hJ hv hv hzero, neg_one_smul]

end DifferentialGeometry.Geometry.Riemannian.Variation
