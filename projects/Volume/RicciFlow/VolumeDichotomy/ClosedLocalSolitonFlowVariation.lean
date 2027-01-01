/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonFlowCoordinates
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # Local canonical metric variation

The pullback variation formula and the unit shrinking soliton equation give the
Ricci-flow equation wherever the complete extension agrees locally with the
actual gradient.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.LocalSoliton

open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.DeTurck (lieDerivMetric lieDerivMetric_smul_vectorField)
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Pullback
  (cartan_formula_for_lie_deriv_metric)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- The local pullback variation formula uses a smooth diffeomorphism family and its
actual generating field, without any metric completeness premise. -/
theorem pullbackMetric_hasDerivAt_of_generator
    (J : Set Real) (hJopen : IsOpen J)
    (gbar : SmoothRiemannianMetric I M)
    (Phi : Real → M ≃ₘ⟮I, I⟯ M)
    (Y : Real → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hPhiDeriv : ∀ t ∈ J, ∀ x : M,
      HasMFDerivAt 𝓘(Real, Real) I (fun s : Real => (Phi s : M → M) x) t
        ((1 : Real →L[Real] Real).smulRight
          (Y t (Phi t x))))
    (hPhiJoint : ContMDiffOn (𝓘(Real, Real).prod I) I ∞
      (fun q : Real × M => (Phi q.1 : M → M) q.2) (J ×ˢ Set.univ))
    {t : Real} (ht : t ∈ J) (x : M) (v w : TangentSpace I x) :
    HasDerivAt
      (fun s : Real =>
        (Diffeomorph.pullbackMetric gbar (Phi s)).inner x v w)
      (lieDerivMetric (I := I) gbar (Y t) (Phi t x)
        (mfderiv I I (Phi t : M → M) x v)
        (mfderiv I I (Phi t : M → M) x w)) t := by
  classical
  obtain ⟨a, b, htab, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hJopen.mem_nhds ht)
  let PhiShift : Real → M ≃ₘ⟮I, I⟯ M := fun r => Phi (a + r)
  let YShift : Real → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun r => Y (a + r)
  have htime : ∀ r ∈ Ioo (0 : Real) (b - a), a + r ∈ J := by
    intro r hr
    apply hab
    constructor <;> linarith [hr.1, hr.2]
  have hPhiOde : ∀ z : M, ∀ r ∈ Ioo (0 : Real) (b - a),
      HasMFDerivWithinAt 𝓘(Real, Real) I
        (fun s : Real => (PhiShift s : M → M) z) (Ici (0 : Real)) r
        ((1 : Real →L[Real] Real).smulRight (YShift r (PhiShift r z))) := by
    intro z r hr
    have hraw := hPhiDeriv (a + r) (htime r hr) z
    have htrans : HasDerivAt (fun s : Real => a + s) 1 r :=
      (hasDerivAt_id r).const_add a
    have hcomp := hraw.comp r htrans.hasFDerivAt.hasMFDerivAt
    have hder :
        ((1 : Real →L[Real] Real).smulRight
            (Y (a + r) (Phi (a + r) z))) ∘SL
          ContinuousLinearMap.toSpanSingleton Real 1 =
        (1 : Real →L[Real] Real).smulRight (YShift r (PhiShift r z)) := by
      apply ContinuousLinearMap.ext
      intro q
      change (q * 1) • Y (a + r) (Phi (a + r) z) =
        q • Y (a + r) (Phi (a + r) z)
      rw [mul_one]
    have hcomp' := hcomp.congr_mfderiv hder
    have hfun : (fun s : Real => (PhiShift s : M → M) z) =
        (fun s : Real => (Phi s : M → M) z) ∘ (fun s : Real => a + s) := by
      funext s
      rfl
    rw [hfun]
    exact hcomp'.hasMFDerivWithinAt
  have hPhiShiftJoint : ContMDiffOn (𝓘(Real, Real).prod I) I ∞
      (fun q : Real × M => (PhiShift q.1 : M → M) q.2)
      (Ioo (0 : Real) (b - a) ×ˢ (Set.univ : Set M)) := by
    intro q hq
    have hmem : (a + q.1, q.2) ∈ J ×ˢ (Set.univ : Set M) :=
      ⟨htime q.1 hq.1, Set.mem_univ _⟩
    have hbase : ContMDiffAt (𝓘(Real, Real).prod I) I ∞
        (fun p : Real × M => (Phi p.1 : M → M) p.2) (a + q.1, q.2) :=
      (hPhiJoint _ hmem).contMDiffAt
        ((hJopen.prod isOpen_univ).mem_nhds hmem)
    have hpair : ContMDiffAt (𝓘(Real, Real).prod I)
        (𝓘(Real, Real).prod I) ∞
        (fun p : Real × M => (a + p.1, p.2)) q :=
      (contMDiffAt_const.add contMDiffAt_fst).prodMk contMDiffAt_snd
    have hcomp := hbase.comp q hpair
    exact hcomp.contMDiffWithinAt
  have hr : t - a ∈ Ioo (0 : Real) (b - a) := by
    constructor <;> linarith [htab.1, htab.2]
  have hslot := flow_slot_pos (I := I) gbar YShift (b - a) PhiShift
    hPhiOde hPhiShiftJoint (t - a) hr x v w
  have hslotAt := hslot.hasDerivAt (Ici_mem_nhds hr.1)
  have hback := hslotAt.comp t ((hasDerivAt_id t).sub_const a)
  have htimeEq : a + (t - a) = t := by ring
  have hvalue :
      lieDerivMetric (I := I) gbar (YShift (t - a)) (PhiShift (t - a) x)
          (mfderiv I I (PhiShift (t - a) : M → M) x v)
          (mfderiv I I (PhiShift (t - a) : M → M) x w) * 1 =
        lieDerivMetric (I := I) gbar (Y t) (Phi t x)
          (mfderiv I I (Phi t : M → M) x v)
          (mfderiv I I (Phi t : M → M) x w) := by
    rw [mul_one]
    have hP : PhiShift (t - a) = Phi t := by
      dsimp only [PhiShift]
      rw [htimeEq]
    have hY : YShift (t - a) = Y t := by
      dsimp only [YShift]
      rw [htimeEq]
    rw [hP, hY]
  have hback' := hback.congr_deriv hvalue
  have hfun :
      ((fun r : Real =>
        gbar.inner (PhiShift r x)
          (mfderiv I I (PhiShift r : M → M) x v)
          (mfderiv I I (PhiShift r : M → M) x w)) ∘
          (fun s : Real => id s - a)) =
        (fun s : Real =>
          (Diffeomorph.pullbackMetric gbar (Phi s)).inner x v w) := by
    funext s
    rw [Diffeomorph.pullbackMetric_inner]
    simp only [Function.comp_apply, id_eq, PhiShift]
    rw [show a + (s - a) = s by ring]
    rfl
  rw [hfun] at hback'
  exact hback'

/-- The Lie derivative depends only on the germ of the generating field. -/
theorem lieDerivMetric_eq_of_eventuallyEq
    (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (h : (fun y => X y) =ᶠ[𝓝 x] (fun y => Y y))
    (v w : TangentSpace I x) :
    lieDerivMetric (I := I) g X x v w = lieDerivMetric (I := I) g Y x v w := by
  have hc := (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    X.mdifferentiableAt Y.mdifferentiableAt
    (Filter.univ_mem : (Set.univ : Set M) ∈ 𝓝 x) h
  rw [cartan_formula_for_lie_deriv_metric, cartan_formula_for_lie_deriv_metric, hc]

/-- Cartan's formula for the actual smooth potential, with the pinned Hessian convention. -/
theorem lieDerivMetric_gradient
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetric (I := I) g
        (⟨fun y => gradFun (I := I) g f y,
          gradFun_contMDiff_total_section (I := I) g f.contMDiff⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x v w =
      2 * hessFun (I := I) g f x v w := by
  rw [cartan_formula_for_lie_deriv_metric]
  change g.inner x
      ((LeviCivita (I := I) g) (fun y => gradFun (I := I) g f y) x v) w +
    g.inner x v
      ((LeviCivita (I := I) g) (fun y => gradFun (I := I) g f y) x w) = _
  rw [← hessFun_eq_cov_grad (I := I) g f.contMDiff x v w]
  rw [g.symm x v]
  rw [← hessFun_eq_cov_grad (I := I) g f.contMDiff x w v]
  rw [hessFun_symm_of_boundaryless (I := I) g f.contMDiff x w v]
  ring

section CompleteField

variable (X : (x : M) → TangentSpace I x)
  (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
  (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)

/-- The family is total only to make ordinary time derivatives convenient. -/
def negativeTimeMetricFamily (g : SmoothRiemannianMetric I M) (t : ℝ) :
    SmoothRiemannianMetric I M :=
  if ht : t < 0 then negativeTimeMetric X hX hcomplete g t ht else g

theorem negativeTimeMetricFamily_eq (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : t < 0) :
    negativeTimeMetricFamily X hX hcomplete g t =
      negativeTimeMetric X hX hcomplete g t ht := by
  exact dite_eq_left ht

theorem negativeTimePullbackMetric_hasDerivAt (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : t < 0) (x : M) (v w : TangentSpace I x) :
    HasDerivAt
      (fun s => (Diffeomorph.pullbackMetric g
        (negativeTimeDiffeomorph X hX hcomplete s)).inner x v w)
      ((-t)⁻¹ * lieDerivMetric (I := I) g (⟨X, hX⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
        (negativeTimeDiffeomorph X hX hcomplete t x)
        (mfderiv I I (negativeTimeDiffeomorph X hX hcomplete t : M → M) x v)
        (mfderiv I I (negativeTimeDiffeomorph X hX hcomplete t : M → M) x w)) t := by
  let Y : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun s => (-s)⁻¹ • (⟨X, hX⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  have hd : ∀ s ∈ Iio (0 : ℝ), ∀ y : M,
      HasMFDerivAt 𝓘(ℝ, ℝ) I
        (fun r => negativeTimeDiffeomorph X hX hcomplete r y) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (Y s (negativeTimeDiffeomorph X hX hcomplete s y))) := by
    intro s hs y
    exact negativeTimeDiffeomorph_hasMFDerivAt X hX hcomplete hs y
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => negativeTimeDiffeomorph X hX hcomplete q.1 q.2)
      (Iio (0 : ℝ) ×ˢ Set.univ) := by
    intro q hq
    exact (negativeTimeDiffeomorph_joint X hX hcomplete hq.1 q.2).contMDiffWithinAt
  have h := pullbackMetric_hasDerivAt_of_generator (Iio 0) isOpen_Iio g
    (negativeTimeDiffeomorph X hX hcomplete) Y hd hj ht x v w
  simpa only [Y, lieDerivMetric_smul_vectorField] using h

/-- The Ricci-flow equation at any point whose transported image is inside the
region where the complete extension agrees with the actual soliton gradient. -/
theorem negativeTimeMetricFamily_ricciFlow_at
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton (I := I) g f 1)
    {t : ℝ} (ht : t < 0) (x : M)
    (hsame : X =ᶠ[𝓝 (negativeTimeDiffeomorph X hX hcomplete t x)]
      (fun y => gradFun (I := I) g f y)) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (negativeTimeMetricFamily X hX hcomplete g s).inner x v w)
      (-2 * ricciTensor (negativeTimeMetricFamily X hX hcomplete g t) x v w) t := by
  let Φ := negativeTimeDiffeomorph X hX hcomplete t
  let XS : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨X, hX⟩
  let GS : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => gradFun (I := I) g f y,
      gradFun_contMDiff_total_section (I := I) g f.contMDiff⟩
  have hlie : lieDerivMetric (I := I) g XS (Φ x)
      (mfderiv I I (Φ : M → M) x v) (mfderiv I I (Φ : M → M) x w) =
      2 * hessFun (I := I) g f (Φ x)
        (mfderiv I I (Φ : M → M) x v) (mfderiv I I (Φ : M → M) x w) := by
    rw [lieDerivMetric_eq_of_eventuallyEq g XS GS hsame]
    exact lieDerivMetric_gradient g f _ _ _
  have hp := negativeTimePullbackMetric_hasDerivAt X hX hcomplete g ht x v w
  change HasDerivAt _ ((-t)⁻¹ * lieDerivMetric (I := I) g XS (Φ x)
    (mfderiv I I (Φ : M → M) x v) (mfderiv I I (Φ : M → M) x w)) t at hp
  rw [hlie] at hp
  have hm := (hasDerivAt_id t).neg.mul hp
  have hsolp := hsol (Φ x)
    (mfderiv I I (Φ : M → M) x v) (mfderiv I I (Φ : M → M) x w)
  have hval :
      -1 * (Diffeomorph.pullbackMetric g Φ).inner x v w +
        (-t) * ((-t)⁻¹ * (2 * hessFun (I := I) g f (Φ x)
          (mfderiv I I (Φ : M → M) x v) (mfderiv I I (Φ : M → M) x w))) =
      -2 * ricciTensor (negativeTimeMetricFamily X hX hcomplete g t) x v w := by
    rw [negativeTimeMetricFamily_eq X hX hcomplete g ht, negativeTimeMetric,
      ricciTensor_scaleMetric, ricciTensor_pullback, Diffeomorph.pullbackMetric_inner]
    have hn : -t ≠ 0 := ne_of_gt (neg_pos.mpr ht)
    rw [← mul_assoc (-t) (-t)⁻¹, mul_inv_cancel₀ hn, one_mul]
    change _ + _ = (1 : ℝ) / 2 * _ at hsolp
    linarith
  have hm' := hm.congr_deriv hval
  apply hm'.congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.eventually_mem ht] with s hs
  rw [negativeTimeMetricFamily_eq X hX hcomplete g hs]
  rfl

end CompleteField

end RicciFlow.VolumeDichotomy.LocalSoliton
