/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RoundQuotientBalls
import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Frame
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetricDescent
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormCovering
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.LocalExponential
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.RadialLog
import DifferentialGeometry.Geometry.Metric.IntrinsicInjectivityRadius
import DifferentialGeometry.Topology.Manifold.OpenEmbedding

/-! # Intrinsic injectivity radius of a round spherical quotient

For the descended metric on a free finite round quotient of the unit three-sphere,
we compute the supremum of injective tangent-ball radii in the intrinsic definition.
The proof follows the exponential map through the smooth local isometry. It includes
the one-sheet case and the antipodal quotient at every center.
-/

noncomputable section
set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Geometry
open Metric Set Function InnerProductGeometry Bundle _root_.Manifold TopologicalSpace
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology InnerProductSpace

local notation "A" => EuclideanSpace ℝ (Fin 4)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : A) 1
local notation "gS" => roundMetric (E := A) (n := 3)
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

private instance : Fact (Module.finrank ℝ A = 3 + 1) := ⟨by simp⟩
private instance : NeZero (Module.finrank ℝ V) := ⟨by simp⟩

section CompleteMetrics
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold (𝓡 3) M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [BoundarylessManifold (𝓡 3) N]

private theorem exp_map_complete (g : SmoothRiemannianMetric (𝓡 3) M)
    (h : SmoothRiemannianMetric (𝓡 3) N) (hg : RiemannianMetricComplete g)
    (hh : RiemannianMetricComplete h) (f : M → N) (hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (hi : ∀ x (v w : TangentSpace (𝓡 3) x),
      g.inner x v w = h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (x : M) (v : TangentSpace (𝓡 3) x) :
    f (expMap g x v) = expMap h (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) := by
  let : _root_.TopologicalSpace.MetrizableSpace M := _root_.Manifold.metrizableSpace (𝓡 3) M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let mM : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let : PseudoEMetricSpace M := mM.toPseudoEMetricSpace
  let : @CompleteSpace M mM.toUniformSpace := hg.complete
  let : _root_.TopologicalSpace.MetrizableSpace N := _root_.Manifold.metrizableSpace (𝓡 3) N
  let : T3Space N := inferInstance
  let : RiemannianBundle (TangentSpace (𝓡 3) : N → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V (TangentSpace (𝓡 3) : N → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let mN : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 3) N
  let : PseudoEMetricSpace N := mN.toPseudoEMetricSpace
  let : @CompleteSpace N mN.toUniformSpace := hh.complete
  have hm : IsMetricNorm g := fun p v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g p v
  have hn : IsMetricNorm h := fun p v => tensor0SBundle_enorm_eq_riemannianBundle_enorm h p v
  let c := intrinsicGeodesic g hm x v
  have hc : Continuous c := intrinsicGeodesic_continuous g hm x v
  have h0 : c 0 = x := intrinsicGeodesic_zero g hm x v
  have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 1 : V) = v := intrinsicGeodesic_mfderiv_zero g hm x v
  have hcgeo := geoOn_map_localIso g h hld hi isOpen_Ioo hc.continuousOn
    ((intrinsicGeodesic_isGeodesic g hm x v).isGeodesicOn (Ioo (-1 : ℝ) 1))
  rw [expMap_eq_expMapIntrinsic g hm, expMap_eq_expMapIntrinsic h hn]
  apply geo_end_eq_intr h hn (f x) _ (hld.contMDiff.continuous.comp hc).continuousOn hcgeo
    (congrArg f h0)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ c) 0 1 = _
  have hdiff := ((intrinsicGeodesic_contMDiff g hm x v).mdifferentiable (by decide))
  rw [mfderiv_comp 0 (hld.contMDiff.mdifferentiableAt (by decide)) (hdiff 0),
    ContinuousLinearMap.comp_apply]
  let derivative : M → V → V := fun p w => mfderiv (𝓡 3) (𝓡 3) f p w
  exact congrArg₂ derivative h0 hv

end CompleteMetrics

private theorem proj_derivative_injective (D : RoundSphereQuotient A 3) (x : S) :
    Injective (mfderiv (𝓡 3) (𝓡 3) D.proj x) := by
  intro v w hvw
  apply sub_eq_zero.mp
  by_contra hne
  have hz : mfderiv (𝓡 3) (𝓡 3) D.proj x (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have h := D.gQuot_inner_proj x (v - w) (v - w)
  rw [hz, map_zero] at h
  exact ((gS).pos x (v - w) hne).ne' h.symm

/-- The descended spherical metric is complete because its underlying manifold
is the continuous image of the compact covering sphere. -/
theorem gQuot_complete (D : RoundSphereQuotient A 3) : RiemannianMetricComplete D.gQuot := by
  let : CompactSpace D.Q := D.proj_surjective.compactSpace D.proj_smooth.continuous
  exact RiemannianMetricComplete.of_compact D.gQuot

/-- Projecting the endpoint of a round geodesic gives the quotient exponential
at its projected initial velocity, for every tangent vector. -/
theorem proj_expMap (D : RoundSphereQuotient A 3) (x : S) (v : TangentSpace (𝓡 3) x) :
    D.proj (expMap gS x v) = expMap D.gQuot (D.proj x) (mfderiv (𝓡 3) (𝓡 3) D.proj x v) := by
  have hld := Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv D.proj D.proj_smooth
    D.proj_derivative_injective rfl
  exact exp_map_complete gS D.gQuot (RiemannianMetricComplete.of_compact gS) D.gQuot_complete
    D.proj hld (fun z b c => (D.gQuot_inner_proj z b c).symm) x v
-- End of proj_expMap

section RoundSphereExponential

private local instance : RiemannianBundle (TangentSpace (𝓡 3) : S → Type _) :=
  ⟨(gS).toRiemannianMetric⟩
private local instance : IsContinuousRiemannianBundle V (TangentSpace (𝓡 3) : S → Type _) :=
  ⟨(gS).inner, (gS).contMDiff.continuous, fun _ _ _ => rfl⟩
private local instance spherePseudo : PseudoEMetricSpace S :=
  (EMetricSpace.ofRiemannianMetric (𝓡 3) S).toPseudoEMetricSpace
private local instance : @CompleteSpace S spherePseudo.toUniformSpace :=
  (RiemannianMetricComplete.of_compact gS).complete
private theorem sphere_norm : IsMetricNorm gS :=
  fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gS x v

private abbrev radialVector (x : S) (v : V) : A := dIncl (n := 3) x (normalFrame gS x v)

private theorem norm_radialVector (x : S) (v : V) : ‖radialVector x v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← roundMetric_inner, normalFrame_normSq]

private theorem sphere_framed_val (x : S) (v : V) :
    ((framedExpMap gS x v : S) : A) = Real.cos ‖v‖ • (x : A) +
      (Real.sin ‖v‖ / ‖v‖) • radialVector x v := by
  by_cases hv : v = 0
  · subst v
    rw [framedExpMap_apply, map_zero, expMap_eq_expMapIntrinsic gS sphere_norm,
      expMapIntrinsic_zero]
    simp
  have hn := norm_ne_zero_iff.mpr hv
  let u := ‖v‖⁻¹ • normalFrame gS x v
  have hu : ‖dIncl (n := 3) x u‖ = 1 := by
    simp only [u, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      show ‖dIncl (n := 3) x (normalFrame gS x v)‖ = ‖v‖ from norm_radialVector x v,
      inv_mul_cancel₀ hn]
  have hinput : normalFrame gS x v = ‖v‖ • u := by simp [u, smul_smul, hn]
  rw [framedExpMap_apply, expMap_eq_expMapIntrinsic gS sphere_norm, hinput, round_exp_val _ _ _ hu]
  simp only [u, map_smul, smul_smul, div_eq_mul_inv]

private theorem angle_sphere_framed (x : S) (v : V) (hπ : ‖v‖ ≤ Real.pi) :
    angle x.val (framedExpMap gS x v).val = ‖v‖ := by
  have hx : ⟪x.val, x.val⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere x)
  have ho : ⟪x.val, radialVector x v⟫_ℝ = 0 := dIncl_orth x _
  rw [angle, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (framedExpMap gS x v),
    one_mul, div_one, sphere_framed_val, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hx, ho, mul_zero, add_zero, mul_one]
  exact Real.arccos_cos (norm_nonneg v) hπ

private theorem sphere_framed_inj (x : S) :
    InjOn (framedExpMap gS x) (Metric.ball 0 Real.pi) := by
  intro v hv w hw he
  have hv' : ‖v‖ < Real.pi := by simpa using hv
  have hw' : ‖w‖ < Real.pi := by simpa using hw
  have hr : ‖v‖ = ‖w‖ := by
    rw [← angle_sphere_framed x v hv'.le, ← angle_sphere_framed x w hw'.le, he]
  by_cases hv0 : v = 0
  · subst v
    exact (norm_eq_zero.mp (by simpa using hr.symm)).symm
  have hz : Real.sin ‖v‖ / ‖v‖ ≠ 0 :=
    div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (norm_pos_iff.mpr hv0) hv').ne'
      (norm_ne_zero_iff.mpr hv0)
  have hval := congrArg (fun y : S => y.val) he
  change ((framedExpMap gS x v : S) : A) = ((framedExpMap gS x w : S) : A) at hval
  rw [sphere_framed_val, sphere_framed_val, ← hr] at hval
  have hrad := (smul_right_injective A hz) (add_left_cancel hval)
  exact (normalFrame gS x).injective (injective_mvfderiv_subtypeVal_sphere x hrad)

private theorem sphere_framed_surj (x y : S) :
    ∃ v : V, framedExpMap gS x v = y ∧ ‖v‖ = angle x.val y.val := by
  have hed : riemannianEDist (𝓡 3) x y = ENNReal.ofReal (angle x.val y.val) :=
    riemannianEDistOf_roundMetric_eq_angle (n := 3) (by decide) x y
  obtain ⟨w, hw, hn⟩ := minExp_of_ne_top gS sphere_norm x y
    (hed.trans_ne ENNReal.ofReal_ne_top)
  let v := (normalFrame gS x).symm w
  have hv : normalFrame gS x v = w := (normalFrame gS x).apply_symm_apply w
  refine ⟨v, ?_, ?_⟩
  · rw [framedExpMap_apply, hv, expMap_eq_expMapIntrinsic gS sphere_norm]
    exact hw
  · rw [← normalFrame_sqrt gS x v, hv, hn, hed, ENNReal.toReal_ofReal (angle_nonneg _ _)]

end RoundSphereExponential

/-- The tangent coordinates for the two exponential maps differ by a linear isometry. -/
theorem exists_framedExp_projection (D : RoundSphereQuotient A 3) (x : S) :
    ∃ T : V ≃ₗᵢ[ℝ] V, ∀ z,
      framedExpMap D.gQuot (D.proj x) (T z) = D.proj (framedExpMap gS x z) := by
  let d := mfderiv (𝓡 3) (𝓡 3) D.proj x
  let e := d.toLinearMap.linearEquivOfInjective (D.proj_derivative_injective x) rfl
  let L := ((normalFrame gS x).toLinearEquiv.trans e).trans
    (normalFrame D.gQuot (D.proj x)).symm.toLinearEquiv
  have hmatch (z : V) : normalFrame D.gQuot (D.proj x) (L z) = d (normalFrame gS x z) := by
    exact (normalFrame D.gQuot (D.proj x)).apply_symm_apply _
  have hiso (z : V) : ‖L z‖ = ‖z‖ := by
    rw [← normalFrame_sqrt D.gQuot (D.proj x) (L z), hmatch, D.gQuot_inner_proj,
      normalFrame_sqrt]
  let T : V ≃ₗᵢ[ℝ] V := { L with norm_map' := hiso }
  refine ⟨T, fun z => ?_⟩
  change framedExpMap D.gQuot (D.proj x) (L z) = _
  rw [framedExpMap_apply, hmatch, framedExpMap_apply, D.proj_expMap]
-- End of exists_framedExp_projection

private theorem radius_eq_sSup_framed
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (h : SmoothRiemannianMetric I N) (hc : RiemannianMetricComplete h) (p : N) :
    intrinsicInjectivityRadiusOf h hc p =
      sSup {r : ℝ≥0∞ | InjOn (framedExpMap h p) (eball (0 : E) r)} := by
  let : _root_.TopologicalSpace.MetrizableSpace N := _root_.Manifold.metrizableSpace I N
  let : T3Space N := inferInstance
  let : RiemannianBundle (TangentSpace I : N → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : N → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let mN : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  let : PseudoEMetricSpace N := mN.toPseudoEMetricSpace
  let : @CompleteSpace N mN.toUniformSpace := hc.complete
  have hn : IsMetricNorm h := fun q v => tensor0SBundle_enorm_eq_riemannianBundle_enorm h q v
  change sSup (intrinsicInjRadiusSet h hn p) = _
  have he : intrinsicFramedExp h hn p = framedExpMap h p := by
    funext z
    exact (intrinsicFrame_apply h hn p z).trans
      (congrFun (expMap_eq_expMapIntrinsic h hn p).symm (normalFrame h p z))
  congr 1
  ext r
  change InjOn (intrinsicFramedExp h hn p) _ ↔ _
  rw [he]
  rfl

private theorem proj_inj_of_framed_inj (D : RoundSphereQuotient A 3) (x : S) (r : ℝ)
    (hi : InjOn (framedExpMap D.gQuot (D.proj x)) (ball (0 : V) r)) :
    InjOn D.proj {y : S | angle x.val y.val < r} := by
  obtain ⟨T, hT⟩ := D.exists_framedExp_projection x
  intro y hy z hz hyz
  obtain ⟨u, hu, hnu⟩ := sphere_framed_surj x y
  obtain ⟨v, hv, hnv⟩ := sphere_framed_surj x z
  have hu' : T u ∈ ball (0 : V) r := by simpa [hnu] using! hy
  have hv' : T v ∈ ball (0 : V) r := by simpa [hnv] using! hz
  have hsame : T u = T v := hi hu' hv' (by rw [hT, hT, hu, hv, hyz])
  exact hu.symm.trans ((congrArg (framedExpMap gS x) (T.injective hsame)).trans hv)

private theorem framed_inj_of_proj_inj (D : RoundSphereQuotient A 3) (x : S) (r : ℝ)
    (hr : r ≤ Real.pi) (hi : InjOn D.proj {y : S | angle x.val y.val < r}) :
    InjOn (framedExpMap D.gQuot (D.proj x)) (ball (0 : V) r) := by
  obtain ⟨T, hT⟩ := D.exists_framedExp_projection x
  intro u hu v hv he
  have hnu : ‖T.symm u‖ < r := by simpa using hu
  have hnv : ‖T.symm v‖ < r := by simpa using hv
  have hproj : D.proj (framedExpMap gS x (T.symm u)) =
      D.proj (framedExpMap gS x (T.symm v)) := by simpa only [← hT, T.apply_symm_apply] using he
  have hball {w : V} (hw : ‖w‖ < r) : angle x.val (framedExpMap gS x w).val < r := by
    rw [angle_sphere_framed x w (hw.le.trans hr)]
    exact hw
  apply T.symm.injective
  apply sphere_framed_inj x (by simpa using hnu.trans_le hr) (by simpa using hnv.trans_le hr)
  exact hi (hball hnu) (hball hnv) hproj

private theorem antipodal_velocities (x : S) :
    ∃ v : V, ‖v‖ = Real.pi ∧ v ≠ -v ∧ framedExpMap gS x v = framedExpMap gS x (-v) := by
  obtain ⟨v, hv⟩ := exists_norm_eq V Real.pi_pos.le
  have hne : v ≠ -v := by
    intro he
    let : IsAddTorsionFree V := .of_isTorsionFree ℝ V
    have hz : v = 0 := self_eq_neg.mp he
    exact Real.pi_ne_zero (by simpa [hz] using hv.symm)
  refine ⟨v, hv, hne, Subtype.ext ?_⟩
  change ((framedExpMap gS x v : S) : A) = ((framedExpMap gS x (-v) : S) : A)
  simp only [sphere_framed_val, norm_neg, hv, Real.sin_pi, zero_div, zero_smul, add_zero]

private theorem radius_of_framed_ball_iff {N : Type*}
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (h : SmoothRiemannianMetric (𝓡 3) N) (hc : RiemannianMetricComplete h) (p : N)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hballs : ∀ r : ℝ, InjOn (framedExpMap h p) (ball (0 : V) r) ↔ r ≤ ρ) :
    intrinsicInjectivityRadiusOf h hc p = ENNReal.ofReal ρ := by
  rw [radius_eq_sSup_framed]
  apply le_antisymm
  · apply sSup_le
    intro t ht
    by_contra! hlt
    obtain ⟨r, hr, hrt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hr' := (ENNReal.ofReal_lt_coe_iff hρ).mp hr
    apply hr'.not_ge
    apply (hballs r).mp
    rw [← Metric.eball_ofReal, ENNReal.ofReal_coe_nnreal]
    exact ht.mono (eball_subset_eball hrt.le)
  · apply le_sSup
    change InjOn (framedExpMap h p) (eball (0 : V) (ENNReal.ofReal ρ))
    rw [Metric.eball_ofReal]
    exact (hballs ρ).mpr le_rfl

/-- Opposite normal rays meet at the antipode, which limits radial
injectivity, including for a trivial deck action. Both bounds admit equality
because the tangent ball is open. -/
theorem framedExp_injOn_ball_iff (D : RoundSphereQuotient A 3) (x : S) (r : ℝ) :
    InjOn (framedExpMap D.gQuot (D.proj x)) (ball (0 : V) r) ↔
      r ≤ Real.pi ∧ ∀ γ : D.Γ, γ ≠ 1 → 2 * r ≤ angle x.val (γ • x : S).val := by
  constructor
  · intro hi
    refine ⟨?_, (D.injOn_round_ball_iff x r).mp (proj_inj_of_framed_inj D x r hi)⟩
    by_contra! hπ
    obtain ⟨T, hT⟩ := D.exists_framedExp_projection x
    obtain ⟨v, hv, hne, he⟩ := antipodal_velocities x
    have hu : T v ∈ ball (0 : V) r := by simpa [hv] using hπ
    have hw : T (-v) ∈ ball (0 : V) r := by simpa [hv] using hπ
    exact hne (T.injective (hi hu hw (by rw [hT, hT, he])))
  · rintro ⟨hπ, h⟩
    exact framed_inj_of_proj_inj D x r hπ ((D.injOn_round_ball_iff x r).mpr h)
-- End of framedExp_injOn_ball_iff

/-- The round unit three-sphere itself has intrinsic injectivity radius π at
every point. The two opposite tangent vectors of length π reach the same antipode. -/
theorem roundSphere_intrinsicInjectivityRadiusOf (x : S) :
    intrinsicInjectivityRadiusOf gS (RiemannianMetricComplete.of_compact gS) x =
      ENNReal.ofReal Real.pi := by
  apply radius_of_framed_ball_iff _ _ _ _ Real.pi_pos.le
  intro r
  constructor
  · intro hi
    by_contra! hπ
    obtain ⟨v, hv, hne, he⟩ := antipodal_velocities x
    exact hne (hi (by simpa [hv] using hπ) (by simpa [hv] using hπ) he)
  · exact fun hr => (sphere_framed_inj x).mono (ball_subset_ball hr)
-- End of roundSphere_intrinsicInjectivityRadiusOf

/-- For a one-sheeted round quotient the first obstruction is the antipode. -/
theorem intrinsicInjectivityRadiusOf_eq_pi_of_subsingleton (D : RoundSphereQuotient A 3)
    [Subsingleton D.Γ] (x : S) :
    intrinsicInjectivityRadiusOf D.gQuot D.gQuot_complete (D.proj x) = ENNReal.ofReal Real.pi := by
  apply radius_of_framed_ball_iff _ _ _ _ Real.pi_pos.le
  intro r
  rw [D.framedExp_injOn_ball_iff]
  exact ⟨And.left, fun hr => ⟨hr, fun γ hγ => (hγ (Subsingleton.elim γ 1)).elim⟩⟩
-- End of intrinsicInjectivityRadiusOf_eq_pi_of_subsingleton

/-- At the image of a lift, the metric's intrinsic injectivity radius is half
the angular distance to any nearest distinct point in the deck orbit. -/
theorem intrinsicInjectivityRadiusOf_eq_half_displacement_of_min
    (D : RoundSphereQuotient A 3) (x : S) (γ₀ : D.Γ) (hγ₀ : γ₀ ≠ 1)
    (hmin : ∀ γ : D.Γ, γ ≠ 1 → angle x.val (γ₀ • x : S).val ≤ angle x.val (γ • x : S).val) :
    intrinsicInjectivityRadiusOf D.gQuot D.gQuot_complete (D.proj x) =
      ENNReal.ofReal (angle x.val (γ₀ • x : S).val / 2) := by
  let d := angle x.val (γ₀ • x : S).val
  have hd : 0 ≤ d := angle_nonneg _ _
  have hdπ : d ≤ Real.pi := angle_le_pi _ _
  apply radius_of_framed_ball_iff _ _ _ _ (div_nonneg hd (by norm_num : (0 : ℝ) ≤ 2))
  intro r
  rw [D.framedExp_injOn_ball_iff]
  constructor
  · rintro ⟨_, h⟩
    have h₀ : 2 * r ≤ d := h γ₀ hγ₀
    linarith
  · intro hr
    refine ⟨by linarith [Real.pi_pos], fun γ hγ => ?_⟩
    have h₀ : d ≤ angle x.val (γ • x : S).val := hmin γ hγ
    linarith
-- End of intrinsicInjectivityRadiusOf_eq_half_displacement_of_min

/-- A finite nontrivial spherical deck action realizes the minimum at an actual
nonidentity element, and the intrinsic injectivity radius is half its displacement. -/
theorem exists_min_displacement_injectivityRadius (D : RoundSphereQuotient A 3)
    [Nontrivial D.Γ] (x : S) :
    ∃ γ₀ : D.Γ, γ₀ ≠ 1 ∧
      (∀ γ : D.Γ, γ ≠ 1 → angle x.val (γ₀ • x : S).val ≤ angle x.val (γ • x : S).val) ∧
      intrinsicInjectivityRadiusOf D.gQuot D.gQuot_complete (D.proj x) =
        ENNReal.ofReal (angle x.val (γ₀ • x : S).val / 2) := by
  obtain ⟨η, hη⟩ := exists_ne (1 : D.Γ)
  obtain ⟨γ, hγ, hmin⟩ := Set.exists_min_image {a : D.Γ | a ≠ 1}
    (fun a => angle x.val (a • x : S).val) (Set.toFinite _) ⟨η, hη⟩
  exact ⟨γ, hγ, hmin, D.intrinsicInjectivityRadiusOf_eq_half_displacement_of_min x γ hγ hmin⟩
-- End of exists_min_displacement_injectivityRadius


/-- The actual antipodal quotient has intrinsic injectivity radius π/2 at every
point. Its sole nonidentity deck transformation sends every lift to its antipode. -/
theorem antipodal_intrinsicInjectivityRadiusOf (x : S) :
    let D := roundSphereQuotientOfSphericalSpaceFormGroup Topology.SphericalSpaceFormGroup.antipodal
    intrinsicInjectivityRadiusOf D.gQuot D.gQuot_complete (D.proj x) =
      ENNReal.ofReal (Real.pi / 2) := by
  let D := roundSphereQuotientOfSphericalSpaceFormGroup Topology.SphericalSpaceFormGroup.antipodal
  let τ : D.Γ := ⟨LinearIsometryEquiv.neg ℝ, Or.inr rfl⟩
  have hτx : (τ • x : S).val = -x.val := rfl
  have hτ : τ ≠ 1 := by
    intro he
    have hx : (τ • x : S) = x := by rw [he, one_smul]
    apply ne_neg_of_mem_unit_sphere ℝ x
    exact Subtype.ext ((congrArg Subtype.val hx.symm).trans hτx)
  have hπ : angle x.val (τ • x : S).val = Real.pi := by
    rw [hτx, angle_neg_right, angle_self (ne_zero_of_mem_unit_sphere x), sub_zero]
  change intrinsicInjectivityRadiusOf D.gQuot D.gQuot_complete (D.proj x) = _
  rw [← hπ]
  apply D.intrinsicInjectivityRadiusOf_eq_half_displacement_of_min x τ hτ
  intro γ hγ
  obtain h | h : γ.val = 1 ∨ γ.val = LinearIsometryEquiv.neg ℝ := γ.property
  · exact (hγ (Subtype.ext h)).elim
  · have he : γ = τ := Subtype.ext h
    rw [he]
-- End of antipodal_intrinsicInjectivityRadiusOf


section Scaling

open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] [NeZero (Module.finrank ℝ E)] in
private theorem exp_scale_same (g : SmoothRiemannianMetric I N) (c : ℝ) (hc : 0 < c)
    (p : N) (v : TangentSpace I p) : expMap (scaleMetric c hc g) p v = expMap g p v := by
  classical
  have hconn : LeviCivita (scaleMetric c hc g) = LeviCivita g := lcConn_scaleMetric c hc g
  have hΓ (x : N) (i j k : Fin (Module.finrank ℝ E)) :
      chartChristoffel (scaleMetric c hc g) x i j k (extChartAt I x x) =
      chartChristoffel g x i j k (extChartAt I x x) := by
    have hx := self_mem_chartLeviCivitaGoodSet (I := I) x
    rw [← christoffelSymbolInFrame_chartBasisVecFiber _ x hx,
      ← christoffelSymbolInFrame_chartBasisVecFiber g x hx, hconn]
  have hfield : geodesicVectorField (scaleMetric c hc g) = geodesicVectorField g := by
    funext z
    simp only [geodesicVectorField, chartChristoffelContraction, hΓ]
    rfl
  -- The maximal-geodesic construction uses the metric only through its geodesic spray.
  let F (X : (z : TangentBundle I N) → TangentSpace I.tangent z) : N :=
    if h : ∃ γ : ℝ → N, ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ 0 ∈ J ∧ 1 ∈ J ∧
        ∃ f : ℝ → TangentBundle I N, (∀ t, (f t).proj = γ t) ∧ f 0 = ⟨p, v⟩ ∧
          IsMIntegralCurveOn f X J then Classical.choose h 1 else p
  exact congrArg F hfield

omit [SigmaCompactSpace N] [NeZero (Module.finrank ℝ E)] in
private theorem frame_scale (g : SmoothRiemannianMetric I N)
    (a : ℝ) (ha : 0 < a) (p : N) :
    ∃ T : E ≃L[ℝ] E, (∀ v, ‖T v‖ = a * ‖v‖) ∧
      ∀ v, framedExpMap (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) p (T v) =
        framedExpMap g p v := by
  let h := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g
  -- Express the same tangent vector in the orthonormal frame for each metric.
  let T := (normalFrame g p).trans (normalFrame h p).symm
  have hmatch (v : E) : normalFrame h p (T v) = normalFrame g p v :=
    (normalFrame h p).apply_symm_apply _
  refine ⟨T, fun v => ?_, fun v => ?_⟩
  · rw [← normalFrame_sqrt h p (T v), hmatch]
    change Real.sqrt ((scaleMetric (a ^ 2) _ g).inner p _ _) = _
    rw [scaleMetric_inner, normalFrame_normSq, ← mul_pow, Real.sqrt_sq (by positivity)]
  · change framedExpMap h p (T v) = framedExpMap g p v
    rw [framedExpMap_apply, hmatch, framedExpMap_apply]
    exact exp_scale_same g _ _ p _

end Scaling

end DifferentialGeometry.Geometry.RoundSphereQuotient

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.RoundSphereQuotient

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [SigmaCompactSpace N]

/-- Scaling a complete finite-dimensional Riemannian metric by the square of a
length factor scales its intrinsic injectivity radius by that factor.
The two completeness witnesses specify the intrinsic radius on each side. -/
theorem intrinsicInjectivityRadiusOf_scale_sq
    (g : SmoothRiemannianMetric I N)
    (a : ℝ) (ha : 0 < a) (hg : RiemannianMetricComplete g)
    (haG : RiemannianMetricComplete (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g)) (p : N) :
    intrinsicInjectivityRadiusOf (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) haG p =
      ENNReal.ofReal a * intrinsicInjectivityRadiusOf g hg p := by
  let h := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g
  let e := ENNReal.mulLeftOrderIso (ENNReal.ofReal a)
    (ENNReal.isUnit_iff.mpr ⟨(ENNReal.ofReal_pos.mpr ha).ne', ENNReal.ofReal_ne_top⟩)
  obtain ⟨T, hn, hT⟩ := frame_scale g a ha p
  have hball (v : E) (r : ℝ≥0∞) : T v ∈ eball (0 : E) (e r) ↔ v ∈ eball (0 : E) r := by
    change edist (T v) 0 < e r ↔ edist v 0 < r
    rw [edist_dist, edist_dist, dist_zero_right, dist_zero_right, hn,
      ENNReal.ofReal_mul ha.le]
    exact e.lt_iff_lt (x := ENNReal.ofReal ‖v‖) (y := r)
  let B (k : SmoothRiemannianMetric I N) := {r : ℝ≥0∞ | InjOn (framedExpMap k p) (eball 0 r)}
  have hmem (r : ℝ≥0∞) : e r ∈ B h ↔ r ∈ B g := by
    constructor
    · intro hi u hu v hv he
      apply T.injective
      exact hi ((hball u r).mpr hu) ((hball v r).mpr hv) (by rw [hT, hT, he])
    · intro hi u hu v hv he
      obtain ⟨u', rfl⟩ := T.surjective u
      obtain ⟨v', rfl⟩ := T.surjective v
      exact congrArg T (hi ((hball _ _).mp hu) ((hball _ _).mp hv) (by rwa [← hT, ← hT]))
  have hset : B h = e '' B g := by
    ext z
    obtain ⟨r, rfl⟩ := e.surjective z
    rw [hmem, e.injective.mem_set_image]
  rw [radius_eq_sSup_framed, radius_eq_sSup_framed]
  change sSup (B h) = e (sSup (B g))
  rw [hset, e.map_sSup, sSup_image]
-- End of intrinsicInjectivityRadiusOf_scale_sq

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

/-- A spherical quotient stays compact, hence complete, at every positive scale. -/
theorem scaled_gQuot_complete (D : RoundSphereQuotient A 3) (a : ℝ) (ha : 0 < a) :
    RiemannianMetricComplete (scaleMetric (a ^ 2) (sq_pos_of_pos ha) D.gQuot) := by
  let : CompactSpace D.Q := D.proj_surjective.compactSpace D.proj_smooth.continuous
  exact RiemannianMetricComplete.of_compact _

/-- Measured in the actual metric scaled by a², the nearest distinct lift lies
twice the intrinsic injectivity radius away. Both measurements are intrinsic. -/
theorem exists_min_displacement_scaled_injectivityRadius (D : RoundSphereQuotient A 3)
    [Nontrivial D.Γ] (a : ℝ) (ha : 0 < a) (x : S) :
    let sphereMetric := scaleMetric (a ^ 2) (sq_pos_of_pos ha) gS
    let quotientMetric := scaleMetric (a ^ 2) (sq_pos_of_pos ha) D.gQuot
    ∃ γ₀ : D.Γ, γ₀ ≠ 1 ∧
      (∀ γ : D.Γ, γ ≠ 1 → riemannianEDistOf sphereMetric x (γ₀ • x) ≤
        riemannianEDistOf sphereMetric x (γ • x)) ∧
      intrinsicInjectivityRadiusOf quotientMetric (D.scaled_gQuot_complete a ha) (D.proj x) =
        riemannianEDistOf sphereMetric x (γ₀ • x) / 2 := by
  dsimp only
  obtain ⟨γ₀, hγ₀, hmin, hrad⟩ := D.exists_min_displacement_injectivityRadius x
  have hd (γ : D.Γ) : riemannianEDistOf (scaleMetric (a ^ 2) (sq_pos_of_pos ha) gS) x (γ • x) =
      ENNReal.ofReal (a * angle x.val (γ • x : S).val) := by
    rw [edistOf_scale, Real.sqrt_sq ha.le, riemannianEDistOf_roundMetric_eq_angle (n := 3)
      (by decide), ENNReal.ofReal_mul ha.le]
  refine ⟨γ₀, hγ₀, fun γ hγ => ?_, ?_⟩
  · rw [hd, hd]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmin γ hγ) ha.le)
  · rw [intrinsicInjectivityRadiusOf_scale_sq D.gQuot a ha D.gQuot_complete, hrad, hd,
      ← ENNReal.ofReal_mul ha.le, ← mul_div_assoc,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
-- End of exists_min_displacement_scaled_injectivityRadius

end DifferentialGeometry.Geometry.RoundSphereQuotient
