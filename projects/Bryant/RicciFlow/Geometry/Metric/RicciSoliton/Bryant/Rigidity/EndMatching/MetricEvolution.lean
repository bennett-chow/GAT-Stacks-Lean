/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ChartGram
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Critical
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Operator.HessianComposition

/-! # Exact evolution of the normal-flow angular metric

We apply Hessian naturality to the squared potential, whose pullback is the ordinary
squared Euclidean norm. Differentiation of radial orthogonality and Koszul's formula
then identify the radial derivative of the angular metric with its Ricci tensor.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Hessian naturality for a genuine metric and a scalar agreeing with the partial
pullbacks on a neighborhood of an exterior point. -/
theorem pullback_hessian_of_germs {x : Euc 4} (hx : x ∈ C.chart.source)
    (h : SmoothRiemannianMetric I₄ (Euc 4))
    (hh : (fun y : Euc 4 => tangentBilinearFormToModel y (h.inner y)) =ᶠ[𝓝 x] C.gram)
    (u : C^∞⟮I₄, M; ℝ⟯) (H : C^∞⟮I₄, Euc 4; ℝ⟯)
    (hH : (H : Euc 4 → ℝ) =ᶠ[𝓝 x] (u : M → ℝ) ∘ C.chart) (v w : Euc 4) :
    hessFun h H x v w = hessFun g u (C.chart x)
      (mfderiv I₄ I₄ C.chart x v) (mfderiv I₄ I₄ C.chart x w) := by
  obtain ⟨s, hs, hopen, hxs⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hh hH) (C.chart.open_source.mem_nhds hx))
  let U : TopologicalSpace.Opens (Euc 4) := ⟨s, hopen⟩
  have hU : (U : Set (Euc 4)) ⊆ C.chart.source := fun y hy => (hs hy).2
  let V : TopologicalSpace.Opens M :=
    ⟨(C.chart : Euc 4 → M) '' (U : Set (Euc 4)), image_opens_isOpen C.chart hU⟩
  let Φ : U ≃ₘ⟮I₄, I₄⟯ V := PartialDiffeomorph.toOpensDiffeo C.chart hU
  let p : U := ⟨x, hxs⟩
  let uV : C^∞⟮I₄, V; ℝ⟯ := ⟨fun y => u (y : M), u.contMDiff.comp contMDiff_subtype_val⟩
  have hΦ (y : U) (v : TangentSpace I₄ y) :
      mfderiv I₄ I₄ Φ y v = mfderiv I₄ I₄ C.chart (y : Euc 4) v :=
    PartialDiffeomorph.mfderiv_toOpensDiffeo C.chart hU y v
  have hg : h.restrictOpen U = Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    simp only [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner, hΦ]
    exact DFunLike.congr_fun (DFunLike.congr_fun (hs y.property).1.1 a) b
  have he : (fun y : U => H (y : Euc 4)) = (uV.comp Φ.toContMDiffMap : U → ℝ) := by
    funext y
    exact (hs y.property).1.2
  have hl := hessFun_restrictOpen h U H p v w
  rw [mfderiv_subtype_val_apply (I := I₄) U p v, mfderiv_subtype_val_apply (I := I₄) U p w] at hl
  change hessFun _ _ (p : Euc 4) v w = _
  rw [← hl, hg, he]
  apply (hessFun_pullbackCross (g.restrictOpen V) Φ uV p v w).trans
  change hessFun (g.restrictOpen V) (fun y : V => u (y : M)) (Φ p) _ _ = _
  rw [hessFun_restrictOpen, mfderiv_subtype_val_apply (I := I₄) V (Φ p),
    mfderiv_subtype_val_apply (I := I₄) V (Φ p)]
  exact congrArg₂ (fun a b : TangentSpace I₄ (C.chart x) => hessFun g u (C.chart x) a b)
    (hΦ p v) (hΦ p w)

omit [T2Space M] in
/-- Before normalization, the radial Gram pairing has the same scalar coefficient. -/
theorem radial_gram {x : Euc 4} (hx : x ∈ C.chart.source) (w : Euc 4) :
    C.gram x x w = (1 - metricScalarAt g (C.chart x))⁻¹ * ⟪x, w⟫_ℝ := by
  have hr := C.radial_inner hx w
  change C.gram x (‖x‖⁻¹ • x) w = _ at hr
  simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left] at hr
  have hn := C.start_pos.trans ((C.source_iff x).mp hx)
  field_simp [hn.ne'] at hr ⊢
  linarith only [hr]

/-- Symmetry in the last two slots persists after Cartesian differentiation. -/
theorem gram_derivative_symm {x : Euc 4} (hx : x ∈ C.chart.source) (a v w : Euc 4) :
    fderiv ℝ C.gram x a v w = fderiv ℝ C.gram x a w v := by
  have hd := ((C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hl := (hd.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hr := (hd.clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const v x)
  have he : (fun y : Euc 4 => C.gram y v w) = (fun y => C.gram y w v) :=
    funext (fun y => g.symm _ _ _)
  have hh := congrArg (fun L : Euc 4 →L[ℝ] ℝ => L a)
    (hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall (congrFun he))))
  simpa using hh

set_option maxHeartbeats 500000 in
-- The bilinear Gram field generates three nested operator derivatives.
/-- Differentiated radial Gram pairing tested in a tangential slot. -/
theorem radial_gram_derivative {x : Euc 4} (hx : x ∈ C.chart.source)
    (hR : metricScalarAt g (C.chart x) < 1) (v w : Euc 4) (hw : ⟪x, w⟫_ℝ = 0) :
    fderiv ℝ C.gram x v x w + C.gram x v w =
      (1 - metricScalarAt g (C.chart x))⁻¹ * ⟪v, w⟫_ℝ := by
  have hd := ((C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hR' := ((metricScalar_smooth g).contMDiffAt.comp x
    (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hx))).contDiffAt
  let a := fun y : Euc 4 => (1 - metricScalarAt g (C.chart y))⁻¹
  have ha : DifferentiableAt ℝ a x :=
    ((differentiableAt_const (c := (1 : ℝ))).sub (hR'.differentiableAt (by simp))).inv
      (sub_pos.mpr hR).ne'
  have hl := (hd.clm_apply (hasFDerivAt_id x)).clm_apply (hasFDerivAt_const w x)
  have hr := ha.hasFDerivAt.mul ((innerSL ℝ w).hasFDerivAt)
  have he : (fun y : Euc 4 => C.gram y y w) =ᶠ[𝓝 x] fun y => a y * (innerSL ℝ w) y := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    rw [C.radial_gram hy w, innerSL_apply_apply, real_inner_comm w y]
  have hh := congrArg (fun L : Euc 4 →L[ℝ] ℝ => L v)
    (hl.unique (hr.congr_of_eventuallyEq he))
  simpa [a, real_inner_comm x w, hw, real_inner_comm v w, add_comm] using hh

/-- A Cartesian derivative of the Gram field in the unnormalized radial direction. -/
theorem gram_radial_evolution [T3Space M] (hsol : PositiveSolitonChart g f) {x : Euc 4}
    (hx : x ∈ C.chart.source) (hR : metricScalarAt g (C.chart x) < 1) (v w : Euc 4)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0) :
    2 * C.gram x v w + fderiv ℝ C.gram x x v w =
      2 * ‖x‖ * (1 - metricScalarAt g (C.chart x))⁻¹ *
        ricciTensor g (C.chart x) (mfderiv I₄ I₄ C.chart x v) (mfderiv I₄ I₄ C.chart x w) := by
  obtain ⟨h, hh⟩ := C.exists_metric_germ hx
  let H : C^∞⟮I₄, Euc 4; ℝ⟯ := ⟨fun y => ‖y‖ ^ 2, (contDiff_norm_sq ℝ).contMDiff⟩
  let φ := fun t : ℝ => t ^ 2
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.pow 2
  let u : C^∞⟮I₄, M; ℝ⟯ := ⟨fun p => φ (f p), hφ.contMDiff.comp f.contMDiff⟩
  have he : (H : Euc 4 → ℝ) =ᶠ[𝓝 x] (u : M → ℝ) ∘ C.chart := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    exact congrArg (· ^ 2) (C.potential_eq y hy).symm
  let Γ : Euc 4 := (LeviCivita h) (fun _ : Euc 4 => w) x v
  let p := C.chart x
  let V := mfderiv I₄ I₄ C.chart x v
  let W := mfderiv I₄ I₄ C.chart x w
  have hder : mvfderiv I₄ f p V = 0 := by
    have hg := C.gradient_chart hx v
    rw [inner_gradFun, real_inner_smul_left, hv, mul_zero] at hg
    exact hg
  have hr : hessFun g u p V W = 2 * ‖x‖ * ricciTensor g p V W := by
    change hessFun g (fun p => φ (f p)) p V W = _
    rw [hessFun_comp g hφ f.contMDiff, hder, mul_zero, zero_mul, zero_add,
      BryantComparison.Local.hessian_eq_ricci hsol p V W, show deriv φ (f p) = 2 * ‖x‖ by
        simp [φ, p, C.potential_eq x hx]]
  have hl : hessFun h H x v w = 2 * ⟪v, w⟫_ℝ - 2 * ⟪x, Γ⟫_ℝ := by
    rw [hessFun_eq_fderiv_fderiv_sub_connection h H.contMDiff.contDiff x v w]
    change fderiv ℝ (fderiv ℝ (fun y : Euc 4 => ‖y‖ ^ 2)) x v w -
      fderiv ℝ (fun y : Euc 4 => ‖y‖ ^ 2) x Γ = _
    rw [fderiv_norm_sq]
    let L : Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ := innerSL ℝ
    have hd := L.hasFDerivAt (x := x)
    have h₂ : fderiv ℝ (⇑L + ⇑L) x v w =
        ⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ :=
      congrArg (fun G : Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ => G v w) (hd.add hd).fderiv
    simpa [L, two_smul, two_mul] using h₂
  have hH := (C.pullback_hessian_of_germs hx h hh u H he v w).trans hr
  rw [hl] at hH
  let a := (1 - metricScalarAt g p)⁻¹
  have hΓ : a * ⟪x, Γ⟫_ℝ = (1 / 2 : ℝ) * (fderiv ℝ C.gram x v x w +
      fderiv ℝ C.gram x w x v - fderiv ℝ C.gram x x v w) := by
    have hk := C.koszul_of_germ hx h hh v w x
    change C.gram x Γ x = _ at hk
    rw [show C.gram x Γ x = C.gram x x Γ from g.symm _ _ _, C.radial_gram hx Γ,
      MetricKoszul.koszul_cov_apply, C.gram_derivative_symm hx v w x,
      C.gram_derivative_symm hx w v x] at hk
    exact hk
  have h₁ := C.radial_gram_derivative hx hR v w hw
  have h₂ := C.radial_gram_derivative hx hR w v hv
  rw [show C.gram x w v = C.gram x v w from g.symm _ _ _, real_inner_comm v w] at h₂
  change _ = a * ⟪v, w⟫_ℝ at h₁ h₂
  change _ = 2 * ‖x‖ * a * ricciTensor g p V W
  linarith only [h₁, h₂, hΓ, congrArg (a * ·) hH]

/-- Angular level tensor of the actual Ricci curvature in the transported chart. -/
def angularRicciForm (s : ℝ) (θ v w : Euc 4) : ℝ :=
  s ^ 2 * ricciTensor g (C.chart (s • θ))
    (mfderiv I₄ I₄ C.chart (s • θ) (angularPart θ v))
    (mfderiv I₄ I₄ C.chart (s • θ) (angularPart θ w))

/-- A projected angular direction is orthogonal to its unit radius. -/
theorem inner_angularPart (θ v : Euc 4) (hθ : ‖θ‖ = 1) : ⟪θ, angularPart θ v⟫_ℝ = 0 := by
  simp [angularPart, inner_sub_right, real_inner_smul_right, hθ]

/-- In the transported angular chart the exact metric evolution is twice tangential
Ricci divided by the squared speed of the potential. -/
theorem hasDerivAt_angularForm [T3Space M] (hsol : PositiveSolitonChart g f) {s : ℝ}
    (hs : C.start < s) {θ : Euc 4} (hθ : ‖θ‖ = 1) (v w : Euc 4)
    (hR : metricScalarAt g (C.chart (s • θ)) < 1) :
    HasDerivAt (fun t => C.angularForm t θ v w)
      (2 * (1 - metricScalarAt g (C.chart (s • θ)))⁻¹ * C.angularRicciForm s θ v w) s := by
  let x := s • θ
  let V := angularPart θ v
  let W := angularPart θ w
  have hsp := C.start_pos.trans hs
  have hx := C.ray_mem hs hθ
  have hn : ‖x‖ = s := by simp [x, norm_smul, hθ, abs_of_pos hsp]
  have horth (z : Euc 4) : ⟪x, angularPart θ z⟫_ℝ = 0 := by
    simp [x, real_inner_smul_left, inner_angularPart θ z hθ]
  have hm := C.gram_radial_evolution hsol hx hR V W (horth v) (horth w)
  have hd := ((C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hc := (hd.clm_apply (hasFDerivAt_const V x)).clm_apply (hasFDerivAt_const W x)
  have ht : HasDerivAt (fun t : ℝ => t • θ) θ s := by simpa using (hasDerivAt_id s).smul_const θ
  have hh := ((hasDerivAt_pow 2 s).mul (hc.comp_hasDerivAt s ht))
  apply hh.congr_deriv
  change _ = 2 * _ * (s ^ 2 * _)
  have hd' : fderiv ℝ C.gram x x V W = s * fderiv ℝ C.gram x θ V W := by
    simp [x, map_smul]
  change 2 * C.gram x V W + fderiv ℝ C.gram x x V W = _ at hm
  rw [hd', hn] at hm
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  change 2 * s * (C.gram x V W) + s ^ 2 * fderiv ℝ C.gram x θ V W = _
  linarith only [congrArg (s * ·) hm]

end BryantBlueprint.NormalEndChart
