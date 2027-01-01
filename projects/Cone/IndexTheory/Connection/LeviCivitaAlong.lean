import IndexTheory.Connection.LeviCivitaChart
import IndexTheory.Connection.ExteriorDerivative
import DifferentialGeometry.Geometry.Connection.Connector

/-! # Actual Levi–Civita differentiation along a smooth map -/

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

/-- The actual connector derivative along a map, expressed in a fixed tangent chart. -/
def leviCivitaDifferentialAlongInChart (g : SmoothRiemannianMetric I M) (a : M)
    (q : V → M) (σ : ∀ z, TangentSpace I (q z)) (z : V) : V →L[ℝ] E :=
  (trivToE (I := I) a (q z)).comp
    (((LeviCivita g).connector (⟨q z, σ z⟩ : TangentBundle I M)).comp
      ((mfderiv 𝓘(ℝ, V) I.tangent (fun y => (⟨q y, σ y⟩ : TangentBundle I M)) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem trivToE_mfderiv_model {q : V → M} {z : V}
    (hq : MDifferentiableAt 𝓘(ℝ, V) I q z) (a : M)
    (hz : q z ∈ (chartAt H a).source) (X : V) :
    trivToE (I := I) a (q z) (mfderiv 𝓘(ℝ, V) I q z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X)) =
      fderiv ℝ ((extChartAt I a) ∘ q) z X := by
  change (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ (q z) _ = _
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hz]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I a (q z)))
    (mfderiv I 𝓘(ℝ, E) (extChartAt I a) (q z)
      (mfderiv 𝓘(ℝ, V) I q z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X))) = _
  have h := congrArg (fun L => (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (extChartAt I a (q z))) (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X)))
    (mfderiv_comp z (mdifferentiableAt_extChartAt (I := I) hz) hq)
  rw [mfderiv_eq_fderiv] at h
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using h.symm

/-- The constructed connector differential has the actual pulled-back connection formula. -/
theorem leviCivitaDifferentialAlongInChart_apply
    (g : SmoothRiemannianMetric I M) (a : M) {q : V → M}
    {σ : ∀ z, TangentSpace I (q z)} {z : V}
    (hz : q z ∈ (extChartAt I a).source)
    (hσ : MDifferentiableAt 𝓘(ℝ, V) I.tangent
      (fun y => (⟨q y, σ y⟩ : TangentBundle I M)) z) (X : V) :
    leviCivitaDifferentialAlongInChart g a q σ z X =
      connectionFormDifferential
        (pullbackConnectionForm (leviCivitaConnectionFormInChart g a) ((extChartAt I a) ∘ q))
        (fun y => trivToE (I := I) a (q y) (σ y)) z X := by
  let e := trivializationAt E (TangentSpace I) a
  have hgood : q z ∈ chartLeviCivitaGoodSet (I := I) a := by
    rwa [chartLeviCivitaGoodSet_eq_extChartAt_source]
  have he : q z ∈ e.baseSet := chartLeviCivitaGoodSet_mem_baseSet hgood
  have hq : MDifferentiableAt 𝓘(ℝ, V) I q z :=
    (Bundle.mdifferentiable_proj (TangentSpace I) _).comp z hσ
  have hchart : q z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using hz
  change e.continuousLinearMapAt ℝ (q z)
    ((LeviCivita g).connector ⟨q z, σ z⟩
      (mfderiv 𝓘(ℝ, V) I.tangent (fun y => (⟨q y, σ y⟩ : TangentBundle I M)) z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X))) = _
  rw [(LeviCivita g).connector_mfderiv_eq e he hσ,
    e.continuousLinearMapAt_symmL he]
  change mvfderiv 𝓘(ℝ, V) (fun y => trivToE (I := I) a (q y) (σ y)) z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X) +
    (LeviCivita g).connectionForm e (q z) (mfderiv 𝓘(ℝ, V) I q z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X))
      (trivToE (I := I) a (q z) (σ z)) = _
  rw [connectionFormDifferential_apply, connectionFormCovDeriv,
    mvfderiv_eq_fderiv, connectionForm_leviCivita_apply g a hgood,
    trivToE_mfderiv_model hq a hchart]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, pullbackConnectionForm, Function.comp_apply,
    leviCivitaConnectionFormInChart_apply g a ((extChartAt I a).map_source hz)]

/-- The exterior covariant derivative of the actual connector differential is
curvature acting on the same section, with all connection coefficients produced
from the supplied metric. -/
theorem leviCivitaDifferentialAlongInChart_curvature
    (g : SmoothRiemannianMetric I M) {q : V → M}
    {σ : ∀ z, TangentSpace I (q z)} {z : V}
    (hσ : ContMDiffAt 𝓘(ℝ, V) I.tangent 2
      (fun y => (⟨q y, σ y⟩ : TangentBundle I M)) z) (X Y : V) :
    connectionFormExteriorDerivative
        (pullbackConnectionForm (leviCivitaConnectionFormInChart g (q z))
          ((extChartAt I (q z)) ∘ q))
        (leviCivitaDifferentialAlongInChart g (q z) q σ) z X Y =
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (q z)
        (DifferentialGeometry.Geometry.Curvature.riemannOp (cov := LeviCivita g) (q z)
          (mfderiv 𝓘(ℝ, V) I q z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X)) (mfderiv 𝓘(ℝ, V) I q z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm Y)) (σ z)) := by
  let a := q z
  let e := trivializationAt E (TangentSpace I) a
  let F : V → E := (extChartAt I a) ∘ q
  let s : V → E := fun y => trivToE (I := I) a (q y) (σ y)
  let C := leviCivitaConnectionFormInChart g a
  let A := pullbackConnectionForm C F
  have he : q z ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) a
  have hq : ContMDiffAt 𝓘(ℝ, V) I 2 q z :=
    (contMDiffAt_proj (TangentSpace I)).comp z hσ
  have hF : ContDiffAt ℝ 2 F z :=
    ((contMDiffAt_extChartAt' (I := I) (mem_chart_source H a)).comp z hq).contDiffAt
  have hs : ContDiffAt ℝ 2 s z := by
    have hc := ((e.contMDiffAt_iff (IB := I) (e.mem_source.mpr he)).mp hσ).2
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)
  have hC : DifferentiableAt ℝ C (F z) :=
    leviCivitaConnectionFormInChart_differentiableAt g a (mem_extChartAt_target a)
  have hCF : DifferentiableAt ℝ (fun y => C (F y)) z :=
    hC.comp z (hF.differentiableAt (by norm_num))
  have hA : DifferentiableAt ℝ A z :=
    hCF.clm_comp ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hη : leviCivitaDifferentialAlongInChart g a q σ =ᶠ[𝓝 z]
      connectionFormDifferential A s := by
    have hnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by norm_num)).mp hσ
    have hbase := hq.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) a).mem_nhds (mem_extChartAt_source (I := I) a))
    filter_upwards [hnear, hbase] with y hy hb
    ext U
    exact leviCivitaDifferentialAlongInChart_apply g a hb
      (hy.mdifferentiableAt (by norm_num)) U
  have hD : connectionFormExteriorDerivative A
      (leviCivitaDifferentialAlongInChart g a q σ) z X Y =
      connectionFormExteriorDerivative A (connectionFormDifferential A s) z X Y := by
    have hX : (fun y => leviCivitaDifferentialAlongInChart g a q σ y X) =ᶠ[𝓝 z]
        fun y => connectionFormDifferential A s y X := hη.mono fun y hy => congrArg (fun L => L X) hy
    have hY : (fun y => leviCivitaDifferentialAlongInChart g a q σ y Y) =ᶠ[𝓝 z]
        fun y => connectionFormDifferential A s y Y := hη.mono fun y hy => congrArg (fun L => L Y) hy
    simp only [connectionFormExteriorDerivative, hX.fderiv_eq, hY.fderiv_eq, hη.self_of_nhds]
  change connectionFormExteriorDerivative A
    (leviCivitaDifferentialAlongInChart g a q σ) z X Y = _
  rw [hD, connectionFormExteriorDerivative_differential hA hs,
    connectionFormCurvature_pullback hC hF]
  change connectionFormCurvature (leviCivitaConnectionFormInChart g a)
    (extChartAt I a a) (fderiv ℝ F z X) (fderiv ℝ F z Y) (s z) = _
  rw [leviCivitaConnectionFormInChart_curvature]
  have hback (W : TangentSpace I a) :
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) a).symm
        (trivToE (I := I) a a W) = W := by
    rw [trivToE_self_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [← trivToE_mfderiv_model (hq.mdifferentiableAt (by norm_num)) a (mem_chart_source H a) X,
    ← trivToE_mfderiv_model (hq.mdifferentiableAt (by norm_num)) a (mem_chart_source H a) Y]
  change _ = _
  simp only [s, a, hback]

end DifferentialGeometry.Geometry.Connection
