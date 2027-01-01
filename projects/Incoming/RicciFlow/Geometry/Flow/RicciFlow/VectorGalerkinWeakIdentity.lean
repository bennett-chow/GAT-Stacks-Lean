/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinStability

/-!
# Time-tested physical finite vector evolution

The moving metric and volume contribute twice Ricci plus scalar mass under time reversal.
The actual finite adjoint equation cancels the scalar term and leaves Ricci minus Dirichlet.
Compact support supplies spatial domains; one-sided calculus retains the terminal endpoint
without requiring a terminal derivative of the coefficient path. No PDE limit is asserted.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem compact_vector_pair_domains
    (g : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    Integrable (fun x => g.inner x (U x) (W x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun W x).toLinearMap) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => ricciTensor g x (U x) (W x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => metricScalarAt g x * g.inner x (U x) (W x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hg := metricFamilySmoothOn_stationary g (RealTimeInterval.univ 0)
  have he : Continuous (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun W x).toLinearMap) := by
    rw [← continuousOn_univ]
    exact (hg.covariantEnergyPair_jointContMDiffOn U W).continuousOn.comp
      (f := fun x : M => (x, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨mem_univ x, by simp [RealTimeInterval.univ]⟩)
  have hr : Continuous (fun x => ricciTensor g x (U x) (W x)) := by
    rw [← continuousOn_univ]
    exact (hg.ricciPair_continuousOn U W).comp
      (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp [RealTimeInterval.univ], mem_univ x⟩)
  have hR : Continuous (fun x => metricScalarAt g x) := by
    rw [← continuousOn_univ]
    exact hg.metricScalar_continuousOn.comp
      (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp [RealTimeInterval.univ], mem_univ x⟩)
  have hc : ∀ x ∉ tsupport (U : ∀ y, TangentSpace I y),
      (LeviCivita g).toFun U x = 0 := by
    intro x hx
    have h := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (U.contMDiff.mdifferentiable (by simp) x) (mdifferentiableAt_zeroSection ..)
      univ_mem (notMem_tsupport_iff_eventuallyEq.mp hx)
    change (LeviCivita g) U x = (LeviCivita g) 0 x at h
    simpa using h
  refine ⟨(contMDiff_metric_inner g U W).continuous.integrable_of_hasCompactSupport ?_,
    he.integrable_of_hasCompactSupport ?_, hr.integrable_of_hasCompactSupport ?_,
    (hR.mul (contMDiff_metric_inner g U W).continuous).integrable_of_hasCompactSupport ?_⟩
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hz, (g.inner x).map_zero₂]
  · exact HasCompactSupport.intro hU fun x hx => by
      rw [hc x hx]
      simp [MetricFiberData.inner]
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hz, (ricciTensor g x).map_zero₂]
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      change metricScalarAt g x * g.inner x (U x) (W x) = 0
      rw [hz, (g.inner x).map_zero₂, mul_zero]

private def ricciPairingFunctional (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (z : V) : V →L[ℝ] ℝ :=
  ({ toFun := fun u => ∫ x, ricciTensor g x (J u x) (J z x)
        ∂riemannianVolumeMeasure I M g
     map_add' := fun u v => by
       simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply,
         (ricciTensor g _).map_add₂]
       exact integral_add (compact_vector_pair_domains g (J u) (J z) (hJ u)).2.2.1
         (compact_vector_pair_domains g (J v) (J z) (hJ v)).2.2.1
     map_smul' := fun a u => by
       simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
         (ricciTensor g _).map_smul₂, smul_eq_mul]
       exact integral_const_mul _ _ } : V →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem ricciPairingFunctional_continuousOn
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (z : V) :
    ContinuousOn (fun t => ricciPairingFunctional (S.family.metric t) J hJ z) D.regular := by
  rw [continuousOn_clm_apply]
  intro u
  change ContinuousOn (fun t => ∫ x, ricciTensor (S.family.metric t) x (J u x) (J z x)
    ∂riemannianVolumeMeasure I M (S.family.metric t)) D.regular
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
  · intro α i j
    exact ((chartGramMatrix_joint_contMDiffOn S.family.metric D.regular
      (fun p hp => (hS.smoothMetric.metricCLMSmoothAt
        (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt) α i j).continuousOn)
  · exact hS.smoothMetric.ricciPair_continuousOn (J u) (J z)
  · exact hJ u
  · intro t _ x hx
    have hz : J u x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
    rw [hz, (ricciTensor _ x).map_zero₂]

/-- The actual finite equation and moving metric-volume variation give Ricci minus Dirichlet.
    Only the right derivative of the supplied solution before the final endpoint is used. -/
theorem IsReversedVectorGalerkinOn.hasDerivWithinAt_mass_pairing
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)}
    {c T : ℝ} {γ : ℝ → V} (hγ : IsReversedVectorGalerkinOn S J hJ c T γ)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) (hreg : c - t ∈ D.regular) (z : V) :
    HasDerivWithinAt (fun s => vectorGalerkinMass (S.family.metric (c - s)) J hJ (γ s) z)
      ((∫ x, ricciTensor (S.family.metric (c - t)) x (J (γ t) x) (J z x)
        ∂riemannianVolumeMeasure I M (S.family.metric (c - t))) -
      vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) z) (Ici (0 : ℝ)) t := by
  obtain ⟨w, hw, hweak⟩ := hγ.2 t ht
  obtain ⟨_, he, hr, hq⟩ := compact_vector_pair_domains
    (S.family.metric (c - t)) (J (γ t)) (J z) (hJ (γ t))
  let m : ℝ → V →L[ℝ] V →L[ℝ] ℝ :=
    fun s => vectorGalerkinMass (S.family.metric s) J hJ
  have hm : HasDerivAt m (deriv m (c - t)) (c - t) :=
    DifferentiableAt.hasDerivAt (𝕜 := ℝ) (f := m) (x := c - t)
      (differentiableAt_vectorGalerkinMass S hS J hJ hreg)
  have hd : HasDerivAt (fun s => m (c - s)) (((0 : ℝ) - 1) • deriv m (c - t)) t :=
    HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (F := V →L[ℝ] V →L[ℝ] ℝ)
      (g₁ := m) (h := fun s => c - s) t hm
      ((hasDerivAt_const t c).sub (hasDerivAt_id t))
  have hdw : HasDerivWithinAt (fun s => m (c - s))
      (((0 : ℝ) - 1) • deriv m (c - t)) (Ici (0 : ℝ)) t :=
    HasDerivAt.hasDerivWithinAt (f := fun s => m (c - s)) hd
  have hp₁ : HasDerivWithinAt (fun s => m (c - s) (γ s))
      ((((0 : ℝ) - 1) • deriv m (c - t)) (γ t) + m (c - t) w) (Ici (0 : ℝ)) t :=
    HasDerivWithinAt.clm_apply (𝕜 := ℝ) (F := V) (G := V →L[ℝ] ℝ)
      (c := fun s => m (c - s)) (u := γ) hdw hw
  have hp : HasDerivWithinAt (fun s => m (c - s) (γ s) z)
      (((((0 : ℝ) - 1) • deriv m (c - t)) (γ t) + m (c - t) w) z + m (c - t) (γ t) 0)
      (Ici (0 : ℝ)) t :=
    HasDerivWithinAt.clm_apply (𝕜 := ℝ) (F := V) (G := ℝ)
      (c := fun s => m (c - s) (γ s)) (u := fun _ => z) hp₁
      (hasDerivWithinAt_const t (Ici (0 : ℝ)) z)
  apply hp.congr_deriv
  have hneg : -(deriv m (c - t) (γ t) z) =
      ∫ x, 2 * ricciTensor (S.family.metric (c - t)) x (J (γ t) x) (J z x) +
        metricScalarAt (S.family.metric (c - t)) x *
          (S.family.metric (c - t)).inner x (J (γ t) x) (J z x)
          ∂riemannianVolumeMeasure I M (S.family.metric (c - t)) := by
    rw [deriv_vectorGalerkinMass_apply S hS J hJ hreg, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have ha := hweak z
  have hsum := integral_add (he.add hr) hq
  simp only [Pi.add_apply] at hsum
  rw [vectorAdjointForm_apply, hsum, integral_add he hr] at ha
  change ((((0 : ℝ) - 1) • deriv m (c - t)) (γ t) + m (c - t) w) z +
    m (c - t) (γ t) 0 = _
  simp only [zero_sub, add_apply, map_zero, add_zero, smul_apply,
    smul_eq_mul, neg_one_mul]
  rw [hneg, integral_add (hr.const_mul 2) hq, integral_const_mul, vectorDirichletForm_apply]
  change _ + vectorGalerkinMass (S.family.metric (c - t)) J hJ w z = _
  linarith

/-- Every actual finite solution satisfies the physical endpoint and vanishing-endpoint
    time-test identities, with all spatial and temporal integral domains established. -/
theorem IsReversedVectorGalerkinOn.weak_identity
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)}
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {γ : ℝ → V} (hγ : IsReversedVectorGalerkinOn S J hJ c T γ) :
    ∀ z : V,
    let g := fun t => S.family.metric (c - t)
    let m := fun t => vectorGalerkinMass (g t) J hJ (γ t) z
    let H := fun t => vectorDirichletForm (g t) J hJ (γ t) z
    let R := fun t => ∫ x, ricciTensor (g t) x (J (γ t) x) (J z x)
      ∂riemannianVolumeMeasure I M (g t)
    (∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun x => (g t).inner x (J (γ t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => (MetricFiberData.hom (tangentMetricData (g t) x).metric
        (tangentMetricData (g t) x).metric).inner
        ((LeviCivita (g t)).toFun (J (γ t)) x).toLinearMap
        ((LeviCivita (g t)).toFun (J z) x).toLinearMap)
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => ricciTensor (g t) x (J (γ t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => metricScalarAt (g t) x *
        (g t).inner x (J (γ t) x) (J z x)) (riemannianVolumeMeasure I M (g t))) ∧
    ContinuousOn m (Icc (0 : ℝ) T) ∧
    ContinuousOn H (Icc (0 : ℝ) T) ∧
    ContinuousOn R (Icc (0 : ℝ) T) ∧
    IntervalIntegrable m volume 0 T ∧
    IntervalIntegrable H volume 0 T ∧
    IntervalIntegrable R volume 0 T ∧
    (∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt m (R t - H t) (Ici (0 : ℝ)) t) ∧
    ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η →
      IntervalIntegrable (fun t => deriv η t * m t) volume 0 T ∧
      IntervalIntegrable (fun t => η t * H t) volume 0 T ∧
      IntervalIntegrable (fun t => η t * R t) volume 0 T ∧
      IntervalIntegrable (fun t => η t * (R t - H t)) volume 0 T ∧
      IntervalIntegrable (fun t => deriv η t * m t + η t * (R t - H t)) volume 0 T ∧
      η T * m T - η 0 * m 0 =
        ∫ t in (0 : ℝ)..T, deriv η t * m t + η t * (R t - H t) ∧
      (η 0 = 0 → η T = 0 →
        (∫ t in (0 : ℝ)..T, deriv η t * m t) =
          ∫ t in (0 : ℝ)..T, η t * (H t - R t)) := by
  intro z
  dsimp only
  let m := fun t => vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) z
  let H := fun t => vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) z
  let R := fun t => ∫ x, ricciTensor (S.family.metric (c - t)) x (J (γ t) x) (J z x)
    ∂riemannianVolumeMeasure I M (S.family.metric (c - t))
  have hm : ContinuousOn m (Icc (0 : ℝ) T) := by
    have hf := vectorGalerkinMass_continuousOn (G := S.family)
      hS.smoothMetric (K := D.regular) Subset.rfl J hJ
    exact ((hf.comp (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
      hγ.1).clm_apply continuousOn_const
  have hH : ContinuousOn H (Icc (0 : ℝ) T) := by
    have hf := vectorDirichletForm_continuousOn hS.smoothMetric
      (K := D.regular) Subset.rfl J hJ
    exact ((hf.comp (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
      hγ.1).clm_apply continuousOn_const
  have hR : ContinuousOn R (Icc (0 : ℝ) T) :=
    ((ricciPairingFunctional_continuousOn S hS J hJ z).comp
      (continuous_const.sub continuous_id).continuousOn hreg).clm_apply hγ.1
  have hd : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt m (R t - H t) (Ici (0 : ℝ)) t :=
    fun t ht => hγ.hasDerivWithinAt_mass_pairing hS ht (hreg t ⟨ht.1, ht.2.le⟩) z
  refine ⟨fun t _ => compact_vector_pair_domains
    (S.family.metric (c - t)) (J (γ t)) (J z) (hJ (γ t)), hm, hH, hR,
    hm.intervalIntegrable_of_Icc hT.le, hH.intervalIntegrable_of_Icc hT.le,
    hR.intervalIntegrable_of_Icc hT.le, hd, ?_⟩
  intro η hη
  have hi₁ : IntervalIntegrable (fun t => deriv η t * m t) volume 0 T :=
    ((hη.continuous_deriv_one.continuousOn).mul hm).intervalIntegrable_of_Icc hT.le
  have hiH : IntervalIntegrable (fun t => η t * H t) volume 0 T :=
    (hη.continuous.continuousOn.mul hH).intervalIntegrable_of_Icc hT.le
  have hiR : IntervalIntegrable (fun t => η t * R t) volume 0 T :=
    (hη.continuous.continuousOn.mul hR).intervalIntegrable_of_Icc hT.le
  have hi₂ : IntervalIntegrable (fun t => η t * (R t - H t)) volume 0 T :=
    (hη.continuous.continuousOn.mul (hR.sub hH)).intervalIntegrable_of_Icc hT.le
  have hi := hi₁.add hi₂
  have he : (∫ t in (0 : ℝ)..T, deriv η t * m t + η t * (R t - H t)) =
      η T * m T - η 0 * m 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le
      (hη.continuous.continuousOn.mul hm) _ hi
    intro t ht
    exact (((hη.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt).mul
      (hd t ⟨ht.1.le, ht.2⟩)).mono (fun y hy => ht.1.le.trans hy.le)
  refine ⟨hi₁, hiH, hiR, hi₂, hi, he.symm, ?_⟩
  intro h0 hT0
  rw [intervalIntegral.integral_add hi₁ hi₂, h0, hT0, zero_mul, zero_mul, sub_self] at he
  have hneg : (∫ t in (0 : ℝ)..T, η t * (H t - R t)) =
      -(∫ t in (0 : ℝ)..T, η t * (R t - H t)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hneg]
  linarith

/-- The named canonical finite evolution satisfies both physical time-test identities for
    arbitrary completed initial data. Its scalar bound and injectivity are producer inputs only. -/
theorem vectorGalerkinPath_weak_identity
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (u : TensorL2 1 0 (S.family.metric c)) (z : V) :
    let γ := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u
    let g := fun t => S.family.metric (c - t)
    let m := fun t => vectorGalerkinMass (g t) J hJ (γ t) z
    let H := fun t => vectorDirichletForm (g t) J hJ (γ t) z
    let R := fun t => ∫ x, ricciTensor (g t) x (J (γ t) x) (J z x)
      ∂riemannianVolumeMeasure I M (g t)
    ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η →
      IntervalIntegrable (fun t => deriv η t * m t) volume 0 T ∧
      IntervalIntegrable (fun t => η t * H t) volume 0 T ∧
      IntervalIntegrable (fun t => η t * R t) volume 0 T ∧
      IntervalIntegrable (fun t => η t * (R t - H t)) volume 0 T ∧
      IntervalIntegrable (fun t => deriv η t * m t + η t * (R t - H t)) volume 0 T ∧
      η T * m T - η 0 * m 0 =
        ∫ t in (0 : ℝ)..T, deriv η t * m t + η t * (R t - H t) ∧
      (η 0 = 0 → η T = 0 →
        (∫ t in (0 : ℝ)..T, deriv η t * m t) =
          ∫ t in (0 : ℝ)..T, η t * (H t - R t)) := by
  exact ((vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u).weak_identity
    hS hT hreg z).2.2.2.2.2.2.2.2

end DifferentialGeometry.PDE.RicciFlow
end
