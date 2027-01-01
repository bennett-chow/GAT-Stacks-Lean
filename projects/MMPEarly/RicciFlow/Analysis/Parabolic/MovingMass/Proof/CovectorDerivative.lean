/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.GeometricTimeDerivatives
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.PhysicalPairing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import DifferentialGeometry.Geometry.Metric.Family.InverseMetric.Regularity

/-! Actual inverse-metric differentiation in the original tangent norm. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance modelComplete : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance dualNorm (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
private local instance dualSpace (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
private local instance sharpMapNorm (x : M) :
    NormedAddCommGroup ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] E))
private local instance sharpMapSpace (x : M) :
    NormedSpace ℝ ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] E))
private local instance metricMapNorm (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
private local instance metricMapSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))

omit [T2Space M] [SigmaCompactSpace M] in
/-- Positive definiteness makes the actual metric map to the continuous dual invertible. -/
theorem metric_inner_isInvertible (g : SmoothRiemannianMetric I M) (x : M) :
    (g.inner x).IsInvertible := by
  let e :=
    ((metricFlatMap (I := I) g x).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  exact ⟨e, by ext v w; rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- The inverse continuous dual map is the same physical musical inverse. -/
theorem metric_inner_inverse_apply (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    (g.inner x).inverse α = metricSharp g x α.toLinearMap := by
  apply (metric_inner_isInvertible g x).injective
  rw [(metric_inner_isInvertible g x).self_apply_inverse]
  ext w
  exact (inner_metricSharp g x α.toLinearMap w).symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- Coefficientwise smoothness gives smoothness of the original continuous metric map. -/
theorem metric_inner_contDiffOn {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g) (x : M) :
    ContDiffOn ℝ ∞ (fun t => ((g t).inner x : E →L[ℝ] E →L[ℝ] ℝ)) D.regular := by
  exact contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr (hg.coeff x v)

omit [T2Space M] [SigmaCompactSpace M] in
/-- Smooth metric inversion retains the original tangent-space norm and topology. -/
theorem metricSharp_contDiffAt {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (fun r => metricSharp (g r) x α.toLinearMap) t := by
  have hm : ContDiffAt ℝ ∞ (fun r => ((g r).inner x : E →L[ℝ] E →L[ℝ] ℝ)) t :=
    (metric_inner_contDiffOn g hg x).contDiffAt (D.regular_isOpen.mem_nhds ht)
  have hinv : ((g t).inner x : E →L[ℝ] E →L[ℝ] ℝ).IsInvertible :=
    metric_inner_isInvertible (g t) x
  have hi0 : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse : (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) →L[ℝ] E)
      ((g t).inner x) := hinv.contDiffAt_map_inverse
  have hi := hi0.comp t hm
  have ha := hi.clm_apply (contDiffAt_const (c := (α : E →L[ℝ] ℝ)))
  convert ha using 1 <;> try rfl
  apply heq_of_eq
  funext r
  exact (metric_inner_inverse_apply (g r) x α).symm

omit [SigmaCompactSpace M] in
/-- Ricci flow differentiates the cometric with the positive twice-Ricci sign. -/
theorem covector_point_derivative [BoundarylessManifold I M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    HasDerivAt (fun r => covPair (S.base.metric r) x α β)
      (2 * ricciTensor (S.base.metric t) x
        (metricSharp (S.base.metric t) x α.toLinearMap)
        (metricSharp (S.base.metric t) x β.toLinearMap)) t := by
  let g := S.base.metric
  let B : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun r => (g r).inner x
  let v : ℝ → E := fun r => metricSharp (g r) x β.toLinearMap
  let a : E := metricSharp (g t) x α.toLinearMap
  have hB : DifferentiableAt ℝ B t :=
    ((metric_inner_contDiffOn g hS.smoothMetric x).contDiffAt
      (D.regular_isOpen.mem_nhds ht)).differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ v t :=
    (metricSharp_contDiffAt g hS.smoothMetric ht x β).differentiableAt (by norm_num)
  have hdB : ∀ w z : E,
      deriv B t w z = -2 * ricciTensor (g t) x w z := by
    intro w z
    have hc := (hB.hasDerivAt.clm_apply (hasDerivAt_const t w)).clm_apply
      (hasDerivAt_const t z)
    have hr : HasDerivAt (fun r => (g r).inner x w z)
        (-2 * ricciTensor (g t) x w z) t := by
      have heq := metricRicciAt_apply_eq_ricciTensor (I := I) (S.base.metric t) x w z
      simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
        heq, g] using metricDerivAt S hS ⟨t, ht⟩ x w z
    simpa only [map_zero, add_zero, _root_.add_apply, zero_apply] using hc.unique hr
  have hc := (hB.hasDerivAt.clm_apply hv.hasDerivAt).clm_apply (hasDerivAt_const t a)
  have he : (fun r => B r (v r) a) = fun _ : ℝ => β a := by
    funext r
    exact inner_metricSharp (g r) x β.toLinearMap a
  rw [he] at hc
  have hz := hc.unique (hasDerivAt_const t (β a))
  have hscalar : α (deriv v t) = 2 * ricciTensor (g t) x a (v t) := by
    simp only [_root_.add_apply, map_zero, add_zero] at hz
    change deriv B t (v t) a + (g t).inner x (deriv v t) a = 0 at hz
    rw [hdB, inner_metricSharp_right, ricciTensor_symm (g t) x (v t) a] at hz
    change -2 * ricciTensor (g t) x a (v t) + α (deriv v t) = 0 at hz
    linarith
  have hα : HasDerivAt (fun r => α (v r)) (α (deriv v t)) t :=
    (α : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt
  have hpair : (fun r => covPair (g r) x α β) = fun r => α (v r) := by
    funext r
    rw [covPair_eq_sharp, inner_metricSharp]
    rfl
  rw [hpair]
  exact hscalar ▸ hα

omit [SigmaCompactSpace M] in
/-- The full pointwise derivative component uses the original boundaryless manifold context. -/
theorem covectorPointDerivative [BoundarylessManifold I M] {D : RealTimeInterval} :
    CovectorPointDerivative (I := I) (M := M) (D := D) := by
  intro S hS t ht x α β
  exact covector_point_derivative S hS ht x α β

omit [T2Space M] [SigmaCompactSpace M] in
/-- Joint time-space smoothness of the physical raised covector on the regular interval. -/
theorem sharp_family_contMDiffOn {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    (a : CovectorField I M) (ha : CovSmooth a) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (metricSharp (g p.1) p.2 (a p.2).toLinearMap))
      (D.regular ×ˢ (univ : Set M)) := by
  have hcv (γ : M) (j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun x => a x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) γ j x))
        (chartAt H γ).source := by
    have hb := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) γ j
    have ht := ContMDiffOn.clm_bundle_apply (F₁ := E) (F₂ := ℝ)
      (E₂ := fun _ : M => ℝ) (b := id) ha.contMDiffOn hb
    intro x hx
    have hx' : x ∈ (trivializationAt E (TangentSpace I) γ).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hx
    have he := ht x hx'
    rw [Bundle.contMDiffWithinAt_totalSpace] at he
    exact he.2
  have hs := metricSharp_jointContMDiffOn (I := I) g
    (fun _ x => (a x).toLinearMap) D.regular_isOpen
    (fun γ i j => MetricFamilySmoothOn.chartInvGramMatrix_jointContMDiffOn g hg γ i j)
    (fun γ j => (hcv γ j).comp contMDiffOn_fst (fun p hp => hp.1))
  exact hs.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun p hp => ⟨hp.2, hp.1⟩)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The actual inverse-metric scalar pairing is jointly smooth, not merely slicewise. -/
theorem covPair_family_contMDiffOn {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    (a b : CovectorField I M) (ha : CovSmooth a) (hb : CovSmooth b) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => covPair (g p.1) p.2 (a p.2) (b p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  have hs := sharp_family_contMDiffOn g hg b hb
  have hp := ContMDiffOn.clm_bundle_apply (F₁ := E) (F₂ := ℝ)
    (E₂ := fun _ : M => ℝ) (b := Prod.snd)
    (ha.comp contMDiff_snd).contMDiffOn hs
  intro p hmem
  have ht := hp p hmem
  rw [Bundle.contMDiffWithinAt_totalSpace] at ht
  have he : (fun q : ℝ × M => covPair (g q.1) q.2 (a q.2) (b q.2)) =
      fun q => a q.2 (metricSharp (g q.1) q.2 (b q.2).toLinearMap) := by
    funext q
    rw [covPair_eq_sharp, inner_metricSharp]
    rfl
  rw [he]
  exact ht.2

private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩

/-- The full physical covector mass derivative, with the original domain and volume. -/
theorem covectorMassContract [I.Boundaryless] {D : RealTimeInterval} :
    CovectorMassContract (I := I) (M := M) (D := D) := by
  intro S hS Ω _ _ u v hu hv hsu _ t ht
  obtain ⟨K, hK, hzero⟩ := hu.2
  have hpoint := covector_point_derivative S hS ht
  have hqzero (r : ℝ) (x : M) (hx : x ∉ K) :
      covPair (S.base.metric r) x (u x) (v x) = 0 := by
    rw [hzero x hx, covPair_eq_sharp]
    simp [metricSharp]
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    S.base.metric D.regular_isOpen
    (MetricFamilySmoothOn.chartGramMatrix_contDiffOn hS.smoothMetric (Subset.rfl))
    (fun r x => covPair (S.base.metric r) x (u x) (v x))
    ((covPair_family_contMDiffOn S.base.metric hS.smoothMetric u v hu.1 hv.1).of_le (by simp))
    hK (fun r _ x hx => hqzero r x hx) ht
  have huout (x : M) (hx : x ∉ Ω) : u x = 0 := by
    by_contra hn
    exact hx (hsu (subset_closure hn))
  have he (r : ℝ) : covectorMass S Ω r u v =
      ∫ x, covPair (S.base.metric r) x (u x) (v x) ∂riemannianMeasureFamily S.base.metric r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [huout x hx, covPair_eq_sharp]
    simp [metricSharp]
  have htrace := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.base.metric
    (fun x w z => by
      have heq := metricRicciAt_apply_eq_ricciTensor (I := I) (S.base.metric t) x w z
      simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt, heq]
        using metricDerivAt S hS ⟨t, ht⟩ x w z)
  have hval : (∫ x, deriv (fun r => covPair (S.base.metric r) x (u x) (v x)) t +
      (1 / 2) * traceTimeDerivMetric (I := I) S.base.metric t x *
        covPair (S.base.metric t) x (u x) (v x) ∂riemannianMeasureFamily S.base.metric t) =
      covectorMassDot S Ω t u v := by
    rw [covectorMassDot, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
    · apply integral_congr_ae
      filter_upwards [] with x
      rw [(hpoint x (u x) (v x)).deriv, htrace x]
      dsimp [covectorRicci, SolutionOn.scalar, SolutionFamily.scalar]
      ring
    · rw [huout x hx, covPair_eq_sharp]
      simp [covectorRicci, huout x hx, metricSharp]
  rw [hval] at hd
  simpa only [he] using hd

/-- Complete pointwise, density and physical integral derivative family in the original context. -/
theorem derivativeFamily [I.Boundaryless] {D : RealTimeInterval} :
    DerivativeFamily (I := I) (M := M) (D := D) := by
  refine ⟨covectorPointDerivative, ?_, covectorMassContract⟩
  intro S hS h t ht x
  exact density_time_derivative_source S hS h ht x
end Pro.MovingMass
