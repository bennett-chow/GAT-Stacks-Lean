/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameScalarVariational
import RicciFlow.Geometry.Hodge.DirectionalCoordinates
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.VariationalData
import DifferentialGeometry.Analysis.Integration.Measure.CountableAEConvergence

/-!
# Actual chart expression for completed directional derivatives

Differentiate the actual partition-of-unity coefficient products using the
completed coefficient value and directional maps. On the smooth core these
are the genuine product derivatives. A common almost-everywhere subsequence
of the actual weighted-L2 chart values and partials passes the coordinate
identity to every frame H1 element. Positivity of the metric density transfers
the identity to Lebesgue measure.

The localized pieces have actual a.e. compact support and sum to the original
directional derivative. No boundedness of uncut chart coefficients, unknown
smoothness, positive dimension, or higher Sobolev regularity is assumed here.
-/
noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff BigOperators Topology
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Analysis.Laplacian Integral.Measure Analysis.Sobolev.Chart
  Analysis.Laplacian.H1ComplWeakPartialLimit Analysis.Laplacian.H1ComplGradientH1LipschitzBound
  Analysis.Laplacian.ChartPushedWeakPartialOnVolume
  Analysis.Laplacian.H1ComplGradientChartBridge Analysis.Laplacian.ChartBilinearH1Compl
  Analysis.Laplacian.LaplacianDomainChartData
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

omit [I.Boundaryless] in
private theorem zeroFormLp_ae (f : C^∞⟮I, M; ℝ⟯) :
    (zeroFormLpLinear g (zeroFormLinearEquiv.symm f) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure I M g] f := by
  rw [← zeroFormL2ToLp_smooth]
  simpa only [LinearEquiv.apply_symm_apply] using
    zeroFormL2ToLp_smooth_ae g (zeroFormLinearEquiv.symm f)

/-- The actual derivative of a POU-localized completed coefficient, by the product rule. -/
def localizedCoefficientVectorDerivativeLp
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) (v : Fin k → ι) (a : M) :
    FrameH1 g X k →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (smoothMulLp g (chartAtlasPOU I M a)).comp (coefficientVectorDerivativeLp g X Y k v) +
    (smoothMulLp g (directionalDerivative Y (chartAtlasPOU I M a))).comp
      ((coefficientValueLp g X hframe horth k v).comp (FrameH1.value g X k))

omit [I.Boundaryless] in
/-- The completed localized derivative preserves its genuine smooth product value. -/
theorem localizedCoefficientVectorDerivativeLp_smooth
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) (a : M) :
    localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a (toFrameH1 g X k α) =
      zeroFormLpLinear g (zeroFormLinearEquiv.symm
        (directionalDerivative Y ((chartAtlasPOU I M a) * formCoefficient X α v))) := by
  simp only [localizedCoefficientVectorDerivativeLp, _root_.add_apply,
    ContinuousLinearMap.comp_apply, coefficientVectorDerivativeLp_smooth g X hframe horth,
    FrameH1.value_toFrameH1, coefficientValueLp_smooth]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add
      (smoothMulLp g (chartAtlasPOU I M a)
        (zeroFormLpLinear g
          (zeroFormLinearEquiv.symm (directionalDerivative Y (formCoefficient X α v)))))
      (smoothMulLp g (directionalDerivative Y (chartAtlasPOU I M a))
        (zeroFormLpLinear g (zeroFormLinearEquiv.symm (formCoefficient X α v)))),
    smoothMulLp_apply_coeFn g (chartAtlasPOU I M a)
      (zeroFormLpLinear g
        (zeroFormLinearEquiv.symm (directionalDerivative Y (formCoefficient X α v)))),
    smoothMulLp_apply_coeFn g (directionalDerivative Y (chartAtlasPOU I M a))
      (zeroFormLpLinear g (zeroFormLinearEquiv.symm (formCoefficient X α v))),
    zeroFormLp_ae g (directionalDerivative Y (formCoefficient X α v)),
    zeroFormLp_ae g (formCoefficient X α v),
    zeroFormLp_ae g (directionalDerivative Y ((chartAtlasPOU I M a) * formCoefficient X α v))]
      with x hadd hm₁ hm₂ h₁ h₂ h₃
  rw [hadd, Pi.add_apply, hm₁, hm₂, h₁, h₂, h₃]
  have h := Integral.DivergenceTheorem.tangentSectionAction_mul Y
    (chartAtlasPOU I M a).contMDiff (formCoefficient X α v).contMDiff x
  change _ = Integral.DivergenceTheorem.tangentSectionAction Y
    ((chartAtlasPOU I M a : M → ℝ) * (formCoefficient X α v : M → ℝ)) x
  rw [h]
  exact add_comm _ _

private theorem localizedChart_smooth_ae
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) (a : M) :
    (chartPushedRawLpFromLp g a
      (localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a (toFrameH1 g X k α))
      : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g a).restrict (chartTargetEuclid (I := I) a)]
      (fun y => ∑ j : Fin (Module.finrank ℝ E), vectorFieldInChart a Y y j *
        (chartPushedWeakPartialLp g a j (chartPushedPartialLipschitzCanonical g a j)
          (coefficientH1 g X hframe horth k v (toFrameH1 g X k α)) : EuclN → ℝ) y) := by
  let f := formCoefficient X α v
  let ρ : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M a
  let s : SmoothScalar g := zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm f)
  rw [localizedCoefficientVectorDerivativeLp_smooth]
  simp only [coefficientH1_smooth]
  have hr := (chartPushedRawLpFromLp_coeFn g a
    (zeroFormLpLinear g (zeroFormLinearEquiv.symm (directionalDerivative Y (ρ*f))))).trans
      (chartPushedRaw_aeEq_of_aeEq g a (Lp.stronglyMeasurable _).measurable
        (directionalDerivative Y (ρ*f)).contMDiff.continuous.measurable
        (zeroFormLp_ae g (directionalDerivative Y (ρ*f))))
  have hp := ae_all_iff.mpr (fun j => chartPushedWeakPartialLp_smoothToH1Compl_eq_partial g a j s)
  filter_upwards [hr, hp, ae_restrict_mem (chartTargetEuclid_isOpen (I := I) a).measurableSet]
    with y hr hp hy
  rw [hr, chartPushedRaw_apply_of_mem (I := I) a _ hy,
    directionalDerivative_eq_chart_sum a Y (ρ*f) hy]
  apply Finset.sum_congr rfl
  intro j _
  rw [hp j]
  congr 1

private theorem localizedChart_ae_weighted
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (u : FrameH1 g X k) (v : Fin k → ι) (a : M) :
    (chartPushedRawLpFromLp g a
      (localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a u) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g a).restrict (chartTargetEuclid (I := I) a)]
      (fun y => ∑ j : Fin (Module.finrank ℝ E), vectorFieldInChart a Y y j *
        (chartPushedWeakPartialLp g a j (chartPushedPartialLipschitzCanonical g a j)
          (coefficientH1 g X hframe horth k v u) : EuclN → ℝ) y) := by
  obtain ⟨w, hw, hwlim⟩ := mem_closure_iff_seq_limit.mp ((toFrameH1_denseRange g X k) u)
  choose α hα using hw
  let μ := (chartPulledWeightedMeasure (I := I) g a).restrict (chartTargetEuclid (I := I) a)
  let family (z : FrameH1 g X k) (i : Option (Fin (Module.finrank ℝ E))) : Lp ℝ 2 μ :=
    match i with
    | none => chartPushedRawLpFromLp g a
        (localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a z)
    | some j => chartPushedWeakPartialLp g a j (chartPushedPartialLipschitzCanonical g a j)
        (coefficientH1 g X hframe horth k v z)
  have hlim (i : Option (Fin (Module.finrank ℝ E))) :
      Tendsto (fun n => family (w n) i) atTop (𝓝 (family u i)) := by
    cases i with
    | none =>
      exact chartPushedRawLpFromLp_tendsto g a
        ((localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a).continuous.tendsto u
          |>.comp hwlim)
    | some j =>
      exact (chartPushedWeakPartialLp_continuous g a j
        (chartPushedPartialLipschitzCanonical g a j)).tendsto _ |>.comp
          ((coefficientH1 g X hframe horth k v).continuous.tendsto u |>.comp hwlim)
  obtain ⟨σ, _, hpoint⟩ := exists_seq_tendsto_ae_of_countable_tendstoInMeasure
    (fun i => tendstoInMeasure_of_tendsto_Lp (hlim i))
  have hid : ∀ᵐ y ∂μ, ∀ n,
      family (w n) none y = ∑ j, vectorFieldInChart a Y y j * family (w n) (some j) y := by
    apply ae_all_iff.mpr
    intro n
    rw [← hα n]
    exact localizedChart_smooth_ae g X hframe horth Y (α n) v a
  filter_upwards [hpoint, hid] with y hp hi
  have hleft := hp none
  have heq : (fun n => family (w (σ n)) none y) =
      (fun n => ∑ j, vectorFieldInChart a Y y j * family (w (σ n)) (some j) y) := by
    funext n
    exact hi (σ n)
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft
    (tendsto_finsetSum Finset.univ (fun j _ => tendsto_const_nhds.mul (hp (some j))))


omit [I.Boundaryless] in
/-- The actual directional derivative is the sum of its differentiated POU pieces. -/
theorem coefficientVectorDerivativeLp_eq_sum_localized
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (u : FrameH1 g X k) (v : Fin k → ι) :
    coefficientVectorDerivativeLp g X Y k v u =
      ∑ a ∈ chartAtlasPOUFinset (I := I) (M := M),
        localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a u := by
  classical
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  simp only [coefficientVectorDerivativeLp_smooth g X hframe horth,
    localizedCoefficientVectorDerivativeLp_smooth]
  rw [← _root_.map_sum, ← _root_.map_sum]
  congr 2
  ext x
  rw [show (∑ a ∈ chartAtlasPOUFinset (I := I) (M := M),
      directionalDerivative Y ((chartAtlasPOU I M a) * formCoefficient X α v)) x =
      ∑ a ∈ chartAtlasPOUFinset (I := I) (M := M),
        directionalDerivative Y ((chartAtlasPOU I M a) * formCoefficient X α v) x from
      _root_.map_sum (ContMDiffMap.evalRingHom x) _ _]
  exact directionalDerivative_eq_sum_pou Y (formCoefficient X α v) x

omit [I.Boundaryless] in
/-- A localized completed derivative vanishes almost everywhere off its actual POU support. -/
theorem localizedCoefficientVectorDerivativeLp_ae_zero_off_support
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (u : FrameH1 g X k) (v : Fin k → ι) (a : M) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ tsupport (chartAtlasPOU I M a : M → ℝ) →
        localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a u x = 0 := by
  let f := coefficientVectorDerivativeLp g X Y k v u
  let h := coefficientValueLp g X hframe horth k v (FrameH1.value g X k u)
  let ρ : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M a
  filter_upwards [Lp.coeFn_add (smoothMulLp g ρ f)
      (smoothMulLp g (directionalDerivative Y ρ) h),
    smoothMulLp_apply_coeFn g ρ f,
    smoothMulLp_apply_coeFn g (directionalDerivative Y ρ) h] with x ha hf hh hx
  change (smoothMulLp g ρ f + smoothMulLp g (directionalDerivative Y ρ) h) x = 0
  rw [ha, Pi.add_apply, hf, hh]
  have hρ : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hdρ : directionalDerivative Y ρ x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hmem => hx (Integral.DivergenceTheorem.tsupport_tangentSectionAction_subset_right
      Y ρ hmem)
  rw [hρ, hdρ, zero_mul, zero_mul, add_zero]

omit [T2Space M] [CompactSpace M] in
private theorem volume_absolutelyContinuous_weighted (a : M) :
    volume.restrict (chartTargetEuclid (I := I) a) ≪
      (chartPulledWeightedMeasure (I := I) g a).restrict (chartTargetEuclid (I := I) a) := by
  have hm := (chartTargetEuclid_isOpen (I := I) a).measurableSet
  rw [chartPulledWeightedMeasure, MeasureTheory.restrict_withDensity hm]
  apply withDensity_absolutelyContinuous'
  · exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((densityOnEuclid_continuousOn g a).aemeasurable hm)
  · filter_upwards [ae_restrict_mem hm] with y hy
    exact (ENNReal.ofReal_pos.mpr (MetricExtension.densityOnEuclid_pos g a hy)).ne'

/-- Actual completed directional differentiation equals the chart partial expression a.e. -/
theorem localizedCoefficientVectorDerivativeLp_chart_ae
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (u : FrameH1 g X k) (v : Fin k → ι) (a : M) :
    chartPushedRaw I a
      (localizedCoefficientVectorDerivativeLp g X hframe horth Y k v a u : M → ℝ) =ᵐ[
        volume.restrict (chartTargetEuclid (I := I) a)]
      (fun y => ∑ j : Fin (Module.finrank ℝ E), vectorFieldInChart a Y y j *
        (chartPushedWeakPartialLp g a j (chartPushedPartialLipschitzCanonical g a j)
          (coefficientH1 g X hframe horth k v u) : EuclN → ℝ) y) := by
  apply (volume_absolutelyContinuous_weighted g a).ae_le
  exact (chartPushedRawLpFromLp_coeFn g a _).symm.trans
    (localizedChart_ae_weighted g X hframe horth Y u v a)

end DifferentialGeometry.Geometry.Hodge.Frame
