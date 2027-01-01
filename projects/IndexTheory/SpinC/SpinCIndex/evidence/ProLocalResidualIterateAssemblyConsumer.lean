import SpinCIndex.evidence.ProLocalResidualAssemblyConsumer
import SpinCIndex.evidence.ProIteratedOperatorAssemblyConsumer
noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
open IndexTheory.SpinCIndex.ProJointSmoothL2Consumer
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation MeasureTheory
open Filter DifferentialGeometry.Geometry.Connection
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
open IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProSupportedSectionConsumer
open IndexTheory.SpinCIndex.FamilyCutoffProbe
open IndexTheory.SpinCIndex.ProLocalGaussianSmoothConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixDerivativeConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProLocalNativeTransportConsumer
open IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalResidualIdentityConsumer
open IndexTheory.SpinCIndex.ProLocalResidualSupportConsumer
open IndexTheory.SpinCIndex.ProLocalTerminalAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalCommutatorAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalPhaseAmplitudeConsumer
open IndexTheory.SpinCIndex.ProGaussianCommutatorAssemblyConsumer
open IndexTheory.SpinCIndex.ProLocalResidualAssemblyConsumer
open IndexTheory.SpinCIndex.ProIteratedOperatorAssemblyConsumer
namespace IndexTheory.SpinCIndex.ProLocalResidualIterateAssemblyConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors



/-- Every raw spatial iterate of the actual residual has the same finite
amplitude decomposition on the retained chart. Smoothness is proved from the
original amplitude constructors; no operator-linearity assumption is supplied. -/
theorem localPositiveParametrixResidual_iterate_amplitudes_on_chart
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N j : ℕ) (p : d.centerDomain × positiveSpinors) (t : positiveTimeDomain)
    {y : M} (hy : y ∈ (localFamilyChart d p.1).target) :
    let G := fun z => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), z) / (2 * (t : ℝ)))
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    let pref := (4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2)
    ((L^[j]) (localPositiveParametrixResidual d K N (p, t))) y =
      (-pref * (t : ℝ)^N) • ((L^[j]) (fun x => G x • localPositiveTerminalAmplitude d K N p x)) y +
      ∑ k ∈ Finset.range (N + 1), (pref * (t : ℝ)^k) •
        (((L^[j]) (fun x => G x • localPositiveCutoffCommutatorAmplitude d K k p x)) y +
          (t : ℝ)⁻¹ • ((L^[j]) (fun x => G x • localPositivePhaseAmplitude d K k p x)) y) := by
  let G := fun z => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), z) / (2 * (t : ℝ)))
  let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
  let pref := (4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2)
  let T := fun x => G x • localPositiveTerminalAmplitude d K N p x
  let BB := fun k x => G x • localPositiveCutoffCommutatorAmplitude d K k p x
  let CC := fun k x => G x • localPositivePhaseAmplitude d K k p x
  let U := (localFamilyChart d p.1).target
  have hU : IsOpen U := (localFamilyChart d p.1).open_target
  have he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun z => jointBranchPhase g hEnorm B ((p.1 : M), z)) U :=
    (localFamily_phase_smooth d).comp
      ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun z hz => by simpa [U, localFamilyChart_target] using hz)
  have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * (t : ℝ)))
  have hT : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞ (fun x => (⟨x, (T) x⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) U :=
    hG.smul_section (((localPositiveTerminalAmplitude_smooth d hcov hK N).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffOn)
  have hBB k : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞ (fun x => (⟨x, (BB k) x⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) U :=
    hG.smul_section (((localPositiveCutoffCommutatorAmplitude_smooth d hcov hK k).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffOn)
  have hCC k : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞ (fun x => (⟨x, (CC k) x⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) U :=
    hG.smul_section (((localPositivePhaseAmplitude_smooth d hcov hK k).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffOn)
  let D := fun k => BB k + (t : ℝ)⁻¹ • CC k
  have hD k : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞ (fun x => (⟨x, (D k) x⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) U :=
    (hBB k).add_section ((contMDiffOn_const (c := (t : ℝ)⁻¹)).smul_section (hCC k))
  let w := fun k => pref * (t : ℝ)^k
  have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun x => (⟨x, ∑ k ∈ Finset.range (N + 1), w k • D k x⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) U :=
    ContMDiffOn.sum_section fun k _ => (contMDiffOn_const (c := w k)).smul_section (hD k)
  have hF : localPositiveParametrixResidual d K N (p, t) =
      (-pref * (t : ℝ)^N) • T + fun x => ∑ k ∈ Finset.range (N + 1), w k • D k x := by
    funext x
    rw [localPositiveParametrixResidual_amplitude_expansion d hcov hK N p t x]
    dsimp only [pref, T, BB, CC, D, w, G, Pi.add_apply, Pi.smul_apply]
    simp only [smul_smul]
  change ((L^[j]) (localPositiveParametrixResidual d K N (p, t))) y =
    (-pref * (t : ℝ)^N) • ((L^[j]) T) y +
      ∑ k ∈ Finset.range (N + 1), w k • (((L^[j]) (BB k)) y + (t : ℝ)⁻¹ • ((L^[j]) (CC k)) y)
  rw [hF]
  rw [iterate_potential_operator_add g A.positiveCovariantDerivative hcov K hK hU
    (σ := (-pref * (t : ℝ)^N) • T)
    (τ := fun x => ∑ k ∈ Finset.range (N + 1), w k • D k x)
    ((contMDiffOn_const (c := -pref * (t : ℝ)^N)).smul_section hT) hsum j hy,
    iterate_rawBundleConnLap_sub_const_smul g A.positiveCovariantDerivative hcov K hK hU hT _ j hy,
    iterate_potential_operator_weighted_sum g A.positiveCovariantDerivative hcov K hK hU
      (Finset.range (N + 1)) D (fun k _ => hD k) w j hy]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change ((L^[j]) (BB k + (t : ℝ)⁻¹ • CC k)) y = _
  rw [iterate_potential_operator_add g A.positiveCovariantDerivative hcov K hK hU
    (σ := BB k) (τ := (t : ℝ)⁻¹ • CC k)
    (hBB k) ((contMDiffOn_const (c := (t : ℝ)⁻¹)).smul_section (hCC k)) j hy,
    iterate_rawBundleConnLap_sub_const_smul g A.positiveCovariantDerivative hcov K hK hU (hCC k) _ j hy]

#check @localPositiveParametrixResidual_iterate_amplitudes_on_chart
#print axioms localPositiveParametrixResidual_iterate_amplitudes_on_chart

/-- Every raw spatial iterate of the actual residual has the same finite
amplitude decomposition on the retained chart. Smoothness is proved from the
original amplitude constructors; no operator-linearity assumption is supplied. -/
theorem localNegativeParametrixResidual_iterate_amplitudes_on_chart
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N j : ℕ) (p : d.centerDomain × negativeSpinors) (t : positiveTimeDomain)
    {y : M} (hy : y ∈ (localFamilyChart d p.1).target) :
    let G := fun z => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), z) / (2 * (t : ℝ)))
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    let pref := (4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2)
    ((L^[j]) (localNegativeParametrixResidual d K N (p, t))) y =
      (-pref * (t : ℝ)^N) • ((L^[j]) (fun x => G x • localNegativeTerminalAmplitude d K N p x)) y +
      ∑ k ∈ Finset.range (N + 1), (pref * (t : ℝ)^k) •
        (((L^[j]) (fun x => G x • localNegativeCutoffCommutatorAmplitude d K k p x)) y +
          (t : ℝ)⁻¹ • ((L^[j]) (fun x => G x • localNegativePhaseAmplitude d K k p x)) y) := by
  let G := fun z => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), z) / (2 * (t : ℝ)))
  let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
  let pref := (4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2)
  let T := fun x => G x • localNegativeTerminalAmplitude d K N p x
  let BB := fun k x => G x • localNegativeCutoffCommutatorAmplitude d K k p x
  let CC := fun k x => G x • localNegativePhaseAmplitude d K k p x
  let U := (localFamilyChart d p.1).target
  have hU : IsOpen U := (localFamilyChart d p.1).open_target
  have he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun z => jointBranchPhase g hEnorm B ((p.1 : M), z)) U :=
    (localFamily_phase_smooth d).comp
      ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun z hz => by simpa [U, localFamilyChart_target] using hz)
  have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * (t : ℝ)))
  have hT : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞ (fun x => (⟨x, (T) x⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) U :=
    hG.smul_section (((localNegativeTerminalAmplitude_smooth d hcov hK N).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffOn)
  have hBB k : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞ (fun x => (⟨x, (BB k) x⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) U :=
    hG.smul_section (((localNegativeCutoffCommutatorAmplitude_smooth d hcov hK k).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffOn)
  have hCC k : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞ (fun x => (⟨x, (CC k) x⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) U :=
    hG.smul_section (((localNegativePhaseAmplitude_smooth d hcov hK k).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffOn)
  let D := fun k => BB k + (t : ℝ)⁻¹ • CC k
  have hD k : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞ (fun x => (⟨x, (D k) x⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) U :=
    (hBB k).add_section ((contMDiffOn_const (c := (t : ℝ)⁻¹)).smul_section (hCC k))
  let w := fun k => pref * (t : ℝ)^k
  have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun x => (⟨x, ∑ k ∈ Finset.range (N + 1), w k • D k x⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) U :=
    ContMDiffOn.sum_section fun k _ => (contMDiffOn_const (c := w k)).smul_section (hD k)
  have hF : localNegativeParametrixResidual d K N (p, t) =
      (-pref * (t : ℝ)^N) • T + fun x => ∑ k ∈ Finset.range (N + 1), w k • D k x := by
    funext x
    rw [localNegativeParametrixResidual_amplitude_expansion d hcov hK N p t x]
    dsimp only [pref, T, BB, CC, D, w, G, Pi.add_apply, Pi.smul_apply]
    simp only [smul_smul]
  change ((L^[j]) (localNegativeParametrixResidual d K N (p, t))) y =
    (-pref * (t : ℝ)^N) • ((L^[j]) T) y +
      ∑ k ∈ Finset.range (N + 1), w k • (((L^[j]) (BB k)) y + (t : ℝ)⁻¹ • ((L^[j]) (CC k)) y)
  rw [hF]
  rw [iterate_potential_operator_add g A.negativeCovariantDerivative hcov K hK hU
    (σ := (-pref * (t : ℝ)^N) • T)
    (τ := fun x => ∑ k ∈ Finset.range (N + 1), w k • D k x)
    ((contMDiffOn_const (c := -pref * (t : ℝ)^N)).smul_section hT) hsum j hy,
    iterate_rawBundleConnLap_sub_const_smul g A.negativeCovariantDerivative hcov K hK hU hT _ j hy,
    iterate_potential_operator_weighted_sum g A.negativeCovariantDerivative hcov K hK hU
      (Finset.range (N + 1)) D (fun k _ => hD k) w j hy]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change ((L^[j]) (BB k + (t : ℝ)⁻¹ • CC k)) y = _
  rw [iterate_potential_operator_add g A.negativeCovariantDerivative hcov K hK hU
    (σ := BB k) (τ := (t : ℝ)⁻¹ • CC k)
    (hBB k) ((contMDiffOn_const (c := (t : ℝ)⁻¹)).smul_section (hCC k)) j hy,
    iterate_rawBundleConnLap_sub_const_smul g A.negativeCovariantDerivative hcov K hK hU (hCC k) _ j hy]

#check @localNegativeParametrixResidual_iterate_amplitudes_on_chart
#print axioms localNegativeParametrixResidual_iterate_amplitudes_on_chart

end IndexTheory.SpinCIndex.ProLocalResidualIterateAssemblyConsumer
