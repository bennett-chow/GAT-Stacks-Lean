import SpinCIndex.evidence.ProRadialCoframeConsumer
import SpinCIndex.evidence.ProCoordinateJetConsumer
import IndexTheory.SpinCIndex.ChartRestriction

/-! Construct the actual original chiral radial frame from a genuine chart
and the original smooth connection. The transport, scaling, endpoint coframe,
radial gauge, coefficient regularity and half-curvature jet are derived.
Only Pro's original smooth-connection witness remains an analytic input;
no independently supplied transport, frame regularity or desired jet is used.
The supplied chart and unitary center frame are retained. -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProRadialFrameConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric

private local instance : NormedAddCommGroup (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

private local instance : NormedAddCommGroup (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

/-- Construct the original radial frame and its actual coefficient/curvature
jets from the same connection and prescribed center frame. -/
theorem originalPositiveRadialFrame_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
    (h₀ : (0 : Model4) ∈ Φ.source) (hstar : StarConvex ℝ 0 Φ.source)
    (q₀ : C.positiveCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] positiveSpinors) :
    ∃ q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × positiveSpinors =>
          (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ.target ×ˢ univ) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun v : TotalSpace positiveSpinors C.positiveCore.Fiber => (v.proj, q v.proj v.2))
        (TotalSpace.proj ⁻¹' Φ.target) ∧
      (∀ ξ : positiveSpinors, (q (Φ 0)).symm ξ = q₀.symm ξ) ∧
      (∀ z ∈ Φ.source, pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ z z = 0) ∧
      (∀ z ∈ Φ.source, ContDiffAt ℝ ∞
        (pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ) z) ∧
      columnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) (Φ 0) = 0 ∧
      (∀ v w : Model4, ∀ ξ : positiveSpinors,
        let X := coordinateVectorField Φ v
        let Y := coordinateVectorField Φ w
        fderiv ℝ (pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ) 0 v w ξ =
          (1 / 2 : ℝ) • q (Φ 0)
            (A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative (fun z => (q z).symm ξ) y (Y y))
              (Φ 0) (X (Φ 0)) -
             A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative (fun z => (q z).symm ξ) y (X y))
              (Φ 0) (Y (Φ 0)))) := by
  let U : TopologicalSpace.Opens Model4 := ⟨Φ.source, Φ.open_source⟩
  let Ψ : M → U := chartSourceInverse Φ h₀
  obtain ⟨T, _, _, _, hTf, _, hpar, _, hc, hh, hcenter, hscale⟩ :=
    ProRadialCoherenceConsumer.originalPositiveRadialTransport_coherent_exists
      A hcov U hstar Φ.contMDiffOn
  obtain ⟨q, _, hs, hf, hq₀, hradU⟩ :=
    ProRadialCoframeConsumer.originalPositiveRadialCoframe_exists A U hstar h₀
      Φ.contMDiffOn Φ.target Φ.open_target Ψ
      (fun y hy => chartSourceInverse_right Φ h₀ hy)
      (fun z => Φ.map_source z.property) (chartSourceInverse_left Φ h₀)
      (chartSourceInverse_contMDiffOn Φ h₀) q₀ T
      (hc 1 (by simp)) (hh 1 (by simp)) hTf hscale hpar (hcenter h₀ 1 (by simp))
  have hq (ξ : positiveSpinors) : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target :=
    hs.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)
  have hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ z z = 0 :=
    fun z hz => hradU ⟨z, hz⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  refine ⟨q, hs, hf, hq₀, hrad, ?_, ?_, ?_⟩
  · intro z hz
    exact ProCoordinateJetConsumer.original_pulledColumn_contDiffAt
      A.positiveCovariantDerivative hcov (realUnitaryCoframe q) Φ hq hz
  · exact ProCoordinateJetConsumer.originalPositiveCoordinateRadial_zero A q Φ h₀ hq hrad
  · exact ProCoordinateJetConsumer.originalPositiveCoordinateRadial_first_jet A q Φ h₀ hq hrad

#check @originalPositiveRadialFrame_exists
#print axioms originalPositiveRadialFrame_exists

/-- Construct the original radial frame and its actual coefficient/curvature
jets from the same connection and prescribed center frame. -/
theorem originalNegativeRadialFrame_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
    (h₀ : (0 : Model4) ∈ Φ.source) (hstar : StarConvex ℝ 0 Φ.source)
    (q₀ : C.negativeCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] negativeSpinors) :
    ∃ q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × negativeSpinors =>
          (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ.target ×ˢ univ) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun v : TotalSpace negativeSpinors C.negativeCore.Fiber => (v.proj, q v.proj v.2))
        (TotalSpace.proj ⁻¹' Φ.target) ∧
      (∀ ξ : negativeSpinors, (q (Φ 0)).symm ξ = q₀.symm ξ) ∧
      (∀ z ∈ Φ.source, pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ z z = 0) ∧
      (∀ z ∈ Φ.source, ContDiffAt ℝ ∞
        (pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ) z) ∧
      columnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) (Φ 0) = 0 ∧
      (∀ v w : Model4, ∀ ξ : negativeSpinors,
        let X := coordinateVectorField Φ v
        let Y := coordinateVectorField Φ w
        fderiv ℝ (pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ) 0 v w ξ =
          (1 / 2 : ℝ) • q (Φ 0)
            (A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative (fun z => (q z).symm ξ) y (Y y))
              (Φ 0) (X (Φ 0)) -
             A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative (fun z => (q z).symm ξ) y (X y))
              (Φ 0) (Y (Φ 0)))) := by
  let U : TopologicalSpace.Opens Model4 := ⟨Φ.source, Φ.open_source⟩
  let Ψ : M → U := chartSourceInverse Φ h₀
  obtain ⟨T, _, _, _, hTf, _, hpar, _, hc, hh, hcenter, hscale⟩ :=
    ProRadialCoherenceConsumer.originalNegativeRadialTransport_coherent_exists
      A hcov U hstar Φ.contMDiffOn
  obtain ⟨q, _, hs, hf, hq₀, hradU⟩ :=
    ProRadialCoframeConsumer.originalNegativeRadialCoframe_exists A U hstar h₀
      Φ.contMDiffOn Φ.target Φ.open_target Ψ
      (fun y hy => chartSourceInverse_right Φ h₀ hy)
      (fun z => Φ.map_source z.property) (chartSourceInverse_left Φ h₀)
      (chartSourceInverse_contMDiffOn Φ h₀) q₀ T
      (hc 1 (by simp)) (hh 1 (by simp)) hTf hscale hpar (hcenter h₀ 1 (by simp))
  have hq (ξ : negativeSpinors) : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target :=
    hs.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)
  have hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ z z = 0 :=
    fun z hz => hradU ⟨z, hz⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  refine ⟨q, hs, hf, hq₀, hrad, ?_, ?_, ?_⟩
  · intro z hz
    exact ProCoordinateJetConsumer.original_pulledColumn_contDiffAt
      A.negativeCovariantDerivative hcov (realUnitaryCoframe q) Φ hq hz
  · exact ProCoordinateJetConsumer.originalNegativeCoordinateRadial_zero A q Φ h₀ hq hrad
  · exact ProCoordinateJetConsumer.originalNegativeCoordinateRadial_first_jet A q Φ h₀ hq hrad

#check @originalNegativeRadialFrame_exists
#print axioms originalNegativeRadialFrame_exists

end IndexTheory.SpinCIndex.ProRadialFrameConsumer
