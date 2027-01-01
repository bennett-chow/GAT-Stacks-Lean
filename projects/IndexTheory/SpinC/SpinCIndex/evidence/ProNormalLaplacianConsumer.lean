import SpinCIndex.evidence.ProCoordinateJetConsumer
import SpinCIndex.evidence.ProCommonNormalFrameConsumer
import IndexTheory.SpinCIndex.CoordinateLaplacian

/-! The center Laplacian comparison on the actual original chiral bundles.
All column and directional regularity follows from the constructed local frame;
its zero/first connection terms follow from actual radial gauge. The same
normal-chart metric and geodesic correction are retained. -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProNormalLaplacianConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H}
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


/-- The SAME original chiral bundle Laplacian in actual normal radial coordinates. -/
theorem originalPositiveRadialColumnLaplacian
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞) (h₀ : (0 : Model4) ∈ Φ.source)
    (hq : ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : M × positiveSpinors =>
        (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ.target ×ˢ univ))
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun v : TotalSpace positiveSpinors C.positiveCore.Fiber => (v.proj, q v.proj v.2))
      (TotalSpace.proj ⁻¹' Φ.target))
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ z z = 0)
    (hinner : ∀ v w : Model4, g.inner (Φ 0) (coordinateVectorField Φ v (Φ 0))
      (coordinateVectorField Φ w (Φ 0)) = inner ℝ v w)
    (hLC : ∀ v : Model4, LeviCivita g (coordinateVectorField Φ v) (Φ 0)
      (coordinateVectorField Φ v (Φ 0)) = (0 : Model4))
    {σ : ∀ y, C.positiveCore.Fiber y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ 0)) :
    q (Φ 0) (rawBundleConnLap g A.positiveCovariantDerivative σ (Φ 0)) =
      ∑ i, fderiv ℝ (fderiv ℝ (fun z => q (Φ z) (σ (Φ z)))) 0
        (stdOrthonormalBasis ℝ Model4 i) (stdOrthonormalBasis ℝ Model4 i) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  have hqs (ξ : positiveSpinors) : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target :=
    hq.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)
  have ha := ProCoordinateJetConsumer.original_pulledColumn_contDiffAt
    A.positiveCovariantDerivative hcov (realUnitaryCoframe q) Φ hqs h₀
  apply coordinate_radial_rawBundleConnLap_pullback g A.positiveCovariantDerivative
    (realUnitaryCoframe q) Φ h₀ hqs hf (ha.of_le (by norm_num)) hrad hσ
    (stdOrthonormalBasis ℝ Model4) ?_ (fun i => hLC _)
  intro i j
  rw [hinner]
  exact (stdOrthonormalBasis ℝ Model4).inner_eq_ite i j

#check @originalPositiveRadialColumnLaplacian
#print axioms originalPositiveRadialColumnLaplacian

/-- The SAME original chiral bundle Laplacian in actual normal radial coordinates. -/
theorem originalNegativeRadialColumnLaplacian
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞) (h₀ : (0 : Model4) ∈ Φ.source)
    (hq : ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : M × negativeSpinors =>
        (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ.target ×ˢ univ))
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun v : TotalSpace negativeSpinors C.negativeCore.Fiber => (v.proj, q v.proj v.2))
      (TotalSpace.proj ⁻¹' Φ.target))
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ z z = 0)
    (hinner : ∀ v w : Model4, g.inner (Φ 0) (coordinateVectorField Φ v (Φ 0))
      (coordinateVectorField Φ w (Φ 0)) = inner ℝ v w)
    (hLC : ∀ v : Model4, LeviCivita g (coordinateVectorField Φ v) (Φ 0)
      (coordinateVectorField Φ v (Φ 0)) = (0 : Model4))
    {σ : ∀ y, C.negativeCore.Fiber y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ 0)) :
    q (Φ 0) (rawBundleConnLap g A.negativeCovariantDerivative σ (Φ 0)) =
      ∑ i, fderiv ℝ (fderiv ℝ (fun z => q (Φ z) (σ (Φ z)))) 0
        (stdOrthonormalBasis ℝ Model4 i) (stdOrthonormalBasis ℝ Model4 i) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  have hqs (ξ : negativeSpinors) : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target :=
    hq.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)
  have ha := ProCoordinateJetConsumer.original_pulledColumn_contDiffAt
    A.negativeCovariantDerivative hcov (realUnitaryCoframe q) Φ hqs h₀
  apply coordinate_radial_rawBundleConnLap_pullback g A.negativeCovariantDerivative
    (realUnitaryCoframe q) Φ h₀ hqs hf (ha.of_le (by norm_num)) hrad hσ
    (stdOrthonormalBasis ℝ Model4) ?_ (fun i => hLC _)
  intro i j
  rw [hinner]
  exact (stdOrthonormalBasis ℝ Model4).inner_eq_ite i j

#check @originalNegativeRadialColumnLaplacian
#print axioms originalNegativeRadialColumnLaplacian

/-- Construct one prescribed original normal chart and both chiral local
coframe factories, each with the actual center Laplacian formula for EVERY
original C2 section germ. No frame, gauge, jet or Laplacian comparison is an
input. Original connection smoothness remains the explicit Pro obligation. -/
theorem originalCommonNormalLaplacianFrames_exists [I.Boundaryless] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) (qt : Index.MetricTangentCoframe g p)
    (hpCov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hmCov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞) :
    ∃ r : ℝ, 0 < r ∧ ∃ Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞,
      Φ.source = Metric.ball 0 r ∧ Φ 0 = p ∧
      (∀ v : Model4, HEq (mfderiv 𝓘(ℝ, Model4) I Φ 0
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, Model4)) 0).symm v))
        ((qt.toContinuousLinearEquiv g).symm v)) ∧
      (∀ q₀ : C.positiveCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] positiveSpinors,
    ∃ q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × positiveSpinors =>
          (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ.target ×ˢ univ) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun v : TotalSpace positiveSpinors C.positiveCore.Fiber => (v.proj, q v.proj v.2))
        (TotalSpace.proj ⁻¹' Φ.target) ∧
      (∀ ξ : positiveSpinors, (q (Φ 0)).symm ξ = q₀.symm ξ) ∧
      (∀ σ : ∀ y, C.positiveCore.Fiber y,
        ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
          (fun y => (⟨y, σ y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ 0) →
        q (Φ 0) (rawBundleConnLap g A.positiveCovariantDerivative σ (Φ 0)) =
          ∑ i, fderiv ℝ (fderiv ℝ (fun z => q (Φ z) (σ (Φ z)))) 0
            (stdOrthonormalBasis ℝ Model4 i) (stdOrthonormalBasis ℝ Model4 i))) ∧
      (∀ q₀ : C.negativeCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] negativeSpinors,
    ∃ q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × negativeSpinors =>
          (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ.target ×ˢ univ) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun v : TotalSpace negativeSpinors C.negativeCore.Fiber => (v.proj, q v.proj v.2))
        (TotalSpace.proj ⁻¹' Φ.target) ∧
      (∀ ξ : negativeSpinors, (q (Φ 0)).symm ξ = q₀.symm ξ) ∧
      (∀ σ : ∀ y, C.negativeCore.Fiber y,
        ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
          (fun y => (⟨y, σ y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ 0) →
        q (Φ 0) (rawBundleConnLap g A.negativeCovariantDerivative σ (Φ 0)) =
          ∑ i, fderiv ℝ (fderiv ℝ (fun z => q (Φ z) (σ (Φ z)))) 0
            (stdOrthonormalBasis ℝ Model4 i) (stdOrthonormalBasis ℝ Model4 i))) := by
  obtain ⟨r, hr, Φ, hsource, hcenter, hd, hinner, hLC, hpFrame, hmFrame⟩ :=
    ProCommonNormalFrameConsumer.originalCommonNormalRadialFrames_exists A g p qt hpCov hmCov
  have h₀ : (0 : Model4) ∈ Φ.source := by rw [hsource]; exact Metric.mem_ball_self hr
  refine ⟨r, hr, Φ, hsource, hcenter, hd, ?_, ?_⟩
  · intro q₀
    obtain ⟨q, hs, hf, hc, hr, _, _, _⟩ := hpFrame q₀
    refine ⟨q, hs, hf, hc, ?_⟩
    intro σ hσ
    exact originalPositiveRadialColumnLaplacian A g hpCov q Φ h₀ hs hf hr hinner hLC hσ
  · intro q₀
    obtain ⟨q, hs, hf, hc, hr, _, _, _⟩ := hmFrame q₀
    refine ⟨q, hs, hf, hc, ?_⟩
    intro σ hσ
    exact originalNegativeRadialColumnLaplacian A g hmCov q Φ h₀ hs hf hr hinner hLC hσ

#check @originalCommonNormalLaplacianFrames_exists
#print axioms originalCommonNormalLaplacianFrames_exists

end IndexTheory.SpinCIndex.ProNormalLaplacianConsumer
