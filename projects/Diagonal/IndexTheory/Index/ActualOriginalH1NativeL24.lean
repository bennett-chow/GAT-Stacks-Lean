import IndexTheory.Index.ActualOriginalH1NativeWeak4
import IndexTheory.Index.RealCoefficientL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualOriginalH1NativeL24
open ActualOriginalH1NativeWeak4 RealCoefficientL2
open ActualNativeCovectorCoefficient4 ActualCovectorH1WeakCharts4
open MetricCovectorFiniteFrame4 WeakCoefficientProduct
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open ActualOriginalH1WeakCharts4 MetricComplexCotangent MetricCotangentH1Real
open HermitianSectionH1 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

variable (u : realH1Subspace Q σ a b ha hb) (j : J)
  (η : C^∞⟮I,M;ℝ⟯)
  (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt (b j)))
  {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (a j))
  (V : R4)

/-- Actual L2 native value obtained from the bounded compact coefficient
operator acting on the SAME original L2 chart image. -/
def nativeValueL2 : Lp ℝ 2 (volume : Measure EuStd) :=
  compactMultiplier volume
    (nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V)
    (nativeCoefficient_contDiff (a j) (cutoffFrameForm Q (b j) η hη) hχ hχa V).continuous
    (nativeCoefficient_hasCompactSupport (a j) (cutoffFrameForm Q (b j) η hη) hχc V)
    (chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (realInclusion Q σ a b ha hb u).1)

/-- Both native first-jet terms are realized by bounded actual L2 operators. -/
def nativePartialL2 (i : Fin (Module.finrank ℝ R4)) : Lp ℝ 2 (volume : Measure EuStd) :=
  compactMultiplier volume
    (fun y => fderiv ℝ (nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V) y
      (EuclideanSpace.single i 1))
    (((nativeCoefficient_contDiff (a j) (cutoffFrameForm Q (b j) η hη) hχ hχa V).continuous_fderiv
      (by simp)).clm_apply continuous_const)
    ((nativeCoefficient_hasCompactSupport (a j) (cutoffFrameForm Q (b j) η hη) hχc V).fderiv_apply
      ℝ (EuclideanSpace.single i 1))
    (chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (realInclusion Q σ a b ha hb u).1) +
  compactMultiplier volume
    (nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V)
    (nativeCoefficient_contDiff (a j) (cutoffFrameForm Q (b j) η hη) hχ hχa V).continuous
    (nativeCoefficient_hasCompactSupport (a j) (cutoffFrameForm Q (b j) η hη) hχc V)
    (u.1.val.snd (j,some i))

/-- The constructed native Lp value represents the actual converted original value. -/
theorem nativeValueL2_ae :
    nativeValueL2 Q σ a b ha hb u j η hη hχ hχc hχa V =ᵐ[volume]
      nativeValue Q σ a b ha hb u j η hη χ V :=
  compactMultiplier_ae volume _ _ _ _

/-- The constructed native Lp derivative represents BOTH corrected weak-jet terms. -/
theorem nativePartialL2_ae (i : Fin (Module.finrank ℝ R4)) :
    nativePartialL2 Q σ a b ha hb u j η hη hχ hχc hχa V i =ᵐ[volume]
      nativePartial Q σ a b ha hb u j η hη χ V i := by
  let A := nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V
  have hA := nativeCoefficient_contDiff (a j) (cutoffFrameForm Q (b j) η hη) hχ hχa V
  have hc := nativeCoefficient_hasCompactSupport (a j) (cutoffFrameForm Q (b j) η hη) hχc V
  let dA := fun y => fderiv ℝ A y (EuclideanSpace.single i 1)
  have hdA : Continuous dA := (hA.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport dA := hc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  let U₀ := chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
    (realInclusion Q σ a b ha hb u).1
  let U₁ := u.1.val.snd (j,some i)
  change ((compactMultiplier volume dA hdA hdc U₀ +
    compactMultiplier volume A hA.continuous hc U₁ : Lp ℝ 2 volume) : EuStd → ℝ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (compactMultiplier volume dA hdA hdc U₀)
      (compactMultiplier volume A hA.continuous hc U₁),
    compactMultiplier_ae volume dA hdA hdc U₀,
    compactMultiplier_ae volume A hA.continuous hc U₁] with y hy h₁ h₂
  rw [hy,Pi.add_apply,h₁,h₂]
  rfl

end IndexTheory.Index.ActualOriginalH1NativeL24
#print axioms IndexTheory.Index.ActualOriginalH1NativeL24.nativePartialL2_ae
#lint- only unusedArguments simpNF synTaut
