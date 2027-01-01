import IndexTheory.Index.ActualNativeCovectorCoefficient4
import IndexTheory.Index.ActualCovectorH1WeakCharts4
import IndexTheory.Index.WeakCoefficientProduct
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualOriginalH1NativeWeak4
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
/-- Actual original L2 native component, localized using a genuine cutoff
metric frame and an actual compact Euclidean cutoff. -/
def nativeValue (u : realH1Subspace Q σ a b ha hb) (j : J)
    (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt (b j)))
    (χ : EuStd → ℝ) (V : R4) : EuStd → ℝ := fun y =>
  nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V y
    (chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (realInclusion Q σ a b ha hb u).1 y)

/-- Actual derivative of the native component: BOTH the derivative of the
coframe-conversion coefficient and the original weak defining jet occur. -/
def nativePartial (u : realH1Subspace Q σ a b ha hb) (j : J)
    (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt (b j)))
    (χ : EuStd → ℝ) (V : R4) (i : Fin (Module.finrank ℝ R4)) : EuStd → ℝ := fun y =>
  (fderiv ℝ (nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V) y
    (EuclideanSpace.single i 1))
      (chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
        (realInclusion Q σ a b ha hb u).1 y) +
  nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V y
    (u.1.val.snd (j,some i) y)

/-- Geometrically transported ORIGINAL H1 jets are genuine native-coordinate
weak derivatives, in the pinned derivative-first convention. -/
theorem actual_native_hasWeakPartialDeriv
    (u : realH1Subspace Q σ a b ha hb) (j : J)
    (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt (b j)))
    {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (a j))
    (V : R4) (i : Fin (Module.finrank ℝ R4)) :
    DeGiorgi.HasWeakPartialDeriv i
      (nativePartial Q σ a b ha hb u j η hη χ V i)
      (nativeValue Q σ a b ha hb u j η hη χ V) Set.univ := by
  exact hasWeakPartialDeriv_coefficient_product i
    (chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (realInclusion Q σ a b ha hb u).1)
    (u.1.val.snd (j,some i))
    (real_H1_definingChart_hasWeakPartialDeriv Q σ a b ha hb u j i)
    (nativeCoefficient_contDiff (a j) (cutoffFrameForm Q (b j) η hη) hχ hχa V)
    (ContinuousLinearMap.id ℝ ℝ)

/-- Native values and the full corrected native weak partial are actual L2
functions for every compact native cutoff. No chart density is discarded. -/
theorem actual_native_memLp
    (u : realH1Subspace Q σ a b ha hb) (j : J)
    (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt (b j)))
    {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (a j))
    (V : R4) (i : Fin (Module.finrank ℝ R4)) :
    MemLp (nativeValue Q σ a b ha hb u j η hη χ V) 2 volume ∧
      MemLp (nativePartial Q σ a b ha hb u j η hη χ V i) 2 volume := by
  exact memLp_coefficient_product_and_partial i
    (chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (realInclusion Q σ a b ha hb u).1)
    (u.1.val.snd (j,some i))
    (nativeCoefficient_contDiff (a j) (cutoffFrameForm Q (b j) η hη) hχ hχa V)
    (nativeCoefficient_hasCompactSupport (a j) (cutoffFrameForm Q (b j) η hη) hχc V)
end IndexTheory.Index.ActualOriginalH1NativeWeak4
#print axioms IndexTheory.Index.ActualOriginalH1NativeWeak4.actual_native_hasWeakPartialDeriv
#lint- only unusedArguments simpNF synTaut
