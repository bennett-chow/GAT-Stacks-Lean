/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFromRegularProduct
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas

/-! # Product kernels on the prescribed open atlas at the full strict-past consumer -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Dense joint transition rows on the actual open comparison domains supply the
full strict-past splitting. The time identification carries every original space,
measure and pole to its literal copy in the Appendix B conclusion. -/
def original_interiorGaussianSplit_of_dense_product_rows (full : Q.times = Iic h) :
    let I := (P.originalOpenPairs none).times
    let F := (P.originalOpenPairs none).flow
    ∀ (Y : I → Type u) [∀ t, MetricSpace (Y t)] (e : ∀ t, WithLp 2 (Y t × ℝ) ≃ᵢ F.Slice t),
      ClosedLineFactorProjectedIndependence F Y e →
      ∀ (V : I → Type v) (m : ∀ t, V t → F.Slice t), (∀ t, DenseRange (m t)) →
      (∀ s t (hst : s < t) x, closedLineZeroSectionProductRow F Y e s t hst.le (m t x) =
        F.kernelProbability s t hst.le (m t x)) →
        InteriorGaussianSplit (closedLimitStrictPast Q full) := by
  intro I F Y metric e independence V m dense rows
  let T (t : Iio h) : I := ⟨t,t.2,full.ge (mem_Iic.mpr t.2.le)⟩
  let F' := closedLimitStrictPast Q full
  let Y' (t : Iio h) := Y (T t)
  let e' (t : Iio h) : WithLp 2 (Y' t × ℝ) ≃ᵢ F'.Slice t := e (T t)
  have ind : ClosedLineFactorProjectedIndependence F' Y' e' :=
    fun s t hst x z => independence (T s) (T t) hst x z
  exact interiorGaussianSplit_of_dense_rows F' (closedLineFactorFlow F' Y' e' ind) e'
    (fun t => range (m (T t))) (fun t => dense (T t)) (by
      rintro s t hst _ ⟨x,rfl⟩
      exact (closedLineFactorFlow_productRow_eq_zeroSection F' Y' e' ind s t hst.le _).trans
        (rows (T s) (T t) hst x))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
