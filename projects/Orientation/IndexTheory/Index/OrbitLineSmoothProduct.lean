import IndexTheory.Index.OrbitLineMultiplication
import IndexTheory.Index.RealComplexBundleRestrict
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineSmoothProduct
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineMultiplication
open scoped ContDiff Manifold
variable {X : Type*} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) [ChartedSpace H (QuotientBase (X := X))]
attribute [local instance] RealComplexBundleRestrict.realModule
  RealComplexBundleRestrict.realTower RealComplexBundleRestrict.realVectorBundle
variable (n m : ℤ)
  [ContMDiffVectorBundle ∞ ℂ (Line (X := X) n) I]
  [ContMDiffVectorBundle ∞ ℂ (Line (X := X) m) I]
  [ContMDiffVectorBundle ∞ ℂ (Line (X := X) (n+m)) I]

/-- Genuine multiplication of smooth sections is smooth in the unchanged native
associated-line manifolds. The proof uses the SAME principal chart for all
three integer weights. -/
theorem contMDiff_product_section
    (s : ∀ q, Line (X := X) n q) (t : ∀ q, Line (X := X) m q)
    (hs : ContMDiff I (I.prod 𝓘(ℝ,ℂ)) ∞ (fun q => (⟨q,s q⟩ : TotalSpace ℂ (Line n))))
    (ht : ContMDiff I (I.prod 𝓘(ℝ,ℂ)) ∞ (fun q => (⟨q,t q⟩ : TotalSpace ℂ (Line m)))) :
    ContMDiff I (I.prod 𝓘(ℝ,ℂ)) ∞
      (fun q => (⟨q,product n m q (s q) (t q)⟩ : TotalSpace ℂ (Line (n+m)))) := by
  intro q
  let e := trivializationAt Circle (Fiber (X := X)) q
  have hmem (k : ℤ) : MemTrivializationAtlas (trivialization k e) :=
    ⟨⟨_,⟨e,inferInstance,rfl⟩,rfl⟩⟩
  let := hmem n
  let := hmem m
  let := hmem (n+m)
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (X := X)) q
  have hn := ((trivialization n e).contMDiffAt_section_iff (IB := I) hq).mp (hs q)
  have hm := ((trivialization m e).contMDiffAt_section_iff (IB := I) hq).mp (ht q)
  apply ((trivialization (n+m) e).contMDiffAt_section_iff (IB := I) hq).mpr
  exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiffAt.comp q hn).clm_apply hm

end IndexTheory.Index.OrbitLineSmoothProduct
#lint- only unusedArguments simpNF synTaut
