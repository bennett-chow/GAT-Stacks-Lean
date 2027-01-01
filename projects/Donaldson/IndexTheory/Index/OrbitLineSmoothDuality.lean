import IndexTheory.Index.OrbitLineDuality
import IndexTheory.Index.RealComplexBundleRestrict
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineSmoothDuality
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineDuality
open scoped ContDiff Manifold
variable {X : Type*} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) [ChartedSpace H (QuotientBase (X := X))]
attribute [local instance] RealComplexBundleRestrict.realModule
  RealComplexBundleRestrict.realTower RealComplexBundleRestrict.realVectorBundle
variable (n : ℤ)
  [ContMDiffVectorBundle ∞ ℂ (Line (X := X) n) I]
  [ContMDiffVectorBundle ∞ ℂ (Line (X := X) (-n)) I]

/-- The actual perfect opposite-weight pairing is smooth on smooth sections,
in the original native line manifolds and with no chosen global principal section. -/
theorem contMDiff_pairing
    (s : ∀ q, Line (X := X) n q) (t : ∀ q, Line (X := X) (-n) q)
    (hs : ContMDiff I (I.prod 𝓘(ℝ,ℂ)) ∞ (fun q => (⟨q,s q⟩ : TotalSpace ℂ (Line n))))
    (ht : ContMDiff I (I.prod 𝓘(ℝ,ℂ)) ∞ (fun q => (⟨q,t q⟩ : TotalSpace ℂ (Line (-n))))) :
    ContMDiff I 𝓘(ℝ,ℂ) ∞ (fun q => pairing n q (s q) (t q)) := by
  intro q
  let e := trivializationAt Circle (Fiber (X := X)) q
  have hmem (k : ℤ) : MemTrivializationAtlas (trivialization k e) :=
    ⟨⟨_,⟨e,inferInstance,rfl⟩,rfl⟩⟩
  let := hmem n
  let := hmem (-n)
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (X := X)) q
  have hn := ((trivialization n e).contMDiffAt_section_iff (IB := I) hq).mp (hs q)
  have hm := ((trivialization (-n) e).contMDiffAt_section_iff (IB := I) hq).mp (ht q)
  have he : (fun r => pairing n r (s r) (t r))=
      (fun r => (trivialization n e ⟨r,s r⟩).2*(trivialization (-n) e ⟨r,t r⟩).2) := by
    funext r
    exact pairing_apply n r (s r) (t r) (e.principalSection r)
  rw [he]
  exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiffAt.comp q hn).clm_apply hm

end IndexTheory.Index.OrbitLineSmoothDuality
#lint- only unusedArguments simpNF synTaut
