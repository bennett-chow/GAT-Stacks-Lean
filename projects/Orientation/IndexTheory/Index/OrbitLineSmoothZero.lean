import IndexTheory.Index.OrbitLineZeroTrivialization
import IndexTheory.Index.RealComplexBundleRestrict

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineSmoothZero
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineZeroTrivialization
open scoped ContDiff Manifold
variable {X : Type*} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) [ChartedSpace H (QuotientBase (X := X))]
attribute [local instance] RealComplexBundleRestrict.realModule
  RealComplexBundleRestrict.realTower RealComplexBundleRestrict.realVectorBundle
variable [ContMDiffVectorBundle ∞ ℂ (Line (X := X) 0) I]

/-- The SAME canonical weight-zero trivialization is smooth in the original
native total-space manifold structure. -/
theorem contMDiff_totalEquiv : ContMDiff (I.prod 𝓘(ℝ,ℂ)) (I.prod 𝓘(ℝ,ℂ)) ∞
    (OrbitLineZeroTrivialization.totalEquiv (X := X)) := by
  intro p
  let e := trivializationAt Circle (Fiber (X := X)) p.proj
  let l := trivialization 0 e
  let : MemTrivializationAtlas l := ⟨⟨_,⟨e,inferInstance,rfl⟩,rfl⟩⟩
  have hp : p ∈ l.source := l.mem_source.mpr
    (mem_baseSet_trivializationAt Circle (Fiber (X := X)) p.proj)
  have he : (OrbitLineZeroTrivialization.totalEquiv (X := X) : _ → _)=l := funext (chart_formula e)
  rw [he]
  exact (l.contMDiffOn (IB := I) (n := ∞)).contMDiffAt (l.open_source.mem_nhds hp)

/-- The inverse of the SAME native zero-character trivialization is smooth.
No global principal section is postulated. -/
theorem contMDiff_totalEquiv_symm : ContMDiff (I.prod 𝓘(ℝ,ℂ)) (I.prod 𝓘(ℝ,ℂ)) ∞
    (OrbitLineZeroTrivialization.totalEquiv (X := X)).symm := by
  intro p
  let e := trivializationAt Circle (Fiber (X := X)) p.1
  let l := trivialization 0 e
  let : MemTrivializationAtlas l := ⟨⟨_,⟨e,inferInstance,rfl⟩,rfl⟩⟩
  have hp : (OrbitLineZeroTrivialization.totalEquiv (X := X)).symm p ∈ l.source := l.mem_source.mpr
    (mem_baseSet_trivializationAt Circle (Fiber (X := X)) p.1)
  apply (l.contMDiffAt_iff (IB := I) hp).mpr
  refine ⟨contMDiffAt_fst,?_⟩
  have he : (fun q => (l ((OrbitLineZeroTrivialization.totalEquiv (X := X)).symm q)).2)=Prod.snd := by
    funext q
    rw [← chart_formula e]
    exact congrArg Prod.snd (OrbitLineZeroTrivialization.totalEquiv.apply_symm_apply q)
  rw [he]
  exact contMDiffAt_snd

end IndexTheory.Index.OrbitLineSmoothZero
#lint- only unusedArguments simpNF synTaut
