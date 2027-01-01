import IndexTheory.Index.OrbitLineMultiplication
import Mathlib.Topology.FiberBundle.Constructions

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineProductTopology
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineMultiplication
variable {X : Type*} [MulAction Circle X]

/-- Multiplication on the whole genuine fiber-product total space. -/
def totalProduct (n m : ℤ) : TotalSpace (ℂ × ℂ) (Line (X := X) n ×ᵇ Line m) →
    TotalSpace ℂ (Line (X := X) (n+m)) := fun p => ⟨p.proj,product n m p.proj p.snd.1 p.snd.2⟩

variable [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- In any actual principal chart the SAME weight-addition map is ordinary
complex multiplication, on its full chart domain. -/
theorem chart_formula (n m : ℤ)
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (p : TotalSpace (ℂ × ℂ) (Line (X := X) n ×ᵇ Line m)) :
    trivialization (n+m) e (totalProduct n m p)=
      (p.proj,(trivialization n e ⟨p.proj,p.snd.1⟩).2*
        (trivialization m e ⟨p.proj,p.snd.2⟩).2) := rfl

/-- Joint continuity uses the original PC/GC associated-line topologies and
the native fiber-product topology; no chosen global section is assumed. -/
theorem continuous_totalProduct (n m : ℤ) : Continuous (totalProduct (X := X) n m) := by
  let T := TotalSpace (ℂ × ℂ) (Line (X := X) n ×ᵇ Line m)
  have hd : Continuous (fun p : T => ((⟨p.proj,p.snd.1⟩ : TotalSpace ℂ (Line n)),
      (⟨p.proj,p.snd.2⟩ : TotalSpace ℂ (Line m)))) :=
    (FiberBundle.Prod.isInducing_diag ℂ (Line (X := X) n) ℂ (Line m)).continuous
  have hb : Continuous (fun p : T => p.proj) :=
    (FiberBundle.continuous_proj ℂ (Line (X := X) n)).comp hd.fst
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt Circle (Fiber (X := X)) p.proj
  have hp : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (X := X)) _
  let ln := trivialization n e
  let lm := trivialization m e
  let lout := trivialization (n+m) e
  have hn : ContinuousAt (fun r : T => ln ⟨r.proj,r.snd.1⟩) p :=
    (ln.continuousAt (x := ⟨p.proj,p.snd.1⟩) (ln.mem_source.mpr hp)).comp (f := fun r : T => (⟨r.proj,r.snd.1⟩ : TotalSpace ℂ (Line n))) hd.fst.continuousAt
  have hm : ContinuousAt (fun r : T => lm ⟨r.proj,r.snd.2⟩) p :=
    (lm.continuousAt (x := ⟨p.proj,p.snd.2⟩) (lm.mem_source.mpr hp)).comp (f := fun r : T => (⟨r.proj,r.snd.2⟩ : TotalSpace ℂ (Line m))) hd.snd.continuousAt
  apply lout.continuousAt_of_comp_left (f := totalProduct n m) hb.continuousAt hp
  change ContinuousAt (fun p : T => (p.proj,(ln ⟨p.proj,p.snd.1⟩).2*
    (lm ⟨p.proj,p.snd.2⟩).2)) p
  exact hb.continuousAt.prodMk (hn.snd.mul hm.snd)

end IndexTheory.Index.OrbitLineProductTopology
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.OrbitLineProductTopology.continuous_totalProduct
#print axioms IndexTheory.Index.OrbitLineProductTopology.continuous_totalProduct
#lint- only unusedArguments simpNF synTaut
