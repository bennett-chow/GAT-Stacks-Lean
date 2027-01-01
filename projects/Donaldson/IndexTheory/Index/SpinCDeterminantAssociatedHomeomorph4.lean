import IndexTheory.Index.SpinCDeterminantAssociatedCharts4
import Mathlib.Tactic.Linter

/-! The whole actual weight minus one associated line is homeomorphic to
the original determinant total space, over the proved base homeomorphism. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantAssociatedHomeomorph4
open Bundle Set Topology Filter
open scoped Manifold ContDiff
open DeterminantCircle4 DeterminantOrbitBase4 DeterminantAssociatedFiber4
open DeterminantAssociatedCharts4 OrbitPrincipalFiber OrbitAssociatedLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

theorem bijective_totalMap : Function.Bijective (totalMap C) := by
  constructor
  · rintro ⟨p,a⟩ ⟨q,b⟩ h
    have hb : p = q := (baseHomeomorph C).injective (congrArg (fun z => z.proj) h)
    subst q
    have hv : fiberEquiv C p a = fiberEquiv C p b :=
      congrArg (fun z => (show ℂ from z.snd)) h
    exact congrArg (fun v => (⟨p,v⟩ : TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1))))
      ((fiberEquiv C p).injective hv)
  · rintro ⟨x,v⟩
    obtain ⟨q,rfl⟩ := (baseHomeomorph C).surjective x
    refine ⟨⟨q,(fiberEquiv C q).symm v⟩,?_⟩
    change (⟨baseHomeomorph C q,fiberEquiv C q ((fiberEquiv C q).symm v)⟩ :
      C.determinantCore.TotalSpace) = _
    rw [(fiberEquiv C q).apply_symm_apply]

theorem continuous_totalMap : Continuous (totalMap C) := by
  apply continuous_iff_continuousAt.mpr
  intro a₀
  let i := C.indexAt (baseHomeomorph C a₀.proj)
  have ha : baseHomeomorph C a₀.proj ∈ C.baseSet i := C.mem_baseSet_at _
  have hb : Continuous (fun a : TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1)) =>
      baseHomeomorph C a.proj) :=
    (baseHomeomorph C).continuous.comp (FiberBundle.continuous_proj ℂ _)
  have hc := ((lineChart C i).continuousAt ((lineChart C i).mem_source.mpr ha)).snd
  apply (C.determinantCore.localTriv i).continuousAt_of_comp_left
    (f := totalMap C) (x := a₀) hb.continuousAt ha
  apply (hb.continuousAt.prodMk hc).congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.preimage_mem_nhds ((C.isOpen_baseSet i).mem_nhds ha)] with a h
  exact totalMap_chart C i a h

def totalEquiv :
    TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1)) ≃ C.determinantCore.TotalSpace :=
  Equiv.ofBijective (totalMap C) (bijective_totalMap C)

theorem inverse_proj (p : C.determinantCore.TotalSpace) :
    ((totalEquiv C).symm p).proj = (baseHomeomorph C).symm p.proj := by
  apply (baseHomeomorph C).injective
  exact (congrArg (fun z => z.proj) ((totalEquiv C).apply_symm_apply p)).trans
    ((baseHomeomorph C).apply_symm_apply p.proj).symm

theorem inverse_chart (i : ι) (p : C.determinantCore.TotalSpace) (hp : p.proj ∈ C.baseSet i) :
    lineChart C i ((totalEquiv C).symm p) =
      ((baseHomeomorph C).symm p.proj,(C.determinantCore.localTriv i p).2) := by
  have hb : baseHomeomorph C ((totalEquiv C).symm p).proj = p.proj :=
    congrArg (fun z => z.proj) ((totalEquiv C).apply_symm_apply p)
  have h := totalMap_chart C i ((totalEquiv C).symm p) (hb ▸ hp)
  change C.determinantCore.localTriv i (totalEquiv C ((totalEquiv C).symm p)) = _ at h
  rw [(totalEquiv C).apply_symm_apply] at h
  exact Prod.ext (inverse_proj C p) (congrArg Prod.snd h).symm

theorem continuous_inverse : Continuous (totalEquiv C).symm := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  let i := C.indexAt p₀.proj
  have hp : p₀.proj ∈ C.baseSet i := C.mem_baseSet_at _
  have hb : Continuous (fun p : C.determinantCore.TotalSpace =>
      (baseHomeomorph C).symm p.proj) :=
    (baseHomeomorph C).symm.continuous.comp (FiberBundle.continuous_proj ℂ _)
  have hbp : Continuous (fun p : C.determinantCore.TotalSpace => ((totalEquiv C).symm p).proj) := by
    simpa only [inverse_proj] using hb
  have hm : ((totalEquiv C).symm p₀).proj ∈ (lineChart C i).baseSet := by
    change baseHomeomorph C ((totalEquiv C).symm p₀).proj ∈ C.baseSet i
    rw [inverse_proj,(baseHomeomorph C).apply_symm_apply]
    exact hp
  apply (lineChart C i).continuousAt_of_comp_left hbp.continuousAt hm
  have hc := ((C.determinantCore.localTriv i).continuousAt
    ((C.determinantCore.localTriv i).mem_source.mpr hp)).snd
  apply (hb.continuousAt.prodMk hc).congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj ℂ C.determinantCore.Fiber).continuousAt.preimage_mem_nhds
    ((C.isOpen_baseSet i).mem_nhds hp)] with p h
  exact inverse_chart C i p h

def totalHomeomorph :
    TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1)) ≃ₜ C.determinantCore.TotalSpace where
  toEquiv := totalEquiv C
  continuous_toFun := continuous_totalMap C
  continuous_invFun := continuous_inverse C

theorem totalHomeomorph_proj
    (a : TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1))) :
    (totalHomeomorph C a).proj = baseHomeomorph C a.proj := rfl

theorem totalHomeomorph_fiber
    (a : TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1))) :
    (totalHomeomorph C a).snd = fiberEquiv C a.proj a.snd := rfl

end IndexTheory.Index.Spin4.DeterminantAssociatedHomeomorph4
#lint- only unusedArguments simpNF checkType synTaut
