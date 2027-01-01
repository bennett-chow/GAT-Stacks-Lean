import IndexTheory.Index.NativeAtlasTransport
import IndexTheory.Index.RetainedNativeBoundary
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NativeBoundaryTransport
open Set
open scoped ContDiff
variable {X Y V H : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H]

/-- Native boundary membership is preserved by the exact transported atlas,
without an assumed diffeomorphism or target boundary identification. -/
theorem boundary (I : ModelWithCorners ℝ V H) (cs : ChartedSpace H X) (e : X ≃ₜ Y) :
    let := cs
    let := NativeAtlasTransport.chartedSpace cs e
    I.boundary Y=e '' I.boundary X := by
  let := cs
  let := NativeAtlasTransport.chartedSpace cs e
  ext y
  change I.IsBoundaryPoint (e.symm y) ↔ y ∈ e '' I.boundary X
  constructor
  · intro hy
    exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
  · rintro ⟨x,hx,rfl⟩
    simpa only [ModelWithCorners.boundary,Set.mem_ofPred_eq,e.symm_apply_apply] using hx
end IndexTheory.Index.NativeBoundaryTransport
#lint- only unusedArguments simpNF synTaut
