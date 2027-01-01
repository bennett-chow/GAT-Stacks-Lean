import IndexTheory.Index.NativeAtlasTransport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NativeAtlasSmoothTransport
open Set Topology Filter IsManifold
open scoped ContDiff Manifold
variable {X Y V H : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H]

/-- Transporting the actual whole chart out and back gives the identical chart. -/
theorem cancel (e : X ≃ₜ Y) (c : OpenPartialHomeomorph X H) :
    ChartDomainTransport.transport e.symm (ChartDomainTransport.transport e c)=c := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change c (e.symm (e x))=c x
    rw [e.symm_apply_apply]
  · intro v
    change e.symm (e (c.symm v))=c.symm v
    rw [e.symm_apply_apply]
  · rw [ChartDomainTransport.source,ChartDomainTransport.source]
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,hy⟩
      have hzx : z=x := by simpa only [e.symm_apply_apply] using hy
      exact hzx ▸ hz
    · intro hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩

/-- The specified homeomorphism is smooth for the genuinely transported
native atlas. This proves smoothness rather than assuming it. -/
theorem contMDiff (I : ModelWithCorners ℝ V H) (cs : ChartedSpace H X)
    (hm : @IsManifold ℝ _ V _ _ H _ I ∞ X _ cs) (e : X ≃ₜ Y) :
    let := cs
    let := NativeAtlasTransport.chartedSpace cs e
    ContMDiff I I ∞ e := by
  dsimp only
  let := cs
  let := hm
  let := NativeAtlasTransport.chartedSpace cs e
  let := NativeAtlasTransport.isManifold I cs hm e
  intro x
  let c := cs.chartAt x
  let d := ChartDomainTransport.transport e c
  have hc : c ∈ maximalAtlas I ∞ X := subset_maximalAtlas (cs.chart_mem_atlas x)
  have hd : d ∈ maximalAtlas I ∞ Y := subset_maximalAtlas
    (NativeAtlasTransport.mem_atlas cs e c (cs.chart_mem_atlas x))
  have hx : x ∈ c.source := cs.mem_chart_source x
  have htarget : c x ∈ d.target := by
    rw [ChartDomainTransport.target]
    exact c.map_source hx
  have h := (contMDiffAt_symm_of_mem_maximalAtlas hd htarget).comp x
    (contMDiffAt_of_mem_maximalAtlas hc hx)
  apply h.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  change e y=e (c.symm (c y))
  rw [c.left_inv hy]

end IndexTheory.Index.NativeAtlasSmoothTransport
#lint- only unusedArguments simpNF synTaut
