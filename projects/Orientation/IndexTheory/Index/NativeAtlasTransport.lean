import IndexTheory.Index.ChartDomainTransport
import IndexTheory.Index.RetainedHalfspaceModel
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NativeAtlasTransport
open Set
open scoped ContDiff
variable {X Y V H : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H]

/-- Push EVERY original chart through the specified homeomorphism, on the
existing target topology. All transition maps are exactly unchanged. -/
@[instance_reducible] def chartedSpace (cs : ChartedSpace H X) (e : X ≃ₜ Y) :
    ChartedSpace H Y where
  atlas := ChartDomainTransport.transport e '' cs.atlas
  chartAt y := ChartDomainTransport.transport e (cs.chartAt (e.symm y))
  mem_chart_source y := by
    rw [ChartDomainTransport.source]
    exact ⟨e.symm y,cs.mem_chart_source _,e.apply_symm_apply y⟩
  chart_mem_atlas y := ⟨cs.chartAt (e.symm y),cs.chart_mem_atlas _,rfl⟩

/-- Native smoothness is transported using equality of the full chart
transitions, without assuming a smooth target or altering its topology. -/
theorem isManifold (I : ModelWithCorners ℝ V H) (cs : ChartedSpace H X)
    (hm : @IsManifold ℝ _ V _ _ H _ I ∞ X _ cs) (e : X ≃ₜ Y) :
    @IsManifold ℝ _ V _ _ H _ I ∞ Y _ (chartedSpace cs e) := by
  let := cs
  let := hm
  let := chartedSpace cs e
  refine { compatible := ?_ }
  intro a b ha hb
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  rw [ChartDomainTransport.transition]
  exact (contDiffGroupoid ∞ I).compatible ha hb

/-- All supplied original charts, not just chosen centers, are retained. -/
theorem mem_atlas (cs : ChartedSpace H X) (e : X ≃ₜ Y)
    (c : OpenPartialHomeomorph X H) (hc : c ∈ cs.atlas) :
    ChartDomainTransport.transport e c ∈ (chartedSpace cs e).atlas := ⟨c,hc,rfl⟩
end IndexTheory.Index.NativeAtlasTransport
#lint- only unusedArguments simpNF synTaut
