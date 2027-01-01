/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectionAt
import OriginalDiscFrameChangeSources

/-! # Finite projections from the projective immersion -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Select a finite set of global linear projections whose
undivided masses cover the entire compact carrier. All
weights here are measured in the chart at the test point. -/
def nativeDiscProjectionCoverContract : Prop :=
  ∀ {X E ι : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (W : X → E → ι → ℂ) (k : X → ι),
    nativeDiscImmersionAtlas T U W k →
    ∃ (A : X → (ι → ℂ) →L[ℂ] E) (J : Finset X),
      ∀ x, ∃ p ∈ J, 0 < nativeDiscProjectionMass
        (fun z => W x z (k p)) (A p ∘ W x) (T x x)

/-- Cover by neighborhoods on which the selected mass stays
positive. Pull every selected determinant back to the frame
at the test point using the common change-of-frame formula. -/
theorem native_disc_projection_cover : nativeDiscProjectionCoverContract := by
  intro X E ι _ _ _ _ _ _ T U W k h
  have hw (p) : AnalyticAt ℂ (W p) (T p p) :=
    (h p).2.2.2.2.1 _ (h p).2.2.2.1
  have hk (p) : ∀ᶠ z in 𝓝 (T p p), W p z (k p) = 1 :=
    ((h p).2.1.eventually_mem (h p).2.2.2.1).mono (h p).2.2.2.2.2.1
  choose A hA using fun p =>
    native_disc_projection_at (W p) (k p) _ (hw p) (hk p) (h p).2.2.2.2.2.2.1
  let s := fun (p x : X) (z : E) => W x z (k p)
  let b := fun p x => A p ∘ W x
  let V := fun p => {x | x ∈ (T p).source ∧ T p x ∈ U p ∧
    0 < nativeDiscProjectionMass (s p p) (b p p) (T p x)}
  have hv (p) (_ : p ∈ univ) : V p ∈ 𝓝 p := by
    have ht := (T p).continuousAt (h p).1
    exact inter_mem ((T p).open_source.mem_nhds (h p).1)
      (ht.preimage_mem_nhds (inter_mem ((h p).2.1.mem_nhds (h p).2.2.2.1) (hA p).2.2))
  obtain ⟨J, _, hJ⟩ := isCompact_univ.elim_nhds_subcover V hv
  refine ⟨A, J, fun x => ?_⟩
  obtain ⟨p, hp, hx, hu, hm⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
  obtain ⟨a, ψ, ha, hψ, _, _, he, hf⟩ := (h p).2.2.2.2.2.2.2 x hx hu
  have hs : s p p =ᶠ[𝓝 (T p x)] a • (s p x ∘ ψ) :=
    hf.mono fun z hz => congrFun hz (k p)
  have hb : b p p =ᶠ[𝓝 (T p x)] a • (b p x ∘ ψ) := by
    filter_upwards [hf] with z hz
    change A p (W p z) = a z • A p (W x (ψ z))
    rw [hz]
    exact map_smul (A p) (a z) (W x (ψ z))
  have hw' : AnalyticAt ℂ (W x) (ψ (T p x)) := he.symm ▸ hw x
  let π := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) (k p)
  have hm' := (native_disc_frame_change _ _ _ _ _ _ _ ha hψ
    ((π.analyticAt _).comp hw').differentiableAt
    (((A p).analyticAt _).comp hw').differentiableAt hs hb).2
  rw [he] at hm'
  refine ⟨p, hp, ?_⟩
  rw [hm'] at hm
  exact pos_of_mul_pos_right hm (sq_nonneg _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projection_cover))

end DifferentialGeometry.PDE.RicciFlow
end
