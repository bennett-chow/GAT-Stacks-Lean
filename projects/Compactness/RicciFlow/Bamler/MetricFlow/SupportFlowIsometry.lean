/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportRestriction
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.MeasureTheory.Measure.SupportMap

/-!
# Canonical support restriction of flow isometries

A flow isometry preserves intrinsic support even at times with no future point.
Its restriction is a flow isometry of the actual support flows and keeps the
given ambient maps. This construction respects identities, inverses and
composition. A flow with full intrinsic support is canonically isometric to its
support flow; applying this to a support flow gives idempotence.
-/

open MeasureTheory ProbabilityTheory Set

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F G H : MetricFlow.{u} I}

namespace FlowIsometry

/-- A flow isometry sends intrinsic support points to intrinsic support points,
without requiring the existence of a future slice. -/
theorem mapsTo_sliceSupport (e : FlowIsometry F G) (s : I) :
    MapsTo (e.slice s) (F.sliceSupport s) (G.sliceSupport s) := by
  intro x hx
  refine mem_iInter.mpr fun t => mem_iInter.mpr fun hst => mem_iInter.mpr fun y => ?_
  obtain ⟨z, rfl⟩ := (e.slice t).surjective y
  rw [← e.map_kernel s t hst.le z]
  exact Measure.mem_support_map_of_continuous (F.kernel s t hst.le z)
    (e.slice s).continuous (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx t) hst) z)

/-- Intrinsic support is invariant under the given slice maps of a flow isometry. -/
theorem mem_sliceSupport_iff (e : FlowIsometry F G) (s : I) (x : F.Slice s) :
    e.slice s x ∈ G.sliceSupport s ↔ x ∈ F.sliceSupport s := by
  constructor
  · intro hx
    simpa only [symm_slice, IsometryEquiv.symm_apply_apply] using
      e.symm.mapsTo_sliceSupport s hx
  · exact fun hx => e.mapsTo_sliceSupport s hx

private noncomputable def supportSliceIsometry (e : FlowIsometry F G) (s : I) :
    F.supportFlow.Slice s ≃ᵢ G.supportFlow.Slice s where
  toEquiv :=
    { toFun := fun x => ⟨e.slice s x.val, e.mapsTo_sliceSupport s x.property⟩
      invFun := fun x => ⟨(e.slice s).symm x.val, e.symm.mapsTo_sliceSupport s x.property⟩
      left_inv := fun x => Subtype.ext ((e.slice s).symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext ((e.slice s).apply_symm_apply x.val) }
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y => (e.slice s).dist_eq x.val y.val

/-- Restrict the actual slice maps and kernel equations of a flow isometry to
the intrinsic supports. -/
noncomputable def supportFlow (e : FlowIsometry F G) :
    FlowIsometry F.supportFlow G.supportFlow where
  slice s := e.supportSliceIsometry s
  map_kernel s t hst x := by
    apply (G.supportFlow_measurableEmbedding s).map_injective
    have hm :
        ((F.supportFlow.kernel s t hst x).map (e.supportSliceIsometry s)).map
            (Subtype.val : G.supportFlow.Slice s → G.Slice s) =
          (F.supportFlow.kernel s t hst x).map (e.slice s ∘ Subtype.val) :=
      Measure.map_map measurable_subtype_coe (e.supportSliceIsometry s).continuous.measurable
    have hc : (F.supportFlow.kernel s t hst x).map (e.slice s ∘ Subtype.val) =
        (F.kernel s t hst x.val).map (e.slice s) :=
      (Measure.map_map (e.measurable_slice s)
        (show Measurable (Subtype.val : F.supportFlow.Slice s → F.Slice s) from
          measurable_subtype_coe)).symm.trans
        (congrArg (fun μ : Measure (F.Slice s) => μ.map (e.slice s))
          (F.supportFlow_map_kernel s t hst x))
    exact hm.trans (hc.trans ((e.map_kernel s t hst x.val).trans
      (G.supportFlow_map_kernel s t hst (e.supportSliceIsometry t x)).symm))

/-- The support isometry keeps the specified ambient slice map. -/
theorem supportFlow_slice_coe (e : FlowIsometry F G) (s : I) (x : F.supportFlow.Slice s) :
    (e.supportFlow.slice s x).val = e.slice s x.val := rfl

/-- Taking support preserves the identity flow isometry. -/
theorem supportFlow_refl (F : MetricFlow.{u} I) :
    (refl F).supportFlow = refl F.supportFlow := by
  ext s x
  rfl

/-- Taking support preserves composition of the given flow isometries. -/
theorem supportFlow_trans (e : FlowIsometry F G) (f : FlowIsometry G H) :
    (e.trans f).supportFlow = e.supportFlow.trans f.supportFlow := by
  ext s x
  rfl

/-- Taking support preserves the inverse flow isometry. -/
theorem supportFlow_symm (e : FlowIsometry F G) :
    e.symm.supportFlow = e.supportFlow.symm := by
  ext s x
  rfl

end FlowIsometry

/-- If the intrinsic support is already full, its inclusion is a flow isometry
onto the original flow. -/
noncomputable def supportFlowIsometry (F : MetricFlow.{u} I)
    (hF : ∀ s, F.sliceSupport s = univ) : FlowIsometry F.supportFlow F where
  slice s :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, (hF s).symm ▸ mem_univ x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      isometry_toFun := isometry_subtype_coe }
  map_kernel s t hst x := F.supportFlow_map_kernel s t hst x

/-- The full-support comparison is the original subtype inclusion. -/
theorem supportFlowIsometry_slice_coe (F : MetricFlow.{u} I)
    (hF : ∀ s, F.sliceSupport s = univ) (s : I) (x : F.supportFlow.Slice s) :
    (F.supportFlowIsometry hF).slice s x = x.val := rfl

/-- Intrinsic-support restriction is idempotent up to the canonical flow
isometry, including on empty slices and arbitrary time domains. -/
noncomputable def supportFlowIdempotentIsometry (F : MetricFlow.{u} I) :
    FlowIsometry F.supportFlow.supportFlow F.supportFlow :=
  F.supportFlow.supportFlowIsometry F.supportFlow_sliceSupport

end Bamler.MetricFlow
