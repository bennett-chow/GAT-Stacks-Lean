/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.PairIsometry
/-! # Transporting a binary correspondence along a pair isometry -/
open MeasureTheory ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} {P Q R : MetricFlowPair.{u} I}
/-- Replace the first pair along an actual almost-always pair isometry.
Restrict its embedding times to the isometry domain and compose its embeddings
with the actual inverse slice maps. The second pair and ambient fibers stay fixed. -/
def BinaryCorrespondence.transportLeft (C : BinaryCorrespondence.{u, v} P R)
    (φ : AEIsometry P Q) : BinaryCorrespondence.{u, v} Q R where
  Space := C.Space
  metric := C.metric
  times := fun | false => C.times false ∩ φ.times | true => C.times true
  subset_domain b := by
    cases b
    · exact fun _ ht => φ.subset_right ht.2
    · exact C.subset_domain true
  subset_ambient b := by
    cases b
    · exact inter_subset_left.trans (C.subset_ambient false)
    · exact C.subset_ambient true
  embedding b := by
    cases b
    · intro t
      exact C.embedding false ⟨t, t.2.1⟩ ∘ (φ.iso.slice ⟨t, t.2.2⟩).symm
    · exact C.embedding true
  isometry_embedding b := by
    cases b
    · intro t
      exact (C.isometry_embedding false ⟨t, t.2.1⟩).comp (φ.iso.slice ⟨t, t.2.2⟩).symm.isometry
    · exact C.isometry_embedding true
/-- The transported first domain is exactly the original domain intersected with
the actual isometry domain. -/
@[simp] theorem BinaryCorrespondence.transportLeft_times_false
    (C : BinaryCorrespondence.{u, v} P R) (φ : AEIsometry P Q) :
    (C.transportLeft φ).times false = C.times false ∩ φ.times := rfl
/-- The second embedding domain is retained exactly. -/
@[simp] theorem BinaryCorrespondence.transportLeft_times_true
    (C : BinaryCorrespondence.{u, v} P R) (φ : AEIsometry P Q) :
    (C.transportLeft φ).times true = C.times true := rfl
/-- The transported first embedding is the original embedding after the actual
inverse slice isometry. -/
@[simp] theorem BinaryCorrespondence.transportLeft_embedding_false
    (C : BinaryCorrespondence.{u, v} P R) (φ : AEIsometry P Q)
    (t : (C.times false ∩ φ.times : Set ℝ)) :
    (C.transportLeft φ).embedding false t =
      C.embedding false ⟨t, t.2.1⟩ ∘ (φ.iso.slice ⟨t, t.2.2⟩).symm := rfl
/-- The second embedding is the original point map. -/
@[simp] theorem BinaryCorrespondence.transportLeft_embedding_true
    (C : BinaryCorrespondence.{u, v} P R) (φ : AEIsometry P Q) (t : C.times true) :
    (C.transportLeft φ).embedding true t = C.embedding true t := rfl

/-- For every ordered retained time pair, transporting the first terminal point
by the actual slice isometry preserves the exact backward kernel comparison cost. -/
theorem BinaryCorrespondence.transportLeft_kernelTransportCost
    (C : BinaryCorrespondence.{u, v} P R) (φ : AEIsometry P Q)
    (s t : (C.transportLeft φ).commonTimes false true) (hst : s ≤ t)
    (x : P.flow.Slice ⟨t, φ.subset_left t.2.1.2⟩)
    (y : R.flow.Slice ⟨t, C.subset_domain true t.2.2⟩) :
    (C.transportLeft φ).kernelTransportCost false true s t hst
      (φ.iso.slice ⟨t, t.2.1.2⟩ x, y) =
      C.kernelTransportCost false true ⟨s, s.2.1.1, s.2.2⟩ ⟨t, t.2.1.1, t.2.2⟩ hst (x, y) := by
  let a : φ.times := ⟨s, s.2.1.2⟩
  let b : φ.times := ⟨t, t.2.1.2⟩
  let f := C.embedding false ⟨s, s.2.1.1⟩
  let g := f ∘ (φ.iso.slice a).symm
  have hg : Measurable g := (C.measurable_embedding false _).comp
    (φ.iso.slice a).symm.continuous.measurable
  have hk := φ.iso.map_kernel a b hst x
  have he : g ∘ (φ.iso.slice a) = f := by
    funext z
    exact congrArg f ((φ.iso.slice a).symm_apply_apply z)
  have hrow : (Q.flow.kernelProbability ⟨s, φ.subset_right a.2⟩
      ⟨t, φ.subset_right b.2⟩ hst (φ.iso.slice b x)).map g =
      (P.flow.kernelProbability ⟨s, φ.subset_left a.2⟩
        ⟨t, φ.subset_left b.2⟩ hst x).map f := by
    apply Subtype.ext
    calc
      _ = ((P.flow.kernel ⟨s, φ.subset_left a.2⟩
          ⟨t, φ.subset_left b.2⟩ hst x).map (φ.iso.slice a)).map g :=
        congrArg (fun m => m.map g) hk.symm
      _ = (P.flow.kernel ⟨s, φ.subset_left a.2⟩
          ⟨t, φ.subset_left b.2⟩ hst x).map (g ∘ (φ.iso.slice a)) :=
        Measure.map_map hg (φ.iso.slice a).continuous.measurable
      _ = _ := congrArg (fun k => (P.flow.kernel ⟨s, φ.subset_left a.2⟩
        ⟨t, φ.subset_left b.2⟩ hst x).map k) he
  exact congrArg₂ wassersteinOnePrimal hrow rfl
end Bamler.MetricFlowPair
