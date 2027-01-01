/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCost
/-! # The trivial correspondence of a constant family
Every member of a constant indexed family of one metric flow is embedded at every time of its
domain by the identity of its own slice. This is the trivial correspondence of journal
Remark 6.14.
-/
open Set TopologicalSpace
universe u w
namespace Bamler.MetricFlow.Correspondence
variable {I : Set ℝ}

/-- The trivial correspondence of a constant family: the ambient slices are the actual slices
and every embedding is the identity. -/
def constant (G : MetricFlow.{u} I) (ι : Type w) :
    Correspondence.{u, u} (fun _ : ι => G) I where
  Space t := G.Slice t
  metric t := G.metric t
  times _ := I
  subset_domain _ := subset_rfl
  subset_ambient _ := subset_rfl
  embedding _ _ x := x
  isometry_embedding _ _ := isometry_id

/-- The trivial ambient slices are the complete actual slices. -/
instance constant_completeSpace (G : MetricFlow.{u} I) (ι : Type w) (t : I) :
    CompleteSpace ((constant G ι).Space t) := G.complete t

/-- The trivial ambient slices are the separable actual slices. -/
instance constant_separableSpace (G : MetricFlow.{u} I) (ι : Type w) (t : I) :
    SeparableSpace ((constant G ι).Space t) := G.separable t

@[simp] theorem constant_times (G : MetricFlow.{u} I) (ι : Type w) (i : ι) :
    (constant G ι).times i = I := rfl

/-- Every trivial embedding is the identity of the actual slice. -/
@[simp] theorem constant_embedding_apply (G : MetricFlow.{u} I) (ι : Type w) (i : ι)
    (t : (constant G ι).times i) (x : G.Slice ⟨t, t.2⟩) :
    (constant G ι).embedding i t x = x := rfl

/-- Any two members of the constant family are embedded at every time of the domain. -/
theorem constant_commonTimes (G : MetricFlow.{u} I) (ι : Type w) (i j : ι) :
    (constant G ι).commonTimes i j = I := inter_self I
end Bamler.MetricFlow.Correspondence
