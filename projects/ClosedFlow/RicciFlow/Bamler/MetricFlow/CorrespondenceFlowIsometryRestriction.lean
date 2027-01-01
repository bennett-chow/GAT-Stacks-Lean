/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometryDistance

/-! # Flow-isometry transport and ambient time restriction of correspondences

Bamler, *Compactness theory of the space of super Ricci flows*, arXiv 2008.09298v2
(`synthflow31-arxiv-2.tex`): flow isometries (l.1019–1029); correspondences and their
restrictions `𝒞|_{Ĩ''}` to arbitrary subsets `Ĩ''` of the ambient time set (l.2901–2918); and the
`𝔽`-distance within a correspondence, uniform over `J`, as an infimum over radii (l.2929–2941),
which may take the value `∞` (l.2952–2954).

Transporting a correspondence backward along slice-wise flow isometries commutes with restricting
its ambient time set to an arbitrary subset. Hence on every such restriction the extended distance
within the correspondence is unchanged when the conjugate heat flows are pushed forward, with the
same retained time set `J`. No measurability of the restriction set, finiteness of the distance,
attainment of the infimum or existence of an admissible comparison is assumed.
-/

set_option autoImplicit false

open Set
open scoped ENNReal Topology

universe u v w

namespace Bamler.MetricFlow.Correspondence

/-- Transporting a correspondence along flow isometries `G i → F i` (arXiv 2008.09298v2,
l.1019–1029) commutes with restricting its ambient time set along the same `hBA : B ⊆ A`
(the restriction `𝒞|_{Ĩ''}` of l.2913–2915). Both sides have the ambient slices of `C` over `B`,
the embedding times `C.times i ∩ B`, and the composite embeddings `C.embedding i ∘ (e i).slice`;
the dependent membership proofs inside the two records agree by proof irrelevance. -/
theorem transportFlowIsometry_restrictTime
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A B : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) (hBA : B ⊆ A) :
    (C.transportFlowIsometry e).restrictTime hBA =
      (C.restrictTime hBA).transportFlowIsometry e :=
  rfl

/-- On every ambient time restriction `hBA : B ⊆ A` of a correspondence (arXiv 2008.09298v2,
l.2913–2915), the `𝔽`-distance within the restricted transported correspondence (l.2929–2941)
equals the distance within the restricted original correspondence between the conjugate heat
flows pushed forward along the flow isometries, with the same `i`, `j` and `J`. The two
infima over radii are identified radius by radius through the existence of admissible
comparisons on the already restricted correspondence, each keeping its own exceptional set and
`J`. The value `⊤` (l.2952–2954), the value `0`, an unattained infimum and arbitrary `B` are
all covered; no comparison is selected or assumed to exist. -/
theorem fDistanceWithin_restrictTime_transportFlowIsometry
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A B : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) (hBA : B ⊆ A)
    (i j : ι) (μ : (G i).ConjugateHeatFlow)
    (ν : (G j).ConjugateHeatFlow) (J : Set ℝ) :
    ((C.transportFlowIsometry e).restrictTime hBA).fDistanceWithin i j μ ν J =
      (C.restrictTime hBA).fDistanceWithin i j
        ((e i).mapConjugateHeatFlow μ) ((e j).mapConjugateHeatFlow ν) J := by
  rw [transportFlowIsometry_restrictTime]
  unfold fDistanceWithin
  exact iInf_congr fun r => iInf_congr_Prop
    (nonempty_admissibleComparison_transportFlowIsometry_iff (C.restrictTime hBA) e i j μ ν J r)
    fun _ => rfl

end Bamler.MetricFlow.Correspondence
