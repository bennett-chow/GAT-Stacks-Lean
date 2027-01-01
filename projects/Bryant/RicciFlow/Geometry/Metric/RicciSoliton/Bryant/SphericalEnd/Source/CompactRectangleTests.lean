/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CompactGraphImage
import Mathlib.Topology.Order.Compact

/-! # Compact stability of the three strict height tests -/
open Set Filter Metric
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- The low left, high right and missing top conditions of a compact set of
rectangle queries persist simultaneously on a compact physical chart core.
Only the heights vary with the stage. -/
theorem eventually_compact_rectangle_height_tests {Z X ι : Type*}
    [MetricSpace Z] [TopologicalSpace X] {u : Filter ι} {K : Set X} (hK : IsCompact K)
    {Q : Set (Z × ℝ × ℝ × ℝ)} (hQ : IsCompact Q) {z : X → Z} {w f : X → ℝ}
    (hz : ContinuousOn z K) (hw : ContinuousOn w K) (hf : ContinuousOn f K)
    {F : ι → X → ℝ} (hF : TendstoUniformlyOn F f u K)
    (hleft : ∀ q ∈ Q, ∀ x ∈ K, z x = q.1 → w x = q.2.1 → f x < q.2.2.2)
    (hright : ∀ q ∈ Q, ∀ x ∈ K, z x = q.1 → w x = q.2.2.1 → q.2.2.2 < f x)
    (htop : ∀ q ∈ Q, ∀ x ∈ K, z x = q.1 → w x ∈ Icc q.2.1 q.2.2.1 → f x ≠ q.2.2.2) :
    ∀ᶠ i in u, ∀ q ∈ Q, ∀ x ∈ K, z x = q.1 →
      (w x = q.2.1 → F i x < q.2.2.2) ∧ (w x = q.2.2.1 → q.2.2.2 < F i x) ∧
      (w x ∈ Icc q.2.1 q.2.2.1 → F i x ≠ q.2.2.2) := by
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let z' (y : Q × K) := z y.2.val
  let w' (y : Q × K) := w y.2.val
  let f' (y : Q × K) := f y.2.val
  let Zq (y : Q × K) := y.1.val.1
  let l (y : Q × K) := y.1.val.2.1
  let r (y : Q × K) := y.1.val.2.2.1
  let a (y : Q × K) := y.1.val.2.2.2
  have hz' : Continuous z' := hz.domRestrict.comp continuous_snd
  have hw' : Continuous w' := hw.domRestrict.comp continuous_snd
  have hf' : Continuous f' := hf.domRestrict.comp continuous_snd
  have hZq : Continuous Zq := by fun_prop
  have hl : Continuous l := by fun_prop
  have hr : Continuous r := by fun_prop
  have ha : Continuous a := by fun_prop
  let T := {y | z' y = Zq y}
  have hT : IsClosed T := isClosed_eq hz' hZq
  obtain ⟨δ₁,hδ₁,h₁⟩ := (hT.inter (isClosed_eq hw' hl)).isCompact.exists_forall_le'
    (ha.sub hf').continuousOn (a := 0) (fun y hy => sub_pos.mpr
      (hleft y.1 y.1.2 y.2 y.2.2 hy.1 hy.2))
  obtain ⟨δ₂,hδ₂,h₂⟩ := (hT.inter (isClosed_eq hw' hr)).isCompact.exists_forall_le'
    (hf'.sub ha).continuousOn (a := 0) (fun y hy => sub_pos.mpr
      (hright y.1 y.1.2 y.2 y.2.2 hy.1 hy.2))
  obtain ⟨δ₃,hδ₃,h₃⟩ := (hT.inter ((isClosed_le hl hw').inter
    (isClosed_le hw' hr))).isCompact.exists_forall_le' ((hf'.sub ha).abs).continuousOn
    (a := 0) (fun y hy => abs_pos.mpr (sub_ne_zero.mpr
      (htop y.1 y.1.2 y.2 y.2.2 hy.1 hy.2)))
  rw [Metric.tendstoUniformlyOn_iff] at hF
  filter_upwards [hF δ₁ hδ₁,hF δ₂ hδ₂,hF δ₃ hδ₃] with i hi₁ hi₂ hi₃ q hq x hx he
  let y : Q × K := (⟨q,hq⟩,⟨x,hx⟩)
  refine ⟨fun hw₁ => ?_, fun hw₂ => ?_,fun hwr heq => ?_⟩
  · have hgap : δ₁ ≤ q.2.2.2 - f x := h₁ y ⟨he,hw₁⟩
    have hdist := hi₁ x hx
    rw [Real.dist_eq,abs_lt] at hdist
    linarith
  · have hgap : δ₂ ≤ f x - q.2.2.2 := h₂ y ⟨he,hw₂⟩
    have hdist := hi₂ x hx
    rw [Real.dist_eq,abs_lt] at hdist
    linarith
  · have hgap : δ₃ ≤ |f x - q.2.2.2| := h₃ y ⟨he,hwr⟩
    have hdist := hi₃ x hx
    rw [heq,Real.dist_eq] at hdist
    exact hdist.not_ge hgap

end BryantBlueprint.SphericalEnd
