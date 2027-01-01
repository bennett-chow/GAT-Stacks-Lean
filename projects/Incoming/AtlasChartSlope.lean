/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the manuscript gauge.
-/
import AtlasFrameSlope
import ClassWeight

/-! # The same endpoint and slope tests on the labelled points

The ambient weights need only be smooth in the constructed charts.
The identification supplies smoothness in the given atlas as well.
-/

noncomputable section
open Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm (pullback pullback_add pullback_smul)
open DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof MMPCheck.Projective
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V U : Type*} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ U] [T2Space U]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The same ambient cover is tested at the same point label in both
atlases. In particular this applies when that label is singular. -/
theorem atlas_label_endpoint (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    (a : U ≃ₜ V) (ha : ∀ v, a (b v) = v)
    {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {w : Y → β → ℂ} {A : KahlerCover w ι} {q : V → Y}
    {P : Form F U 2} {Q : Form F V 2} (hq : Continuous q)
    (hp : ModelsCover A (q ∘ a) P) (hc : ModelsCover A q Q) :
    Q = pullback b b.contMDiff P := by
  refine atlas_cover_endpoint b hb (hq.comp a.continuous) hp ?_
  rw [show (q ∘ a) ∘ b = q from funext fun v => congrArg q (ha v)]
  exact hc

/-- Check the slope on the given atlas with one frame through each
point. Smoothness on the other side is used only on incident patches. -/
theorem atlas_chart_slope (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    (a : U ≃ₜ V) (ha : ∀ v, a (b v) = v) (hi : ∀ x, b.symm x = a x)
    {X : Scheme.{0}} {κ : Type*} {r : V → (Sℂ ⟶ X)} {W : κ → X.Opens}
    {H : κ → (Sℂ ⟶ X) → ℝ} {ℓ : ℕ} {T : ℝ}
    {A B : Form F U 2} {C D : Form F V 2}
    (hA : C = pullback b b.contMDiff A) (hB : D = pullback b b.contMDiff B)
    (hr : Continuous (fun v => r v (IsLocalRing.closedPoint ℂ)))
    (hp : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ W j → 0 < H j (r v))
    (hw : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ W j →
      ContDiffAt ℝ ∞ ((H j ∘ r) ∘ (chartAt F v).symm) (chartAt F v v))
    (hχ : FrameSlope (r ∘ a) W H ℓ (T⁻¹ • (B - A))) :
    FrameSlope r W H ℓ (T⁻¹ • (D - C)) := by
  have hs (j : κ) (x : U) (hx : r (a x) (IsLocalRing.closedPoint ℂ) ∈ W j) :
      ∀ᶠ y in 𝓝 x, ContMDiffAt II 𝓘(ℝ) ∞ (fun t => Real.log (H j (r (a t)))) y := by
    have hm : ∀ᶠ y in 𝓝 x, r (a y) (IsLocalRing.closedPoint ℂ) ∈ W j :=
      (hr.comp a.continuous).continuousAt.eventually ((W j).isOpen.eventually_mem hx)
    filter_upwards [hm] with y hy
    let v := a y
    let c := chartAt F v
    have hv := mem_chart_source F v
    have hc := contMDiffAt_of_mem_maximalAtlas
      (ComplexManifold.maximalAtlas_real
        (IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) v)) hv
    have hn : (H j ∘ r) (c.symm (c v)) ≠ 0 := by rw [c.left_inv hv]; exact (hp j v hy).ne'
    have hl := ((hw j v hy).log hn).contMDiffAt.comp v hc
    have ht : ContMDiffAt II 𝓘(ℝ) ∞ (fun z => Real.log (H j (r z))) v := by
      refine hl.congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.eventually_mem hv] with z hz
      exact congrArg (fun t => Real.log (H j (r t))) (c.left_inv hz).symm
    have ha' : ContMDiff II II ∞ a := (show (a : U → V) = b.symm from
      (funext hi).symm).symm ▸ b.symm.contMDiff
    exact ht.comp y (ha' y)
  have h := atlas_frame_slope (r := r ∘ a) b hb hs hχ
  rw [show (r ∘ a) ∘ b = r from funext fun v => congrArg r (ha v),
    pullback_smul, sub_eq_add_neg, ← neg_one_smul ℝ A, pullback_add, pullback_smul,
    neg_one_smul, ← sub_eq_add_neg, ← hA, ← hB] at h
  exact h

end MMPCheck
end
