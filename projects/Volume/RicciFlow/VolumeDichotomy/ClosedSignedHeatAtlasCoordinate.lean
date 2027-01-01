/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedHeatAtlasOverlap

/-! # The signed coordinate on the union of the prescribed chart windows

The common sequence of stage functions determines a continuous scalar on the
covered spacetime. Its restrictions recover the original chart limits, including
on components that meet through a sequence of moving stage points.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Agreement of the actual pullback limits gives a unique continuous value
at every spacetime point in the union of the chart windows. -/
theorem closedLine_signed_coordinate_on_chart_images {ι : Type*}
    (K : ι → ConvergenceChart P C J) (D : ∀ k, Set (ℝ × (K k).lim.Carrier))
    (hD : ∀ k, IsOpen (D k)) (F : ∀ n : ℕ, (P (some n)).flow.SpaceTime → ℝ)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (v : ∀ k, ℝ × (K k).lim.Carrier → ℝ)
    (hv : ∀ k, ContinuousOn (v k) (D k))
    (hval : ∀ k, TendstoLocallyUniformlyOn (fun n => pullFun ((K k).chart (σ n))
      ((K k).toCarrier (σ n)) (F (σ n))) (v k) atTop (D k)) :
    let Q k := {p : (K k).lim.Carrier × (K k).lim.times | ((p.2 : ℝ),p.1) ∈ D k}
    let Z := ⋃ k, (K k).lim.toSpaceTime '' Q k
    ∃ f : (P none).flow.SpaceTime → ℝ, ContinuousOn f Z ∧
      (∀ k, ∀ p ∈ Q k, f ((K k).lim.toSpaceTime p) = v k (p.2,p.1)) ∧
      ∀ g : (P none).flow.SpaceTime → ℝ,
        (∀ k, ∀ p ∈ Q k, g ((K k).lim.toSpaceTime p) = v k (p.2,p.1)) → EqOn f g Z := by
  classical
  intro Q Z
  let T := (k : ι) × {p : (K k).lim.Carrier × (K k).lim.times // p ∈ Q k}
  let e (a : T) := (K a.1).lim.toSpaceTime a.2.val
  let w (a : T) := v a.1 (a.2.val.2,a.2.val.1)
  have compatible (a b : T) (he : e a = e b) : w a = w b := by
    rcases a with ⟨i, ⟨⟨x, ⟨t, ht⟩⟩, hx⟩⟩
    rcases b with ⟨j, ⟨⟨y, ⟨t', ht'⟩⟩, hy⟩⟩
    have htEq : t = t' := congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) he
    subst t'
    exact closedLine_signed_limits_eq_on_chart_overlap (K i) (K j) F hσ x y t ht ht' he
      (hD j) hy (v i (t,x)) (v j) (hv j _ hy) ((hval i).tendsto_at hx) (hval j)
  let f (z : (P none).flow.SpaceTime) := if h : ∃ a, e a = z then w h.choose else 0
  have agrees (k : ι) (p) (hp : p ∈ Q k) : f ((K k).lim.toSpaceTime p) = v k (p.2,p.1) := by
    let a : T := ⟨k,p,hp⟩
    have h : ∃ b, e b = e a := ⟨a,rfl⟩
    change (if h : ∃ b, e b = e a then w h.choose else 0) = w a
    rw [dite_eq_left h]
    exact compatible h.choose a h.choose_spec
  refine ⟨f, ?_, agrees, ?_⟩
  · apply ContinuousOn.iUnion_of_isOpen
    · intro k
      apply (K k).lim.isOpenEmbedding_toSpaceTime.isInducing.continuousOn_image_iff.mpr
      have hc : Continuous (fun p : (K k).lim.Carrier × (K k).lim.times => ((p.2 : ℝ),p.1)) :=
        (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
      exact ((hv k).comp hc.continuousOn (fun _ hp => hp)).congr (fun p hp => agrees k p hp)
    · intro k
      apply (K k).lim.isOpenEmbedding_toSpaceTime.isOpenMap
      exact (hD k).preimage ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  · intro g hg z hz
    obtain ⟨k,p,hp,rfl⟩ := mem_iUnion.mp hz
    exact (agrees k p hp).trans (hg k p hp).symm

end RicciFlow.VolumeDichotomy
