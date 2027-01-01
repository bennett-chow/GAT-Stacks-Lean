/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowComponentClosedSplitting
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.Bamler.MetricFlow.SliceBallDimension

/-! # (AC-T) proved: the slice action preserves window survivors

Proof of the frozen `CentredWindowSurvivorTranslateStatement`
(`CentredLimitWindowComponentClosedSplitting.lean`; Bamler III line 7131). Only the fields of
`IsPastSpacetimeSplitting` are used.

Let `x = c'(b', τ)` be a window survivor, `x₁ = c'(b', -5/8) ∈ S`, `τ < -1/2`.

* The window and `τ` are open times of `c'` (`τ` by regularity of `x`), all `< -1/2`, so the
  `chart` field for `c'` and `v` gives a chart `c''` over the window through `Ψ_v(x)` at `τ` and
  through `Ψ_v(x₁)` at `-5/8`.
* **The dimension risk.** The path `γ(s) = Ψ_{s v}(x₁)` is continuous (`continuousOn`), and each
  `γ(s)` lies at time `-5/8` on a chart over the window (`chart` for `s v`). The dimension of the
  charts through `γ(s)` is locally constant in `s` (an open chart image through `γ(s₀)` contains
  `γ(s)` for `s` near `s₀`, and two charts through one point have the same dimension), hence
  constant on `ℝ`, and it is `4` at `s = 0` (`γ(0) = x₁`). So every `γ(s)` is a point of the
  slice manifold `SliceManifold R.flow (-5/8) 4`, and a window point. No dimension theorem for
  the limit is needed.
* `s ↦ γ(s)` is a continuous path of window points from `x₁ ∈ S`, so `γ(1) = Ψ_v(x₁) ∈ S`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(AC-T) proved.** -/
theorem centredWindowSurvivorTranslate : CentredWindowSurvivorTranslateStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C _ u' Ψ hS x₀ x hx hxt v hv
  obtain ⟨c', b', τ, h₂, x₁, hI, hxe, hx₁⟩ := hx
  have hwin : ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), t ∈ c'.openTimes ∩ Iio (-1 / 2) := fun t ht =>
    ⟨⟨hI ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hI)⟩,
      ht.2⟩
  have h58 : (-5 / 8 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := ⟨by norm_num, by norm_num⟩
  set x₁' : R.flow.SpaceTime :=
    (((x₁ : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)
    with hx₁'
  have hx₁P : x₁' ∈ pastRegularPart R.flow := by
    refine ⟨((x₁ : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2, ?_⟩
    rw [hx₁', SliceManifold.time_val]
    norm_num
  -- the charts over the window through the translates of `x₁`
  have hchart : ∀ s : EuclideanSpace ℝ (Fin 2), ∃ (χ : R.flow.RegularChart) (a : χ.Carrier)
      (hχ : (-5 / 8 : ℝ) ∈ χ.times), Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ χ.times ∧
        χ.toSpaceTime (a, ⟨-5 / 8, hχ⟩) = pastSliceActionPoint Ψ s x₁' := by
    intro s
    obtain ⟨c'', f, hsub, hmap, -⟩ := hS.chart c' s
    obtain ⟨hχ, hχe⟩ := hmap b' ⟨-5 / 8, h₂⟩ (hwin _ h58).1 (by norm_num)
    exact ⟨c'', f b', hχ, fun t ht => hsub (hwin t ht), hχe.trans (by rw [hx₁])⟩
  set γ : ℝ → R.flow.SpaceTime := fun s => pastSliceActionPoint Ψ (s • v) x₁' with hγ
  have hγc : Continuous γ :=
    hS.continuousOn.comp_continuous ((continuous_id.smul continuous_const).prodMk
      continuous_const) fun _ => ⟨mem_univ _, hx₁P⟩
  have hγ0 : γ 0 = x₁' := by
    change pastSliceActionPoint Ψ ((0 : ℝ) • v) x₁' = x₁'
    rw [zero_smul]
    change (⟨x₁'.time, Ψ x₁'.time 0 x₁'.point⟩ : R.flow.SpaceTime) = x₁'
    rw [hS.zero _ hx₁P]
  -- the dimension of the charts through `γ s` is `4`
  choose χ a hχ hχI hχe using fun s : ℝ => hchart (s • v)
  have hdim_any : ∀ s (ψ : R.flow.RegularChart) (b : ψ.Carrier) (hb : (-5 / 8 : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (b, ⟨-5 / 8, hb⟩) = γ s → ψ.dim = (χ s).dim := fun s ψ b hb hψ =>
    RegularChart.dim_eq_of_toSpaceTime_eq_of_mem ψ (χ s) hb (hχ s) (hψ.trans (hχe s).symm)
  have hloc : IsLocallyConstant fun s => (χ s).dim := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    have hopen := (χ s₀).isOpen_range_toSpaceTime
    have hmem : γ s₀ ∈ range (χ s₀).toSpaceTime := ⟨_, hχe s₀⟩
    filter_upwards [hγc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with s hs
    obtain ⟨⟨b, r⟩, hbr⟩ := hs
    have hr : (r : ℝ) = -5 / 8 := by
      have := congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hbr
      simp only [RegularChart.toSpaceTime_time] at this
      rw [this]
      change ((x₁'.time : ℝ)) = -5 / 8
      rw [hx₁', SliceManifold.time_val]
    obtain ⟨r, hr'⟩ := r
    simp only at hr
    subst hr
    exact ((hdim_any s (χ s₀) b hr' hbr).symm)
  have hdim0 : (χ 0).dim = 4 :=
    SliceManifold.dim_eq_of_toSpaceTime_eq (x₁ : SliceManifold R.flow (-5 / 8) 4) (χ 0) (hχ 0)
      ((hχe 0).trans hγ0)
  have hdim : ∀ s, (χ s).dim = 4 := fun s =>
    (hloc.apply_eq_of_preconnectedSpace s 0).trans hdim0
  -- the path in the slice manifold
  set σ : ℝ → SliceManifold R.flow (-5 / 8) 4 := fun s =>
    (χ s).toSliceManifold (mem_openTimes_of_window (χ s) (hχI s)) (hdim s) (a s) with hσ
  have hσγ : ∀ s, ((σ s : R.flow.regularPart) : R.flow.SpaceTime) = γ s := hχe
  have hσc : Continuous σ := by
    refine ((IsEmbedding.subtypeVal.comp SliceManifold.isEmbedding_val).continuous_iff).2 ?_
    exact hγc.congr fun s => (hσγ s).symm
  have hσW : range σ ⊆ windowSlicePoints R.flow := by
    rintro _ ⟨s, rfl⟩
    exact ⟨χ s, a s, hχ s, hχI s, rfl⟩
  have hσ0 : σ 0 = x₁ := SliceManifold.ext (Subtype.ext ((hσγ 0).trans hγ0))
  have hx₁S : (x₁ : SliceManifold R.flow (-5 / 8) 4) ∈
      connectedComponentIn (windowSlicePoints R.flow) x₀ := x₁.2
  have hσS : σ 1 ∈ connectedComponentIn (windowSlicePoints R.flow) x₀ := by
    rw [connectedComponentIn_eq hx₁S]
    exact (isPreconnected_range hσc).subset_connectedComponentIn ⟨0, hσ0⟩ hσW ⟨1, rfl⟩
  -- the translated survivor
  obtain ⟨c'', f, hsub, hmap, -⟩ := hS.chart c' v
  have hτo : (τ : ℝ) ∈ c'.openTimes :=
    c'.mem_openTimes_of_isRegularPoint (b', τ) (by rw [hxe]; exact x.2)
  have hτlt : (τ : ℝ) < -1 / 2 := by
    have := hxt
    rw [← hxe, RegularChart.toSpaceTime_time] at this
    exact this
  obtain ⟨hτ'', hτe⟩ := hmap b' τ hτo hτlt
  obtain ⟨h58'', h58e⟩ := hmap b' ⟨-5 / 8, h₂⟩ (hwin _ h58).1 (by norm_num)
  refine ⟨c'', f b', ⟨τ, hτ''⟩, h58'', ⟨σ 1, hσS⟩, fun t ht => hsub (hwin t ht), ?_, ?_⟩
  · rw [hτe, hxe]
  · rw [h58e, hx₁]
    change _ = ((σ 1 : R.flow.regularPart) : R.flow.SpaceTime)
    rw [hσγ 1]
    change _ = pastSliceActionPoint Ψ ((1 : ℝ) • v) x₁'
    rw [one_smul]

end RicciFlow.Bamler.Structure
