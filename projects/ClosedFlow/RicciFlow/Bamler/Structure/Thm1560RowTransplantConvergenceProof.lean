/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantConvergenceChildren
import RicciFlow.Bamler.Structure.Thm1560KernelTranslationChartProof

/-! # Theorem 15.60, the row transplant convergence over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5470–5479.
`thm1560RowTransplantConvergence_of_children` proves the frozen child (b)
`Thm1560RowTransplantConvergenceStatement E` (`Thm1560RowDoubleWeakTransplantChildren`) over
`LimitRowLocalChartsSliceImmersionStatement E` and
`Thm1560RowTransplantFamilyConvergenceStatement E` (`Thm1560RowTransplantConvergenceChildren`).

*The assembly.* Take compact neighbourhoods `L ⊆ int L'` of `p₁` with `c₁(L', s₁) ⊆ W_α`, put
`O = int L`, and a compact neighbourhood `L₀` of `supp v` with `c₀(L₀, s₀) ⊆ W_β`. The tube lemma
(`regularChart_eventually_forall_toSpaceTime_mem`) gives `ε₁, ε₀ > 0` with `c₁(L', t) ⊆ W_α` for
`|t - s₁| < ε₁` and `c₀(L₀, t) ⊆ W_β` for `|t - s₀| < ε₀`, all chart times. `density_lower` on
the compact `c₁(cl O, s₁)` gives `η, cK`. Then `δ = min(ε₁/2, ε₀/2, η, -s₁/2)`. The floor is
`density_lower` at `σ - s₀`; smoothness is `eventually_slice_smooth` on `int L'`, `int L₀`;
injectivity is `eventually_injOn` and the injectivity of the chart; the bijective differential
is the immersion child on `L'`, `L₀`; the convergence clause is the family child with `L'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (b), `Thm1560RowTransplantConvergenceStatement`, over the immersion and family
children** (see the module docstring). -/
theorem thm1560RowTransplantConvergence_of_children
    (h1 : LimitRowLocalChartsSliceImmersionStatement.{u} E)
    (h2 : Thm1560RowTransplantFamilyConvergenceStatement.{u} E) :
    Thm1560RowTransplantConvergenceStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU
  have : LocallyCompactSpace c₁.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier
  have : LocallyCompactSpace c₀.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₀.dim)) c₀.Carrier
  have hs₁ : s₁ ∈ c₁.times := interior_subset h₁
  have hs₀ : s₀ ∈ c₀.times := interior_subset h₀
  have hι₁ : Continuous fun q : c₁.Carrier => c₁.toSpaceTime (q, ⟨s₁, hs₁⟩) :=
    c₁.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hι₀ : Continuous fun q : c₀.Carrier => c₀.toSpaceTime (q, ⟨s₀, hs₀⟩) :=
    c₀.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  -- `s₁ < 0`, since `c₁(p₁, s₁) ∈ W_α ⊆ ℛ*`
  have hs₁neg : s₁ < 0 := by
    obtain ⟨hsw, -⟩ := A.dom_subset α hx₁
    exact hsw.2
  -- the compact neighbourhoods
  have hW₁ : IsOpen {q : c₁.Carrier | c₁.toSpaceTime (q, ⟨s₁, hs₁⟩) ∈ A.dom α} :=
    (A.dom_open α).preimage hι₁
  have hW₀ : IsOpen {p : c₀.Carrier | c₀.toSpaceTime (p, ⟨s₀, hs₀⟩) ∈ A.dom β} :=
    (A.dom_open β).preimage hι₀
  obtain ⟨L', hL'c, hpL', hL'W⟩ := exists_compact_subset hW₁ hx₁
  obtain ⟨L, hLc, hpL, hLL'⟩ := exists_compact_subset isOpen_interior hpL'
  obtain ⟨L₀, hL₀c, hvL₀, hL₀W⟩ := exists_compact_between hvc hW₀ hvU
  have hclL : closure (interior L) ⊆ L := closure_minimal interior_subset hLc.isClosed
  have hclL' : closure (interior L) ⊆ interior L' := hclL.trans hLL'
  -- the tubes
  have ht₁ := regularChart_eventually_forall_toSpaceTime_mem c₁ h₁ (A.dom_open α) hL'c
    (fun p hp => hL'W hp)
  have ht₀ := regularChart_eventually_forall_toSpaceTime_mem c₀ h₀ (A.dom_open β) hL₀c
    (fun p hp => hL₀W hp)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ t in 𝓝 s₁, t ∈ c₁.times from mem_interior_iff_mem_nhds.1 h₁).and ht₁)
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ t in 𝓝 s₀, t ∈ c₀.times from mem_interior_iff_mem_nhds.1 h₀).and ht₀)
  -- the floor
  have hK₁c : IsCompact ((fun q => c₁.toSpaceTime (q, ⟨s₁, hs₁⟩)) '' closure (interior L)) :=
    (hLc.closure_of_subset interior_subset).image hι₁
  have hK₁s : (fun q => c₁.toSpaceTime (q, ⟨s₁, hs₁⟩)) '' closure (interior L) ⊆ A.dom α := by
    rintro _ ⟨q, hq, rfl⟩
    exact hL'W (interior_subset (hclL' hq))
  obtain ⟨η, hη, cK, hcK, hfl⟩ := A.density_lower α _ hK₁c hK₁s
  -- the window
  set δ : ℝ := min (min (ε₁ / 2) (ε₀ / 2)) (min η (-s₁ / 2)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min hη (by linarith))
  have hδ₁ : δ ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀ : δ ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ -s₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hwin₁ : ∀ t ∈ Icc (s₁ - δ) (s₁ + δ), t ∈ c₁.times ∧
      ∀ hh : t ∈ c₁.times, ∀ p ∈ L', c₁.toSpaceTime (p, ⟨t, hh⟩) ∈ A.dom α := by
    intro t ht
    apply hb₁
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hwin₀ : ∀ t ∈ Icc (s₀ - δ) (s₀ + δ), t ∈ c₀.times ∧
      ∀ hh : t ∈ c₀.times, ∀ p ∈ L₀, c₀.toSpaceTime (p, ⟨t, hh⟩) ∈ A.dom β := by
    intro t ht
    apply hb₀
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hshift : ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), σ + (s₁ - s₀) ∈ Icc (s₁ - δ) (s₁ + δ) :=
    fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hT₁ : Icc (s₁ - δ) (s₁ + δ) ⊆ c₁.times := fun t ht => (hwin₁ t ht).1
  have hT₀ : Icc (s₀ - δ) (s₀ + δ) ⊆ c₀.times := fun t ht => (hwin₀ t ht).1
  refine ⟨interior L, isOpen_interior, hpL, hLc.closure_of_subset interior_subset, δ, hδ,
    by linarith, fun σ hσ => ⟨hT₀ hσ, hT₁ (hshift σ hσ)⟩, ⟨cK, hcK, ?_⟩, ?_, ?_⟩
  · -- the floor, from `density_lower` at `σ - s₀`
    filter_upwards [hfl] with k hk σ hσ q hq
    have h := hk (σ - s₀) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ _ ⟨q, hq, rfl⟩
    have e : (Z (φ (κ k))).T + σ + (s₁ - s₀) =
        (Z (φ (κ k))).T + ((c₁.toSpaceTime (q, ⟨s₁, hs₁⟩)).time : ℝ) + (σ - s₀) := by
      change _ = (Z (φ (κ k))).T + s₁ + (σ - s₀)
      ring
    rw [thm1560RowSliceMap_of_mem _ _ _ hs₁, e]
    exact h
  · -- the local-diffeomorphism property
    have hi₁ := h1 Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α c₁ L' (s₁ - δ) (s₁ + δ)
      hL'c hT₁ (fun t ht hh q hq => (hwin₁ t ht).2 hh q hq)
    have hi₀ := h1 Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A β c₀ L₀ (s₀ - δ) (s₀ + δ)
      hL₀c hT₀ (fun t ht hh q hq => (hwin₀ t ht).2 hh q hq)
    filter_upwards [hi₁, hi₀, A.eventually_slice_smooth α, A.eventually_slice_smooth β,
      A.eventually_injOn α, A.eventually_injOn β] with k hb₁ hb₀ hsm₁ hsm₀ hin₁ hin₀ σ hσ
    have hσt := hshift σ hσ
    have hm₁ : σ + (s₁ - s₀) ∈ c₁.times := hT₁ hσt
    have hm₀ : σ ∈ c₀.times := hT₀ hσ
    have hf₁ : thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) =
        fun y => A.map α k (c₁.toSpaceTime (y, ⟨σ + (s₁ - s₀), hm₁⟩)) :=
      funext (thm1560RowSliceMap_of_mem _ _ _ hm₁)
    have hf₀ : thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ =
        fun y => A.map β k (c₀.toSpaceTime (y, ⟨σ, hm₀⟩)) :=
      funext (thm1560RowSliceMap_of_mem _ _ _ hm₀)
    have hd₁ : ∀ q ∈ interior L', c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hm₁⟩) ∈ A.dom α :=
      fun q hq => (hwin₁ _ hσt).2 hm₁ q (interior_subset hq)
    have hd₀ : ∀ p ∈ interior L₀, c₀.toSpaceTime (p, ⟨σ, hm₀⟩) ∈ A.dom β :=
      fun p hp => (hwin₀ _ hσ).2 hm₀ p (interior_subset hp)
    rw [hf₁, hf₀]
    refine ⟨⟨interior L', isOpen_interior, hclL', (hsm₁ c₁ _ hm₁).mono hd₁, ?_,
        fun q hq => hb₁ _ hσt hm₁ q (interior_subset hq)⟩,
      ⟨interior L₀, isOpen_interior, hvL₀, (hsm₀ c₀ _ hm₀).mono hd₀, ?_,
        fun p hp => hb₀ σ hσ hm₀ p (interior_subset hp)⟩⟩
    · intro q₁ hq₁ q₂ hq₂ h12
      have hx := hin₁ _ (hd₁ q₁ hq₁) _ (hd₁ q₂ hq₂) rfl h12
      exact congrArg Prod.fst (c₁.isOpenEmbedding_toSpaceTime.injective hx)
    · intro q₁ hq₁ q₂ hq₂ h12
      have hx := hin₀ _ (hd₀ q₁ hq₁) _ (hd₀ q₂ hq₂) rfl h12
      exact congrArg Prod.fst (c₀.isOpenEmbedding_toSpaceTime.injective hx)
  · -- the convergence of the transplant families
    intro w hw hwc hwO e f hfam
    exact h2 Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
      v hv hvc L' δ hL'c hδ (fun σ hσ => ⟨hT₀ hσ, hT₁ (hshift σ hσ)⟩)
      (fun σ hσ hh q hq => (hwin₁ _ (hshift σ hσ)).2 hh q hq)
      (fun σ hσ hh p hp => (hwin₀ σ hσ).2 hh p (interior_subset (hvL₀ hp)))
      w hw hwc (hwO.trans (interior_subset.trans (hLL'.trans interior_subset))) e f hfam

end RicciFlow.Bamler.Structure
