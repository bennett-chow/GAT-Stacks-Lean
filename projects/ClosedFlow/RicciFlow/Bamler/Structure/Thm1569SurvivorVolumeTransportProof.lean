/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SurvivorFlowMeasurableProof

/-! # Theorem 15.69, child (iii): the survivor volume transport, over a local child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724,
"again as in the proof of Theorem 15.60"), the Fubini step of Claim 15.65 (TeX l.5530–5541) for
the field `τ∂_𝔱 - τ∇f`, with (15.70) (TeX l.5585) and (15.71) (TeX l.5589).

The child (iii) `Thm1569SurvivorVolumeTransportStatement'`
(`Thm1569SurvivorMeasureTransportSplit.lean`) is closed in
`thm1569SurvivorVolumeTransport'_of_local` over one named child:

* `Thm1569SurvivorVolumeLocalStatement'` (open): every survivor `y ∈ S₁` has an open
  neighbourhood `O` in the slice `𝒳_{s₁}` such that `ν₂(e A) = ν₁(A)` for every measurable
  `A ⊆ S₁ ∩ O` (subtype measures).

The glue: `e` is bimeasurable (J548, `thm1569SurvivorFlowMeasurable'`); the slice is second
countable, so countably many of the `O` cover `S₁`; on each piece `ν₁|S₁` and the pull-back of
`ν₂|S₂` along `e` agree (`Measure.restrict_iUnion_congr`), so `e_*(ν₁|S₁) = ν₂|S₂`.

## Truth check

True as stated. With `𝔱(γ σ) = σ` on `J`, `sᵢ = (1 + a)σᵢ`, `λ = σ₂/σ₁ = s₂/s₁`. The flow map
`Ψ` of `∂_𝔱 - ∇f` from `s₁` to `s₂` satisfies `Ψ^* g_{s₂} = λ g_{s₁}` (J547's chain,
`thm1569FlowMetricOneChart_of_lie`: `∂_s(Ψ_s^* g_s) = Ψ_s^* g_s / s`), so on charts of dimension
`n` (`thm1569_regularChart_dim_eq`) `Ψ^* dg_{s₂} = λ^{n/2} dg_{s₁}`. The kernel hypothesis is
`K(γ σ₂; e y) = λ^{-n/2} K(γ σ₁; y)`, and `ν = K dg` on regular chart images, so
`ν₂(e A) = ∫_A K(γ σ₂; e ·) λ^{n/2} dg_{s₁} = ∫_A K(γ σ₁; ·) dg_{s₁} = ν₁(A)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (iii-L): the volume transport holds near every survivor.** In the setting of
`Thm1569SurvivorVolumeTransportStatement'` (same binders, including the pinning property of `e`
and the kernel factor along `e`), every survivor `y ∈ S₁` has an open neighbourhood `O` in the
slice `𝒳_{s₁}` such that `ν₂|S₂ (e A) = ν₁|S₁ (A)` for every measurable `A ⊆ S₁` inside `O`.

*Why true.* Both orders of `s₁`, `s₂` occur; by the symmetry `e ↔ e.symm`
(`thm1569_survivorFlow_symm_pinned`, the kernel factor read backwards) take the flow from the later
time `t₂` to the earlier time `t`. (1) Flow box: `thm1569FlowBoxChart'` gives regular charts `c`
(open time `t₂`), `c'` (open time `t`), an open `V ∋ p₀` with `c(p₀, t₂)` the point at `t₂`, and
`Φ : V → M'_{c'}` continuous with `c(p, t₂)` flowing to `c'(Φ p, t)`; take `O` the slice image of
`V` (open: `isOpenEmbedding_slice_of_leftAccumulation`); pinning gives `e (c(p, ·)) = c'(Φ p, ·)`.
(2) Homothety: `Φ^* (c'^* g_t) = (t/t₂) c^* g_{t₂}` on `V` (J547's chain,
`thm1569FlowMetricOneChart_of_lie` / `Thm1569FlowMetricLocalStatement`, equality form), and the
chart dimension is `n` (`thm1569_regularChart_dim_eq`); the Gram-determinant change of variables
(`chartVolumeImage`, `abs_det_mul_sqrt_det_of_transpose_mul_mul`) gives
`vol_{g_t}(Φ D) = (t/t₂)^{n/2} vol_{g_{t₂}}(D)` for Borel `D ⊆ V`, hence the same for integrals of
densities. (3) `ν = K dg` chartwise (`comap_kernel_eq_withDensity_regularPartHeatKernel`) and the
kernel factor `K(γ σ₂; e ·) = λ^{-n/2} K(γ σ₁; ·)` give `ν₂(e A) = ν₁(A)`.
*Size.* 200–300 lines; split as (L-1) flow box and pinning, (L-2) equality-form homothety
volume change of variables between two charts, (L-3) the density computation. -/
def Thm1569SurvivorVolumeLocalStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, ∀ (hτ₁ : 0 < a * -σ₁)
            (hs₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times) (hτ₂ : 0 < a * -σ₂)
            (hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times),
            MeasurableSet (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                (((γ σ₂).time : ℝ) - a * -σ₂)) →
            MeasurableSet (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                (((γ σ₁).time : ℝ) - a * -σ₁)) →
            ∀ e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂) ≃
                thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                  (((γ σ₁).time : ℝ) - a * -σ₁),
              (∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂)) (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime),
                IsOpen J' →
                uIcc (((γ σ₁).time : ℝ) - a * -σ₁) (((γ σ₂).time : ℝ) - a * -σ₂) ⊆ J' →
                J' ⊆ Iio 0 → β (((γ σ₁).time : ℝ) - a * -σ₁) = ⟨⟨_, hs₁⟩, y⟩ →
                Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
                β (((γ σ₂).time : ℝ) - a * -σ₂) = ⟨⟨_, hs₂⟩, e y⟩) →
              (∀ y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂),
                (a * -σ₂) ^ ((n : ℝ) / 2) *
                    R.flow.regularPartHeatKernel (γ σ₂) ⟨⟨_, hs₂⟩, (e y).1⟩ =
                  (a * -σ₁) ^ ((n : ℝ) / 2) *
                    R.flow.regularPartHeatKernel (γ σ₁) ⟨⟨_, hs₁⟩, y.1⟩) →
              ∀ y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂),
                ∃ O : Set (R.flow.Slice ⟨_, hs₁⟩), IsOpen O ∧ (y : R.flow.Slice ⟨_, hs₁⟩) ∈ O ∧
                  ∀ A : Set (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                      (((γ σ₂).time : ℝ) - a * -σ₂)),
                    MeasurableSet A → A ⊆ Subtype.val ⁻¹' O →
                      (thm1560NashMeasure R.flow (γ σ₂) hτ₂ hs₂).comap Subtype.val (e '' A) =
                        (thm1560NashMeasure R.flow (γ σ₁) hτ₁ hs₁).comap Subtype.val A

/-- **Gluing a measure identity along an equivalence from an open cover.** Let `e : X ≃ᵐ Y` be a
measurable equivalence of subtypes of a second-countable space `α`, and `m₁`, `m₂` measures on
`X`, `Y`. If every `x ∈ X` has an open neighbourhood `O` in `α` with `m₂ (e A) = m₁ A` for every
measurable `A ⊆ X ∩ O`, then `e_* m₁ = m₂`. -/
theorem map_measurableEquiv_eq_of_open_cover {α β : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace β]
    {X : Set α} {Y : Set β} (e : X ≃ᵐ Y) (m₁ : Measure X) (m₂ : Measure Y)
    (hloc : ∀ x : X, ∃ O : Set α, IsOpen O ∧ (x : α) ∈ O ∧
      ∀ A : Set X, MeasurableSet A → A ⊆ Subtype.val ⁻¹' O → m₂ (e '' A) = m₁ A) :
    m₁.map e = m₂ := by
  choose O hO hxO hOA using hloc
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have : Countable T := hTc.to_subtype
  let U : T → Set X := fun i => Subtype.val ⁻¹' O i
  have hU : ∀ i, MeasurableSet (U i) := fun i => measurable_subtype_coe (hO i).measurableSet
  have hcov : (⋃ i, U i) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    have hx : (x : α) ∈ ⋃ i ∈ T, O i := by
      rw [hTU]
      exact mem_iUnion.2 ⟨x, hxO x⟩
    obtain ⟨i, hiT, hi⟩ := mem_iUnion₂.1 hx
    exact ⟨⟨i, hiT⟩, hi⟩
  have hm : m₁ = m₂.map e.symm := by
    rw [← Measure.restrict_univ (μ := m₁), ← Measure.restrict_univ (μ := m₂.map e.symm), ← hcov]
    refine (Measure.restrict_iUnion_congr).2 fun i => ?_
    ext D hD
    rw [Measure.restrict_apply hD, Measure.restrict_apply hD, MeasurableEquiv.map_apply,
      ← MeasurableEquiv.image_eq_preimage_symm]
    exact (hOA i (D ∩ U i) (hD.inter (hU i)) inter_subset_right).symm
  rw [hm, MeasurableEquiv.map_map_symm]

/-- **Child (iii) `Thm1569SurvivorVolumeTransportStatement'` over the local child.** `e` is
bimeasurable (J548, `thm1569SurvivorFlowMeasurable'`), and the local identities of
`Thm1569SurvivorVolumeLocalStatement'` glue over a countable subcover of the second-countable
slice (`map_measurableEquiv_eq_of_open_cover`). -/
theorem thm1569SurvivorVolumeTransport'_of_local {n Δ : ℕ}
    (hloc : Thm1569SurvivorVolumeLocalStatement'.{u} E n Δ) :
    Thm1569SurvivorVolumeTransportStatement'.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ a ha
    σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁ hτ₂ hs₂ hX hY e he hk
  obtain ⟨hme, hmes⟩ := thm1569SurvivorFlowMeasurable' E hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W
    hB hSol hSc hK J γ hJo hJc hJneg hγ a ha σ₁ hσ₁ σ₂ hσ₂ hs₁ hs₂ hX hY e he
  let e' : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
        (((γ σ₂).time : ℝ) - a * -σ₂) ≃ᵐ
      thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
        (((γ σ₁).time : ℝ) - a * -σ₁) :=
    { toEquiv := e
      measurable_toFun := hme
      measurable_invFun := hmes }
  exact map_measurableEquiv_eq_of_open_cover e' _ _
    (hloc hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ a ha
      σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁ hτ₂ hs₂ hX hY e he hk)

end RicciFlow.Bamler.Structure
