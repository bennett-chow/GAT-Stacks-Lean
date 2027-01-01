/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.SmoothMetric
import RicciFlow.Geometry.Metric.Family.JointPullback
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalRestriction

/-!
# Strong positivity for backward equations with a potential

Lane L4 of the scout S-HKC (Bamler, Claim 9.23.2, qualitative form). For a smooth metric family
`g` on a manifold `M`, a potential `P` and a smooth nonnegative solution `w` of the backward
equation
`∂_σ w = -(Δ_{g(σ)} w + P w)`
on `(α, β) × U`, with `U ⊆ M` open and connected, a zero propagates forward in `σ` and
positivity propagates backward in `σ`. The conjugate heat equation `□* w = 0`, i.e.
`∂_σ w = -(Δ_{g(σ)} w - R_{g(σ)} w)`, is the case `P = -R`.

Everything is derived from the noncompact strong maximum principle
`strong_maximum_principle_of_smooth_metric` after the time reflection `τ = -σ`; the strong maximum
principle itself is not re-proved. Neither compactness nor completeness of `M` is assumed.

## Main results

- `zero_of_zero_of_bddBelow`: on a connected manifold, with `P` bounded below on every compact
  sub-slab, `w(σ₀, x₀) = 0` forces `w = 0` on `[σ₀, β) × M`.
- `zero_on_of_zero`: the local form on a connected open `U`, with `P` only continuous: a zero at
  `(σ₀, x₀)`, `x₀ ∈ U`, forces `w = 0` on `[σ₀, β) × U`.
- `pos_on_of_pos`: positivity at `(σ₀, x₀)` gives `w > 0` on `(α, σ₀] × U`.
- `zero_on_of_eqOn_zero`: vanishing of `w(σ₀, ·)` on a nonempty subset of `U` (for instance a
  nonempty open set) forces `w = 0` on `[σ₀, β) × U`.
- `exists_pos_on_of_pos`: positivity at `(σ₀, x₀)` gives, for every compact `K ⊆ U`, an `ε > 0`
  with `w > 0` on `((α, β) ∩ (-∞, σ₀ + ε)) × K` (the qualitative replacement for Bamler's
  quantitative bound on the first vanishing time).
- `conjugateHeat_zero_on_of_zero`, `conjugateHeat_pos_on_of_pos`,
  `conjugateHeat_exists_pos_on_of_pos`: the same for the conjugate heat equation, with continuous
  scalar curvature.
-/

open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Parabolic.BackwardPositivity

section Global

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Forward propagation of a zero on a connected manifold** (strong maximum principle for the
backward equation `∂_σ w = -(Δ_{g(σ)} w + P w)`, after the reflection `τ = -σ`). Let `g` be a
jointly smooth metric family on `(α, β) × M`, `M` connected, let `P` be bounded below on
`[a, b] × M` for every `α < a ≤ b < β`, and let `w ≥ 0` be smooth on `(α, β) × M` and solve the
equation there. If `w(σ₀, x₀) = 0`, then `w = 0` on `[σ₀, β) × M`. -/
theorem zero_of_zero_of_bddBelow [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Ioo α β ×ˢ univ))
    (P : ℝ → M → ℝ) (hP : ∀ a b, α < a → b < β → ∃ ell, ∀ σ ∈ Icc a b, ∀ x, ell ≤ P σ x)
    (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ univ))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x + P σ x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hx₀ : w σ₀ x₀ = 0) :
    ∀ σ ∈ Ico σ₀ β, ∀ x, w σ x = 0 := by
  intro σ hσ x
  have hσ₁ : σ < (σ + β) / 2 := by linarith [hσ.2]
  have hσ₁β : (σ + β) / 2 < β := by linarith [hσ.2]
  have hT : -((σ + β) / 2) < -σ₀ := by linarith [hσ.1]
  have hmem : ∀ τ ∈ Icc (-((σ + β) / 2)) (-σ₀), -τ ∈ Ioo α β := fun τ hτ =>
    ⟨by linarith [hσ₀.1, hτ.2], by linarith [hτ.1]⟩
  obtain ⟨ell, hell⟩ := hP σ₀ ((σ + β) / 2) hσ₀.1 hσ₁β
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (fun p : ℝ × M => (-p.1, p.2)) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hmaps : MapsTo (fun p : ℝ × M => (-p.1, p.2)) (Icc (-((σ + β) / 2)) (-σ₀) ×ˢ univ)
      (Ioo α β ×ˢ univ) := fun p hp => ⟨hmem p.1 hp.1, trivial⟩
  have hX : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, (fun _ _ => 0 : ℝ → (x : M) → TangentSpace I x) p.1 p.2⟩ : TangentBundle I M))
      (Icc (-((σ + β) / 2)) (-σ₀) ×ˢ univ) :=
    ((Bundle.contMDiff_zeroSection (IB := I) ℝ (TangentSpace I : M → Type _)
      (n := 0)).continuous.comp
      continuous_snd).continuousOn
  have hsuper : ∀ τ ∈ Ioc (-((σ + β) / 2)) (-σ₀), ∀ y : M,
      P (-τ) y * w (-τ) y ≤ derivWithin (fun q => w (-q) y) (Icc (-((σ + β) / 2)) (-σ₀)) τ -
        (laplacian (LeviCivita (g (-τ))) (g (-τ)) (w (-τ)) y +
          (g (-τ)).inner y ((fun _ _ => 0 : ℝ → (x : M) → TangentSpace I x) τ y)
            (gradientFun (g (-τ)) (w (-τ)) y)) := by
    intro τ hτ y
    have hd := (hPDE (-τ) (hmem τ (Ioc_subset_Icc_self hτ)) y).comp τ (hasDerivAt_neg τ)
    rw [show (fun q => w (-q) y) = (fun σ' => w σ' y) ∘ Neg.neg from rfl,
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT τ (Ioc_subset_Icc_self hτ))]
    simp only [map_zero, zero_apply, add_zero]
    exact le_of_eq (by ring)
  have key := strong_maximum_principle_of_smooth_metric (fun τ => g (-τ)) hT
    (hg.comp hneg.contMDiffOn hmaps) (fun _ _ => 0) hX (fun τ y => w (-τ) y)
    (hw.continuousOn.comp hneg.continuous.continuousOn hmaps)
    (hw.comp hneg.contMDiffOn (hmaps.mono_left (prod_mono Ioc_subset_Icc_self subset_rfl)))
    (fun τ hτ y => hw0 _ (hmem τ hτ) y) (fun τ y => P (-τ) y) ell
    (fun τ hτ y => hell (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ y) hsuper
  have h := key.2.2 x₀ (by simpa only [neg_neg] using hx₀) (-σ)
    ⟨by linarith, by linarith [hσ.1]⟩ x
  simpa only [neg_neg] using h

/-- **Backward propagation of positivity on a connected manifold** (contrapositive of
`zero_of_zero_of_bddBelow`). If `w(σ₀, x₀) > 0`, then `w > 0` on `(α, σ₀] × M`. -/
theorem pos_of_pos_of_bddBelow [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Ioo α β ×ˢ univ))
    (P : ℝ → M → ℝ) (hP : ∀ a b, α < a → b < β → ∃ ell, ∀ σ ∈ Icc a b, ∀ x, ell ≤ P σ x)
    (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ univ))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x + P σ x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hpos : 0 < w σ₀ x₀) :
    ∀ σ ∈ Ioc α σ₀, ∀ x, 0 < w σ x := by
  intro σ hσ x
  have hσJ : σ ∈ Ioo α β := ⟨hσ.1, hσ.2.trans_lt hσ₀.2⟩
  refine (hw0 σ hσJ x).lt_of_ne fun h => ?_
  have h0 := zero_of_zero_of_bddBelow g hg P hP w hw hw0 hPDE hσJ h.symm σ₀ ⟨hσ.2, hσ₀.2⟩ x₀
  exact hpos.ne' h0

end Global

section Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **The local step.** Under the hypotheses of `zero_on_of_zero`, but with `U` only open, a zero
`w(σ₀, x₀) = 0` at `x₀ ∈ U` forces `w = 0` on `[σ₀, β) × V` for a neighbourhood `V` of `x₀`: the
connected component of `x₀` in the interior of a compact neighbourhood of `x₀` inside `U`, on
which `P` is bounded below, with `zero_of_zero_of_bddBelow` applied to the restricted metric
family. -/
theorem exists_nhds_zero_of_zero
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (P : ℝ → M → ℝ)
    (hP : ContinuousOn (Function.uncurry P) (Ioo α β ×ˢ U)) (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x + P σ x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hx₀U : x₀ ∈ U) (hx₀ : w σ₀ x₀ = 0) :
    ∃ V ∈ 𝓝 x₀, ∀ σ ∈ Ico σ₀ β, ∀ x ∈ V, w σ x = 0 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  obtain ⟨K, hKn, hKU, hK⟩ := local_compact_nhds (hU.mem_nhds hx₀U)
  have hx₀K : x₀ ∈ interior K := mem_interior_iff_mem_nhds.2 hKn
  let V : TopologicalSpace.Opens M :=
    ⟨connectedComponentIn (interior K) x₀, isOpen_interior.connectedComponentIn⟩
  have hVK : (V : Set M) ⊆ K := (connectedComponentIn_subset _ _).trans interior_subset
  have hVU : (V : Set M) ⊆ U := hVK.trans hKU
  have hx₀V : x₀ ∈ V := mem_connectedComponentIn hx₀K
  have : ConnectedSpace V :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.2 hx₀K)
  have hslice : ∀ σ ∈ Ioo α β, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (w σ) U := fun σ hσ =>
    hw.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => ⟨hσ, hx⟩
  have hgV := RicciFlow.Geometry.Metric.Family.jointContMDiffOn_of_pullback_inner g (Ioo α β) hg
    (fun σ => (g σ).restrictOpen V) Subtype.val contMDiff_subtype_val
    (fun σ _ x a b => by rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]; rfl)
  have hPV : ∀ a b, α < a → b < β →
      ∃ ell, ∀ σ ∈ Icc a b, ∀ z : V, ell ≤ P σ (z : M) := by
    intro a b ha hb
    obtain ⟨ell, hell⟩ := (isCompact_Icc.prod hK).bddBelow_image (hP.mono (prod_mono
      (fun σ hσ => ⟨ha.trans_le hσ.1, hσ.2.trans_lt hb⟩) hKU))
    exact ⟨ell, fun σ hσ z => hell ⟨(σ, (z : M)), ⟨hσ, hVK z.2⟩, rfl⟩⟩
  have hwV : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun σ (z : V) => w σ z) (Ioo α β ×ˢ univ) :=
    hw.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
      fun p hp => ⟨hp.1, hVU p.2.2⟩
  have hPDEV : ∀ σ ∈ Ioo α β, ∀ z : V, HasDerivAt (fun σ' => w σ' (z : M))
      (-(laplacian (LeviCivita ((g σ).restrictOpen V)) ((g σ).restrictOpen V)
          (fun z' : V => w σ z') z + P σ z * w σ z)) σ := by
    intro σ hσ z
    rw [laplacian_restrictOpen_of_contMDiffOn (g σ) V hU (hslice σ hσ) z (hVU z.2)]
    exact hPDE σ hσ z (hVU z.2)
  refine ⟨V, V.isOpen.mem_nhds hx₀V, fun σ hσ x hx => ?_⟩
  exact zero_of_zero_of_bddBelow (M := V) (fun σ => (g σ).restrictOpen V) hgV
    (fun σ z => P σ z) hPV (fun σ z => w σ z) hwV (fun σ hσ z => hw0 σ hσ z (hVU z.2)) hPDEV
    hσ₀ (x₀ := ⟨x₀, hx₀V⟩) hx₀ σ hσ ⟨x, hx⟩

/-- **Forward propagation of a zero on a connected open set** (Bamler, Claim 9.23.2, the strong
maximum principle step). Let `g` be a jointly smooth metric family on `(α, β) × M`, `U ⊆ M` open
and preconnected, `P` continuous on `(α, β) × U`, and `w ≥ 0` smooth on `(α, β) × U` solving
`∂_σ w = -(Δ_{g(σ)} w + P w)` there. If `w(σ₀, x₀) = 0` with `x₀ ∈ U`, then `w = 0` on
`[σ₀, β) × U`. -/
theorem zero_on_of_zero
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) (P : ℝ → M → ℝ)
    (hP : ContinuousOn (Function.uncurry P) (Ioo α β ×ˢ U)) (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x + P σ x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hx₀U : x₀ ∈ U) (hx₀ : w σ₀ x₀ = 0) :
    ∀ σ ∈ Ico σ₀ β, ∀ x ∈ U, w σ x = 0 := by
  have hcont : ContinuousOn (w σ₀) U :=
    (hw.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun x hx => ⟨hσ₀, hx⟩).continuousOn
  have hZ : ∀ x ∈ U, w σ₀ x = 0 := by
    have : PreconnectedSpace U := Subtype.preconnectedSpace hUc
    have hclosed : IsClosed {z : U | w σ₀ z = 0} := isClosed_eq hcont.domRestrict continuous_const
    have hopen : IsOpen {z : U | w σ₀ z = 0} := by
      refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      obtain ⟨V, hV, hVz⟩ :=
        exists_nhds_zero_of_zero g hg hU P hP w hw hw0 hPDE hσ₀ z.2 hz
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
        fun z' hz' => hVz σ₀ ⟨le_rfl, hσ₀.2⟩ z' hz'
    have huniv := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨x₀, hx₀U⟩, hx₀⟩)
    intro x hx
    have hmem : (⟨x, hx⟩ : U) ∈ {z : U | w σ₀ z = 0} := huniv ▸ mem_univ _
    exact hmem
  intro σ hσ x hx
  obtain ⟨V, hV, hVz⟩ := exists_nhds_zero_of_zero g hg hU P hP w hw hw0 hPDE hσ₀ hx (hZ x hx)
  exact hVz σ hσ x (mem_of_mem_nhds hV)

/-- **Vanishing on a nonempty set forces vanishing on the future** (the form "`w_{σ₀}` vanishes on
a nonempty open set"; openness is not needed). Under the hypotheses of `zero_on_of_zero`, if
`w(σ₀, ·) = 0` on a nonempty `O ⊆ U`, then `w = 0` on `[σ₀, β) × U`. -/
theorem zero_on_of_eqOn_zero
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) (P : ℝ → M → ℝ)
    (hP : ContinuousOn (Function.uncurry P) (Ioo α β ×ˢ U)) (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x + P σ x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {O : Set M} (hOU : O ⊆ U) (hO : O.Nonempty)
    (hvan : ∀ x ∈ O, w σ₀ x = 0) :
    ∀ σ ∈ Ico σ₀ β, ∀ x ∈ U, w σ x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hO
  exact zero_on_of_zero g hg hU hUc P hP w hw hw0 hPDE hσ₀ (hOU hx₀) (hvan x₀ hx₀)

/-- **Backward propagation of positivity on a connected open set** (contrapositive of
`zero_on_of_zero`). Under its hypotheses, if `w(σ₀, x₀) > 0` with `x₀ ∈ U`, then `w > 0` on
`(α, σ₀] × U`. -/
theorem pos_on_of_pos
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) (P : ℝ → M → ℝ)
    (hP : ContinuousOn (Function.uncurry P) (Ioo α β ×ˢ U)) (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x + P σ x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hx₀U : x₀ ∈ U) (hpos : 0 < w σ₀ x₀) :
    ∀ σ ∈ Ioc α σ₀, ∀ x ∈ U, 0 < w σ x := by
  intro σ hσ x hx
  have hσJ : σ ∈ Ioo α β := ⟨hσ.1, hσ.2.trans_lt hσ₀.2⟩
  refine (hw0 σ hσJ x hx).lt_of_ne fun h => ?_
  have h0 := zero_on_of_zero g hg hU hUc P hP w hw hw0 hPDE hσJ hx h.symm σ₀ ⟨hσ.2, hσ₀.2⟩ x₀
    hx₀U
  exact hpos.ne' h0

/-- **Qualitative positivity slightly beyond the positive time** (the qualitative replacement for
Bamler's bound `t'' > t(x∞) + c(α) r*²`). Under the hypotheses of `zero_on_of_zero`, if
`w(σ₀, x₀) > 0` with `x₀ ∈ U`, then for every compact `K ⊆ U` there is `ε > 0` with `w > 0` on
`((α, β) ∩ (-∞, σ₀ + ε)) × K`. For a relatively compact `N'` with `closure N' ⊆ U`, take
`K = closure N'`. -/
theorem exists_pos_on_of_pos
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) (P : ℝ → M → ℝ)
    (hP : ContinuousOn (Function.uncurry P) (Ioo α β ×ˢ U)) (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x + P σ x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hx₀U : x₀ ∈ U) (hpos : 0 < w σ₀ x₀)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε > 0, ∀ σ ∈ Ioo α β, σ < σ₀ + ε → ∀ x ∈ K, 0 < w σ x := by
  have hpos₀ := pos_on_of_pos g hg hU hUc P hP w hw hw0 hPDE hσ₀ hx₀U hpos
  have hWo : IsOpen ((Ioo α β ×ˢ U) ∩ Function.uncurry w ⁻¹' Ioi 0) :=
    hw.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod hU) isOpen_Ioi
  have hsub : ({σ₀} : Set ℝ) ×ˢ K ⊆ (Ioo α β ×ˢ U) ∩ Function.uncurry w ⁻¹' Ioi 0 := by
    rintro ⟨σ, x⟩ ⟨hσ, hx⟩
    rw [mem_singleton_iff] at hσ
    subst hσ
    exact ⟨⟨hσ₀, hKU hx⟩, hpos₀ σ ⟨hσ₀.1, le_rfl⟩ x (hKU hx)⟩
  obtain ⟨u, v, hu, -, hσu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hWo hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu σ₀ (hσu (mem_singleton σ₀))
  refine ⟨ε, hε, fun σ hσ hσε x hx => ?_⟩
  rcases le_or_gt σ σ₀ with h | h
  · exact hpos₀ σ ⟨hσ.1, h⟩ x (hKU hx)
  · have hσb : σ ∈ Metric.ball σ₀ ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, hσε⟩
    exact (huv (show (σ, x) ∈ u ×ˢ v from ⟨hball hσb, hKv hx⟩)).2

/-- **Conjugate heat equation: forward propagation of a zero.** Let `g` be a jointly smooth metric
family on `(α, β) × M` with scalar curvature continuous on `(α, β) × U`, `U ⊆ M` open and
preconnected, and `w ≥ 0` smooth on `(α, β) × U` solving the conjugate heat equation
`∂_σ w = -(Δ_{g(σ)} w - R_{g(σ)} w)` there. If `w(σ₀, x₀) = 0` with `x₀ ∈ U`, then `w = 0` on
`[σ₀, β) × U`. This is `zero_on_of_zero` with `P = -R`. -/
theorem conjugateHeat_zero_on_of_zero
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (Ioo α β ×ˢ U))
    (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x - metricScalarAt (g σ) x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hx₀U : x₀ ∈ U) (hx₀ : w σ₀ x₀ = 0) :
    ∀ σ ∈ Ico σ₀ β, ∀ x ∈ U, w σ x = 0 :=
  zero_on_of_zero g hg hU hUc (fun σ x => -metricScalarAt (g σ) x) hR.neg w hw hw0
    (fun σ hσ x hx => (hPDE σ hσ x hx).congr_deriv (by ring)) hσ₀ hx₀U hx₀

/-- **Conjugate heat equation: backward propagation of positivity.** Under the hypotheses of
`conjugateHeat_zero_on_of_zero`, if `w(σ₀, x₀) > 0` with `x₀ ∈ U`, then `w > 0` on
`(α, σ₀] × U`. -/
theorem conjugateHeat_pos_on_of_pos
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (Ioo α β ×ˢ U))
    (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x - metricScalarAt (g σ) x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hx₀U : x₀ ∈ U) (hpos : 0 < w σ₀ x₀) :
    ∀ σ ∈ Ioc α σ₀, ∀ x ∈ U, 0 < w σ x :=
  pos_on_of_pos g hg hU hUc (fun σ x => -metricScalarAt (g σ) x) hR.neg w hw hw0
    (fun σ hσ x hx => (hPDE σ hσ x hx).congr_deriv (by ring)) hσ₀ hx₀U hpos

/-- **Conjugate heat equation: positivity slightly beyond the positive time.** Under the
hypotheses of `conjugateHeat_zero_on_of_zero`, if `w(σ₀, x₀) > 0` with `x₀ ∈ U`, then for every
compact `K ⊆ U` there is `ε > 0` with `w > 0` on `((α, β) ∩ (-∞, σ₀ + ε)) × K`. -/
theorem conjugateHeat_exists_pos_on_of_pos
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (Ioo α β ×ˢ U))
    (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x - metricScalarAt (g σ) x * w σ x)) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo α β) {x₀ : M} (hx₀U : x₀ ∈ U) (hpos : 0 < w σ₀ x₀)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε > 0, ∀ σ ∈ Ioo α β, σ < σ₀ + ε → ∀ x ∈ K, 0 < w σ x :=
  exists_pos_on_of_pos g hg hU hUc (fun σ x => -metricScalarAt (g σ) x) hR.neg w hw hw0
    (fun σ hσ x hx => (hPDE σ hσ x hx).congr_deriv (by ring)) hσ₀ hx₀U hpos hK hKU

end Local

end RicciFlow.Analysis.Parabolic.BackwardPositivity

end
