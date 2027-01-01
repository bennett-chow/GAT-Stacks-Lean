/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.WeaklyTwiceDifferentiable
import RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
import RicciFlow.Analysis.Parabolic.HeatAdjoint

/-! # The heat-operator measure `μ_{□u}` (Bamler III, Proposition 4.11)

Source: Bamler, *Structure theory of non-collapsed limits of Ricci flows*,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 4.11 (`Prop_weak_square`,
equations `eq_weak_nabla_duality`, `eq_weak_square_duality`).

This file holds the definition of `μ_{□u}` (skeleton ledger `D14`), the spacetime form of
Definition 4.6 that Proposition 4.11 needs, and the statement of Proposition 4.11.

Representation choices.
* Spacetime is `ℝ × M`, time first, with the model `𝓘(ℝ, ℝ).prod I`, as in
  `EvolvingSlabVolume`. A time-dependent function is `u : ℝ → M → ℝ`, and the spacetime
  function is `Function.uncurry u`. The time interval `J` is open. Definition 4.6 is drafted
  only for boundaryless models (`WeaklyTwiceDifferentiable`), so closed ends of the source's
  interval `I`, where `M × I` has boundary, are not covered.
* Definition 4.6 on the open set `J ×ˢ univ`: `SpacetimeWeaklyTwiceDifferentiableOn`. Its local
  conditions (1)-(4) are `IsWeakC2Approximation` for a Riemannian metric on spacetime, with the
  neighbourhood inside the open set.
* The signed measure: a pair `(μp, μn)` of measures on `ℝ × M`, its Jordan decomposition. They
  are mutually singular, carried by `J ×ˢ univ`, and finite on every closed slab
  `slab a b = Icc a b ×ˢ univ` with `a, b ∈ J`. Since `M` is compact, the last condition is
  exactly locally finite total variation on `M × J`. A Mathlib `SignedMeasure` is finite, which
  `μ_{□u}` need not be. The pair gives `|μ| = μp + μn`, `(μ)₊ = μp`, `(μ)₋ = μn` as used in
  Proposition 4.14, and integrals of conjugate-heat-kernel weights as used later.
* Test functions `φ ∈ C²_c(M × [a, b])`: functions `φ : ℝ → M → ℝ` with `uncurry φ` of class
  `C²` on all of `ℝ × M`. `M` is compact, so the support condition is automatic, and every `C²`
  function on the closed slab extends to a `C²` function on `ℝ × M`. The integral
  `∫_{M × [a,b]} φ dμ_{□u}` is `∫ z in slab a b, φ z.1 z.2 ∂μp - ∫ z in slab a b, φ z.1 z.2 ∂μn`,
  so slices at the ends `a` and `b` are included.
* `□* φ` is `heatAdjoint g φ = -∂ₜφ - Δφ - ½ tr(∂ₜ g) φ`, the formal adjoint for the actual
  evolving volume. Along a Ricci flow `½ tr(∂ₜ g) = -R`, so it is the source's
  `□* φ = -∂ₜφ - Δφ + Rφ`. `dg_t dt` on the slab is `slabVolume g a b`.
* The source's `C¹_c` vector fields in `eq_weak_nabla_duality` are smooth vector fields here,
  the domain of the pinned `divergenceG`. `X · ∇u` is written `du(X)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Function
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (I) in
/-- **Bamler III, Definition 4.6, on spacetime**, on an open set `W ⊆ ℝ × M`. The function
`uncurry u` is continuous on `W`, locally Lipschitz in every extended chart of `ℝ × M`, and
each point of `W` has an open neighbourhood `U ⊆ W`, a Riemannian metric on spacetime, a family
and a constant with conditions (1)-(4). For `W = univ` this is `WeaklyTwiceDifferentiable` for
the model `𝓘(ℝ, ℝ).prod I`. -/
def SpacetimeWeaklyTwiceDifferentiableOn (W : Set (ℝ × M)) (u : ℝ → M → ℝ) : Prop :=
  ContinuousOn (uncurry u) W ∧
  (∀ α : ℝ × M, LocallyLipschitzOn
      ((extChartAt (𝓘(ℝ, ℝ).prod I) α).target ∩ (extChartAt (𝓘(ℝ, ℝ).prod I) α).symm ⁻¹' W)
      (uncurry u ∘ (extChartAt (𝓘(ℝ, ℝ).prod I) α).symm)) ∧
  ∀ z ∈ W, ∃ U : Set (ℝ × M), IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧
    ∃ (G : SmoothRiemannianMetric (𝓘(ℝ, ℝ).prod I) (ℝ × M)) (v : ℝ → ℝ × M → ℝ) (C : ℝ),
      IsWeakC2Approximation G U (uncurry u) v C

/-- Definition 4.6 on all of spacetime, `WeaklyTwiceDifferentiable` for the model
`𝓘(ℝ, ℝ).prod I`, gives the open-set form on every open set. -/
theorem WeaklyTwiceDifferentiable.spacetimeWeaklyTwiceDifferentiableOn [I.Boundaryless]
    {u : ℝ → M → ℝ} (hu : WeaklyTwiceDifferentiable (𝓘(ℝ, ℝ).prod I) (uncurry u))
    {W : Set (ℝ × M)} (hW : IsOpen W) : SpacetimeWeaklyTwiceDifferentiableOn I W u := by
  refine ⟨hu.continuous.continuousOn, fun α => (hu.locallyLipschitz α).mono inter_subset_left,
    fun z hz => ?_⟩
  obtain ⟨U, hU, hzU, G, v, C, hA⟩ := hu.exists_local z
  exact ⟨U ∩ W, hU.inter hW, ⟨hzU, hz⟩, inter_subset_right, G, v, C, hA.mono inter_subset_left⟩

/-- The test functions of `eq_weak_square_duality`: `uncurry φ` is `C²` on `ℝ × M`. -/
def IsSpacetimeC2 (φ : ℝ → M → ℝ) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry φ)

/-- The right side of the first equality in `eq_weak_square_duality`:
`∫_M u φ dg_t |_{t=a}^{t=b} + ∫_a^b ∫_M u □*φ dg_t dt`. -/
def heatDualityFunctional (g : ℝ → SmoothRiemannianMetric I M) (u φ : ℝ → M → ℝ)
    (a b : ℝ) : ℝ :=
  (∫ x, u b x * φ b x ∂riemannianVolumeMeasure (I := I) (M := M) (g b)) -
    (∫ x, u a x * φ a x ∂riemannianVolumeMeasure (I := I) (M := M) (g a)) +
    ∫ z, u z.1 z.2 * heatAdjoint g φ z.1 z.2 ∂slabVolume g a b

/-- **Skeleton `D14`: `(μp, μn)` is the Jordan decomposition of `μ_{□u}`** for `u` on `M × J`.
The two measures are carried by `J ×ˢ univ`, finite on each closed slab with ends in `J`,
mutually singular, and every `C²` test function satisfies the first equality of
`eq_weak_square_duality` on every slab `[a, b] ⊆ J`. -/
structure IsHeatOperatorMeasure (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (u : ℝ → M → ℝ) (μp μn : Measure (ℝ × M)) : Prop where
  pos_compl : μp (J ×ˢ (univ : Set M))ᶜ = 0
  neg_compl : μn (J ×ˢ (univ : Set M))ᶜ = 0
  pos_slab_lt_top : ∀ a ∈ J, ∀ b ∈ J, μp (slab (M := M) a b) < ⊤
  neg_slab_lt_top : ∀ a ∈ J, ∀ b ∈ J, μn (slab (M := M) a b) < ⊤
  mutuallySingular : μp ⟂ₘ μn
  duality : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → ∀ φ : ℝ → M → ℝ, IsSpacetimeC2 (I := I) φ →
    (∫ z in slab (M := M) a b, φ z.1 z.2 ∂μp) - (∫ z in slab (M := M) a b, φ z.1 z.2 ∂μn) =
      heatDualityFunctional g u φ a b

open Classical in
/-- **Skeleton `D14`: the measure `μ_{□u}`**, as its Jordan pair `(μ₊, μ₋)`. It is a chosen
pair satisfying `IsHeatOperatorMeasure` when one exists, and `(0, 0)` otherwise. Proposition
4.11 says that one exists, and that it is unique. -/
def heatOperatorMeasure (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (u : ℝ → M → ℝ) :
    Measure (ℝ × M) × Measure (ℝ × M) :=
  if h : ∃ p : Measure (ℝ × M) × Measure (ℝ × M), IsHeatOperatorMeasure g J u p.1 p.2 then
    h.choose else (0, 0)

theorem isHeatOperatorMeasure_heatOperatorMeasure {g : ℝ → SmoothRiemannianMetric I M}
    {J : Set ℝ} {u : ℝ → M → ℝ} {μp μn : Measure (ℝ × M)}
    (h : IsHeatOperatorMeasure g J u μp μn) :
    IsHeatOperatorMeasure g J u (heatOperatorMeasure g J u).1 (heatOperatorMeasure g J u).2 := by
  have hex : ∃ p : Measure (ℝ × M) × Measure (ℝ × M), IsHeatOperatorMeasure g J u p.1 p.2 :=
    ⟨(μp, μn), h⟩
  unfold heatOperatorMeasure
  split_ifs
  exact hex.choose_spec

/-- Non-vacuity: `u = 0` has heat-operator measure `(0, 0)`. -/
theorem isHeatOperatorMeasure_zero (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) :
    IsHeatOperatorMeasure g J (fun _ _ => (0 : ℝ)) 0 0 where
  pos_compl := rfl
  neg_compl := rfl
  pos_slab_lt_top _ _ _ _ := by simp
  neg_slab_lt_top _ _ _ _ := by simp
  mutuallySingular := Measure.MutuallySingular.zero_left
  duality _ _ _ _ _ _ _ := by simp [heatDualityFunctional]

/-- Non-vacuity: the duality is binding. For `u = 0` a unit point mass at a time of `J` is not
`μ₊`, as the constant test function `1` shows. -/
theorem not_isHeatOperatorMeasure_zero_dirac (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (x : M) :
    ¬ IsHeatOperatorMeasure g J (fun _ _ => (0 : ℝ)) (Measure.dirac (t, x)) 0 := by
  intro h
  have hφ : IsSpacetimeC2 (I := I) (M := M) (fun _ _ => (1 : ℝ)) := contMDiff_const
  have hd := h.duality t ht t ht le_rfl _ hφ
  have hs : MeasurableSet (slab (M := M) t t) := measurableSet_Icc.prod MeasurableSet.univ
  have hmem : (t, x) ∈ slab (M := M) t t := ⟨⟨le_rfl, le_rfl⟩, mem_univ x⟩
  classical
  simp [heatDualityFunctional, restrict_dirac' hs, hmem] at hd

end RicciFlow.Bamler.Weak
