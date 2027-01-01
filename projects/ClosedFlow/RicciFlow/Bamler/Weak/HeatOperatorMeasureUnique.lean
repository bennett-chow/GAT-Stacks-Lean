/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.HeatOperatorMeasure
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! # Uniqueness of `μ_{□u}` (Bamler III, Proposition 4.11)

Source: Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 4.11 (`Prop_weak_square`):
"there is a unique signed measure `μ_{□u}`". Uniqueness only uses the defining duality, so it
holds for every metric family and every `u`, without the Ricci flow equation.

* `ext_of_integral_spacetimeC2_eq`: `C²` test functions on `ℝ × M` determine a finite measure.
  The proof uses smooth Urysohn functions and outer regularity of finite measures on the
  metrizable space `ℝ × M`.
* `eq_and_eq_of_add_eq_add`: a Jordan pair of finite measures is determined by its difference.
* `IsHeatOperatorMeasure.unique`: two Jordan pairs for `μ_{□u}` on an open time set coincide.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Function TopologicalSpace
open RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [IsManifold I ∞ M] [T2Space M] in
private theorem secondCountable_M (I : ModelWithCorners ℝ E H) : SecondCountableTopology M := by
  have := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

omit [IsManifold I ∞ M] [T2Space M] in
private theorem borelSpace_prod (I : ModelWithCorners ℝ E H) : BorelSpace (ℝ × M) := by
  have := secondCountable_M (M := M) I
  infer_instance

/-- A finite measure on `ℝ × M` of a closed set is at most the integral of a `C²` function
that is `1` on it and `0` off a larger open set. Hence `C²` test functions order closed sets. -/
private theorem measure_le_of_integral_eq {μ ν : Measure (ℝ × M)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ φ : ℝ → M → ℝ, IsSpacetimeC2 (I := I) φ →
      ∫ z, φ z.1 z.2 ∂μ = ∫ z, φ z.1 z.2 ∂ν)
    {C : Set (ℝ × M)} (hC : IsClosed C) : μ C ≤ ν C := by
  have := borelSpace_prod (M := M) I
  have := secondCountable_M (M := M) I
  have := Manifold.metrizableSpace I M
  rw [Set.measure_eq_iInf_isOpen C ν]
  refine le_iInf fun U => le_iInf fun hCU => le_iInf fun hU => ?_
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (𝓘(ℝ, ℝ).prod I) (n := 2) hU.isClosed_compl hC (disjoint_compl_left_iff_subset.mpr hCU)
  have hfc : Continuous f := f.contMDiff.continuous
  have hint : ∀ ρ : Measure (ℝ × M), IsFiniteMeasure ρ → Integrable f ρ := fun ρ _ =>
    Integrable.of_bound hfc.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hf01 z).1], (hf01 z).2⟩)
  have hnn : ∀ ρ : Measure (ℝ × M), 0 ≤ᵐ[ρ] f := fun _ =>
    Eventually.of_forall fun z => (hf01 z).1
  have heq : ∫ z, f z ∂μ = ∫ z, f z ∂ν := h (fun t x => f (t, x)) f.contMDiff
  calc μ C = ∫⁻ _ in C, 1 ∂μ := (setLIntegral_one C).symm
    _ = ∫⁻ z in C, ENNReal.ofReal (f z) ∂μ :=
        setLIntegral_congr_fun hC.measurableSet fun z hz => by simp [hf1 hz]
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, ENNReal.ofReal (f z) ∂ν := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint μ inferInstance) (hnn μ),
          ← ofReal_integral_eq_lintegral_ofReal (hint ν inferInstance) (hnn ν), heq]
    _ ≤ ∫⁻ z, U.indicator 1 z ∂ν := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ U
        · simp [hz, (hf01 z).2]
        · simp [hz, hf0 (show z ∈ Uᶜ from hz)]
    _ = ν U := lintegral_indicator_one hU.measurableSet

/-- **`C²` test functions on spacetime determine a finite measure.** -/
theorem ext_of_integral_spacetimeC2_eq {μ ν : Measure (ℝ × M)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ φ : ℝ → M → ℝ, IsSpacetimeC2 (I := I) φ →
      ∫ z, φ z.1 z.2 ∂μ = ∫ z, φ z.1 z.2 ∂ν) : μ = ν := by
  have := borelSpace_prod (M := M) I
  have hC : ∀ s ∈ {s : Set (ℝ × M) | IsClosed s}, μ s = ν s := fun s hs =>
    le_antisymm (measure_le_of_integral_eq h hs)
      (measure_le_of_integral_eq (fun φ hφ => (h φ hφ).symm) hs)
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed hC (hC _ isClosed_univ)
  rw [← borel_eq_generateFrom_isClosed]
  exact BorelSpace.measurable_eq

/-- **A Jordan pair of finite measures is determined by its difference.** -/
theorem eq_and_eq_of_add_eq_add {α : Type*} [MeasurableSpace α] {μp μn νp νn : Measure α}
    [IsFiniteMeasure μp] [IsFiniteMeasure μn] [IsFiniteMeasure νp] [IsFiniteMeasure νn]
    (h : μp + νn = νp + μn) (hμ : μp ⟂ₘ μn) (hν : νp ⟂ₘ νn) : μp = νp ∧ μn = νn := by
  let j₁ : JordanDecomposition α := ⟨μp, μn, hμ⟩
  let j₂ : JordanDecomposition α := ⟨νp, νn, hν⟩
  have hj : j₁.toSignedMeasure = j₂.toSignedMeasure := by
    ext s hs
    have hs' : (μp + νn).real s = (νp + μn).real s := by rw [h]
    rw [measureReal_add_apply, measureReal_add_apply] at hs'
    simp only [JordanDecomposition.toSignedMeasure, j₁, j₂, sub_apply,
      Measure.toSignedMeasure_apply_measurable hs]
    linarith
  have h₁₂ := JordanDecomposition.toSignedMeasure_injective hj
  exact ⟨congrArg JordanDecomposition.posPart h₁₂, congrArg JordanDecomposition.negPart h₁₂⟩

variable [CompactSpace M]

/-- On one closed slab with ends in `J`, two Jordan pairs for `μ_{□u}` have the same
restrictions. -/
theorem IsHeatOperatorMeasure.restrict_slab_eq {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    {u : ℝ → M → ℝ} {μp μn νp νn : Measure (ℝ × M)} (hμ : IsHeatOperatorMeasure g J u μp μn)
    (hν : IsHeatOperatorMeasure g J u νp νn) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a ≤ b) :
    μp.restrict (slab (M := M) a b) = νp.restrict (slab (M := M) a b) ∧
      μn.restrict (slab (M := M) a b) = νn.restrict (slab (M := M) a b) := by
  have := borelSpace_prod (M := M) I
  set S := slab (M := M) a b with hSdef
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have : IsFiniteMeasure (μp.restrict S) :=
    isFiniteMeasure_restrict.2 (hμ.pos_slab_lt_top a ha b hb).ne
  have : IsFiniteMeasure (μn.restrict S) :=
    isFiniteMeasure_restrict.2 (hμ.neg_slab_lt_top a ha b hb).ne
  have : IsFiniteMeasure (νp.restrict S) :=
    isFiniteMeasure_restrict.2 (hν.pos_slab_lt_top a ha b hb).ne
  have : IsFiniteMeasure (νn.restrict S) :=
    isFiniteMeasure_restrict.2 (hν.neg_slab_lt_top a ha b hb).ne
  have hint : ∀ φ : ℝ → M → ℝ, IsSpacetimeC2 (I := I) φ → ∀ ρ : Measure (ℝ × M),
      IsFiniteMeasure (ρ.restrict S) → Integrable (fun z : ℝ × M => φ z.1 z.2) (ρ.restrict S) := by
    intro φ hφ ρ _
    have hc : Continuous (uncurry φ) := hφ.continuous
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable C (ae_restrict_of_forall_mem hSm hC)
  have key : μp.restrict S + νn.restrict S = νp.restrict S + μn.restrict S := by
    refine ext_of_integral_spacetimeC2_eq (I := I) fun φ hφ => ?_
    rw [integral_add_measure (hint φ hφ μp inferInstance) (hint φ hφ νn inferInstance),
      integral_add_measure (hint φ hφ νp inferInstance) (hint φ hφ μn inferInstance)]
    have h₁ := hμ.duality a ha b hb hab φ hφ
    have h₂ := hν.duality a ha b hb hab φ hφ
    linarith
  exact eq_and_eq_of_add_eq_add key
    ((hμ.mutuallySingular.restrict S).symm.restrict S).symm
    ((hν.mutuallySingular.restrict S).symm.restrict S).symm

open Classical in
/-- The slab with rational ends `p`, when `[p.1, p.2]` is a nonempty interval inside `J`. -/
private def slabCover (J : Set ℝ) (p : ℚ × ℚ) : Set (ℝ × M) :=
  if (p.1 : ℝ) ≤ p.2 ∧ Icc (p.1 : ℝ) p.2 ⊆ J then slab (M := M) p.1 p.2 else ∅

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [CompactSpace M] in
private theorem iUnion_slabCover {J : Set ℝ} (hJ : IsOpen J) :
    ⋃ p : ℚ × ℚ, slabCover (M := M) J p = J ×ˢ (univ : Set M) := by
  ext ⟨t, x⟩
  simp only [mem_prod, mem_univ, and_true, mem_iUnion]
  constructor
  · rintro ⟨p, hp⟩
    unfold slabCover at hp
    split_ifs at hp with h
    · exact h.2 hp.1
    · exact absurd hp (notMem_empty _)
  · intro ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ t ht
    obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show t - ε < t by linarith)
    obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show t < t + ε by linarith)
    have hsub : Icc (q₁ : ℝ) q₂ ⊆ J := fun s hs => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2])
    have hle : (q₁ : ℝ) ≤ q₂ := by linarith
    refine ⟨(q₁, q₂), ?_⟩
    simp only [slabCover, hle, hsub, and_self, ↓reduceIte]
    exact ⟨⟨by linarith, by linarith⟩, mem_univ x⟩

/-- **Uniqueness in Bamler III, Proposition 4.11.** On an open time set, the Jordan pair of
`μ_{□u}` is unique. -/
theorem IsHeatOperatorMeasure.unique {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hJ : IsOpen J) {u : ℝ → M → ℝ} {μp μn νp νn : Measure (ℝ × M)}
    (hμ : IsHeatOperatorMeasure g J u μp μn) (hν : IsHeatOperatorMeasure g J u νp νn) :
    μp = νp ∧ μn = νn := by
  have glue : ∀ ρ σ : Measure (ℝ × M), ρ (J ×ˢ (univ : Set M))ᶜ = 0 →
      σ (J ×ˢ (univ : Set M))ᶜ = 0 →
      (∀ a ∈ J, ∀ b ∈ J, a ≤ b →
        ρ.restrict (slab (M := M) a b) = σ.restrict (slab (M := M) a b)) → ρ = σ := by
    intro ρ σ hρ hσ hρσ
    have hρ' := Measure.restrict_eq_self_of_ae_mem (s := J ×ˢ (univ : Set M)) (mem_ae_iff.2 hρ)
    have hσ' := Measure.restrict_eq_self_of_ae_mem (s := J ×ˢ (univ : Set M)) (mem_ae_iff.2 hσ)
    rw [← hρ', ← hσ', ← iUnion_slabCover (M := M) hJ]
    refine Measure.restrict_iUnion_congr.2 fun p => ?_
    unfold slabCover
    split_ifs with h
    · exact hρσ _ (h.2 ⟨le_rfl, h.1⟩) _ (h.2 ⟨h.1, le_rfl⟩) h.1
    · simp
  exact ⟨glue _ _ hμ.pos_compl hν.pos_compl fun a ha b hb hab =>
      (hμ.restrict_slab_eq hν ha hb hab).1,
    glue _ _ hμ.neg_compl hν.neg_compl fun a ha b hb hab => (hμ.restrict_slab_eq hν ha hb hab).2⟩

/-- Once a Jordan pair for `μ_{□u}` exists, the chosen `heatOperatorMeasure` is that pair. -/
theorem IsHeatOperatorMeasure.heatOperatorMeasure_eq {g : ℝ → SmoothRiemannianMetric I M}
    {J : Set ℝ} (hJ : IsOpen J) {u : ℝ → M → ℝ} {μp μn : Measure (ℝ × M)}
    (hμ : IsHeatOperatorMeasure g J u μp μn) : heatOperatorMeasure g J u = (μp, μn) := by
  obtain ⟨h₁, h₂⟩ := (isHeatOperatorMeasure_heatOperatorMeasure hμ).unique hJ hμ
  exact Prod.ext h₁ h₂

end RicciFlow.Bamler.Weak
