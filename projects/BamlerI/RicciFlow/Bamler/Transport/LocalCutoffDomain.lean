/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.Neighborhoods
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoffContinuous
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Actual heat cutoffs on their original ordinary parabolic domain

The half-radius construction leaves a genuine spatial support margin inside
Bamler's ordinary neighborhood. Its time faces are closed, exactly as in the
source definition. The same ambient cutoff therefore restricts to an actual
compactly supported continuous map without vanishing on those time faces.
Joint lower barriers, viscosity, moving support and plateau data are retained.
This is an actual-Ricci theorem; it does not alter the unresolved super-Ricci
scope of the printed source lemma.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff CompactlySupported

namespace RicciFlow.Bamler.Transport

/-- The outer coefficient for the original-domain construction is continuous.
It is exactly the existing normalized coefficient at half the input radius. -/
theorem continuous_localCutoffDomainOuterRadius :
    Continuous (fun p : ℝ × ℝ => localHeatCutoffNormalizedOuterRadius (p.1 / 2) p.2) :=
  continuous_localHeatCutoffNormalizedOuterRadius.comp
    ((continuous_fst.div_const 2).prodMk continuous_snd)

/-- The same half-radius core and plateau coefficient varies continuously on
positive input radii, including at zero curvature. -/
theorem continuousOn_localCutoffDomainCoreRadius (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => localHeatCutoffNormalizedCoreRadius n (p.1 / 2) p.2)
      (Ioi 0 ×ˢ univ) :=
  (continuousOn_localHeatCutoffNormalizedCoreRadius n).comp
    ((continuous_fst.div_const 2).prodMk continuous_snd).continuousOn
    (by
      intro p hp
      change 0 < p.1 / 2 ∧ p.2 ∈ (univ : Set ℝ)
      exact ⟨half_pos hp.1, mem_univ _⟩)

/-- Universal strict small constants for the original-domain cutoff. -/
theorem localCutoffDomain_radii (n : ℕ) {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) :
    0 < localHeatCutoffNormalizedCoreRadius n (α / 2) K ∧
      localHeatCutoffNormalizedCoreRadius n (α / 2) K ≤
        localHeatCutoffNormalizedOuterRadius (α / 2) K ∧
      localHeatCutoffNormalizedOuterRadius (α / 2) K < 1 :=
  localHeatCutoffNormalized_radii n (half_pos hα) hK

private theorem hasCompactSupport_restrict_of_compact_subset
    {X : Type*} [TopologicalSpace X] [T2Space X] {P K : Set X} {f : X → ℝ}
    (hK : IsCompact K) (hKP : K ⊆ P) (hf : Function.support f ⊆ K) :
    HasCompactSupport (fun x : P => f x.val) := by
  have hind : _root_.Topology.IsInducing (Subtype.val : P → X) :=
    _root_.Topology.IsEmbedding.subtypeVal.isInducing
  apply HasCompactSupport.of_support_subset_isCompact (hind.isCompact_preimage' hK ?_)
  · intro x hx
    exact hf hx
  · intro x hx
    exact ⟨⟨x, hKP hx⟩, rfl⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- An actual compactly supported continuous cutoff on the source's ordinary
parabolic neighborhood, retaining the SAME ambient cutoff's barrier, viscosity,
moving support and plateau properties on both closed time faces. The numerical
curvature parameter need not be assumed nonnegative: the actual norm bound at
the center produces that fact. -/
theorem exists_local_heat_cutoff_on_ordinaryNeighborhood
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hslab : Icc (t₀ - r ^ 2) t₀ ⊆ D.carrier)
    (hreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀)
    (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r) →
        Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K / r ^ 2) :
    let P := ordinaryNeighborhood S.base.metric
      (⟨O, ⟨t₀, sub_le_self t₀ (sq_nonneg r), le_rfl⟩⟩ :
        SlabPoint M (t₀ - r ^ 2) t₀) (α * r) (r ^ 2) 0;
    let c₀ := localHeatCutoffNormalizedOuterRadius (α / 2) K;
    let c₁ := localHeatCutoffNormalizedCoreRadius (Module.finrank ℝ E) (α / 2) K;
    0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 ∧
      ∃ u : ℝ → M → ℝ, ∃ f : C_c(P, ℝ),
        (∀ p : P, f p = u p.val.2.val p.val.1) ∧
        IsBarrierHeatSubsolutionOn S.base.metric u (t₀ - r ^ 2) t₀ ∧
        ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc (t₀ - r ^ 2) t₀ ×ˢ univ) ∧
        (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, u s y ∈ Icc 0 1) ∧
        IsViscosityHeatSubsolutionOn S.base.metric u (t₀ - r ^ 2) t₀ ∧
        IsCompact (tsupport (fun p : SlabPoint M (t₀ - r ^ 2) t₀ => u p.2.val p.1)) ∧
        tsupport (fun p : SlabPoint M (t₀ - r ^ 2) t₀ => u p.2.val p.1) ⊆ P ∧
        ∀ s ∈ Icc (t₀ - r ^ 2) t₀,
          IsCompact (tsupport (u s)) ∧
          tsupport (u s) ⊆
            {y | riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₀ * r)} ∧
          {y | riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₀ * r)} ⊆
            {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal ((α / 2) * r)} ∧
          ∀ y, riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₁ * r) →
            c₁ ≤ u s y := by
  let P := ordinaryNeighborhood S.base.metric
    (⟨O, ⟨t₀, sub_le_self t₀ (sq_nonneg r), le_rfl⟩⟩ :
      SlabPoint M (t₀ - r ^ 2) t₀) (α * r) (r ^ 2) 0
  have hcenter : riemannianEDistOf (S.base.metric t₀) O O < ENNReal.ofReal (α * r) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos hα hr)
  have hK : 0 ≤ K := by
    have h := (Real.sqrt_nonneg _).trans
      (hRic t₀ ⟨sub_le_self t₀ (sq_nonneg r), le_rfl⟩ O hcenter)
    have h' := (le_div_iff₀ (sq_pos_of_pos hr)).mp h
    simpa only [zero_mul] using h'
  obtain ⟨hc₁, hcle, hc₀⟩ := localCutoffDomain_radii (Module.finrank ℝ E) hα hK
  refine ⟨hc₁, hcle, hc₀, ?_⟩
  have hhalf : (α / 2) * r < α * r := mul_lt_mul_of_pos_right (half_lt_self hα) hr
  have hball : {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal ((α / 2) * r)} ⊆
      {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r)} :=
    fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal hhalf.le)
  obtain ⟨u, hbar, hu, hbounds, hvisc, hprops⟩ :=
    exists_local_heat_cutoff_normalized_with_barrier S hS hr (half_pos hα) hK
      hslab hreg hg O (fun s hs y hy => hRic s hs y (hball hy))
  let U : SlabPoint M (t₀ - r ^ 2) t₀ → ℝ := fun p => u p.2.val p.1
  let C : Set (SlabPoint M (t₀ - r ^ 2) t₀) :=
    {p | riemannianEDistOf (S.base.metric t₀) O p.1 ≤ ENNReal.ofReal ((α / 2) * r)}
  have hCclosed : IsClosed C :=
    isClosed_le ((continuous_riemannianEDistOf (S.base.metric t₀) O).comp continuous_fst)
      continuous_const
  have hCcompact : IsCompact C := hCclosed.isCompact
  have hCP : C ⊆ P := by
    intro p hp
    refine ⟨p.2.property.1, ?_, ?_⟩
    · simpa only [add_zero] using p.2.property.2
    · exact (ENNReal.toReal_le_of_le_ofReal (mul_pos (half_pos hα) hr).le hp).trans_lt hhalf
  have hsupport : Function.support U ⊆ C := by
    intro p hp
    have hsp : p.1 ∈ tsupport (u p.2.val) := subset_tsupport _ hp
    have hb : riemannianEDistOf (S.base.metric t₀) O p.1 <
        ENNReal.ofReal ((α / 2) * r) :=
      (hprops p.2.val p.2.property).2.2.1 ((hprops p.2.val p.2.property).2.1 hsp)
    exact hb.le
  have htsupport : tsupport U ⊆ C := closure_minimal hsupport hCclosed
  have hU : Continuous U := hu.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    (fun p => ⟨p.2.property, mem_univ _⟩)
  let f : C_c(P, ℝ) :=
    { toFun := fun p => U p.val
      continuous_toFun := hU.comp continuous_subtype_val
      hasCompactSupport' := hasCompactSupport_restrict_of_compact_subset hCcompact hCP hsupport }
  exact ⟨u, f, fun _ => rfl, hbar, hu, hbounds, hvisc,
    hCcompact.of_isClosed_subset (isClosed_tsupport U) htsupport, htsupport.trans hCP, hprops⟩

end RicciFlow.Bamler.Transport
