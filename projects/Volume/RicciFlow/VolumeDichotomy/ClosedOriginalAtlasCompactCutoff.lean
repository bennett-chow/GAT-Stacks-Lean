/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAtlasCompactPlateauCutoff
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceCutoff
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasCutoffSupportClosure
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison

/-! # Compact tests for the signed heat comparison on the prescribed original atlas

At each inner radius use a second physical cutoff at half that radius. Its
unit plateau contains every point where the first cutoff is nonzero. The
compact test therefore has arbitrarily small derivative in the signed direction
throughout the part of the slice used in the flux integral.
-/
noncomputable section
open Set Function Filter DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Topology TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The compact cutoff has small derivative in every tangent direction wherever
the physical radius cutoff is nonzero. Both refer to the same original atlas. -/
theorem original_compact_cutoff_with_small_derivative
    (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full conc (σ ∘ κ) = P.originalSelectedSmoothLocus full conc σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full conc σ,
      ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z)
    (τ : (P.originalOpenPairs none).times) (dim : Module.finrank ℝ E = 4) (r : ℝ) (hr : 0 < r) :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K τ 4
    let g := (SliceManifold.metric F τ 4).restrictOpen V
    ∀ χ : V → ℝ,
      (∀ j (p : (K j).lim.Carrier) (ht : (τ : ℝ) ∈ (K j).lim.times) (x : V),
        (K j).lim.toSpaceTime (p, ⟨τ, ht⟩) = (x.val : F.regularPart).val →
        P.originalAncientChartRadius σ (K j) τ p ≤ ENNReal.ofReal r → χ x = 0) →
      ∀ S : Set V, IsCompact S → ∀ T : ℝ, 0 < T → ∃ ψ : V → ℝ,
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ x ∈ Icc 0 1) ∧
        (∀ x ∈ S, ψ x = 1) ∧ ∀ x, χ x ≠ 0 → ∀ v : TangentSpace (𝓡 4) x,
          |mvfderiv (𝓡 4) ψ x v| ≤ (1 / T) * Real.sqrt (g.inner x v v) := by
  intro F V g χ zero S hS T hT
  let e (x : V) := SliceManifold.toSlice (F := F) τ.2 x.val
  have emb : IsEmbedding e := (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := F) τ.2 (by decide : 4 ≠ 0)).isEmbedding.comp
        V.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  have contract (x y : V) : edist (e x) (e y) ≤ riemannianEDistOf g x y :=
    (SliceManifold.edist_toSlice_le_riemannianEDistOf τ.2 x.val y.val).trans
      (riemannianEDistOf_le_restrictOpen _ V x y)
  let : SecondCountableTopology (SliceManifold F τ 4) := SliceManifold.secondCountableTopology
    ((P.original_strict_past_setting full conc).ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none)
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) V
  obtain ⟨R, chart, cut⟩ :=
    P.exists_original_smooth_cutoffs_on_ancient_atlas_slices full conc σ hσ K
  obtain ⟨β, sβ, unitβ, low, high, _⟩ := cut τ 4 (r / 2) (half_pos hr)
  have inside := P.original_atlas_contains_cutoff_support_closure full conc pole σ hσ stable K cover
    τ dim (half_pos hr) β (by
      intro j z ht x hx radius
      apply low
      have eqn := (SliceManifold.toSlice_eq_iff (F := F) τ.2 x.val _).mp hx.symm
      change R (x.val : F.regularPart).val ≤ _
      rw [eqn]
      exact (chart j z ⟨τ, ht⟩).trans_le radius)
  let C := 12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound
  have hC : 0 < C := mul_pos (by norm_num)
    (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).1
  obtain ⟨ψ, sψ, compact, unit, onS, slope⟩ :=
    closedAtlas_compact_cutoff_on_plateau e emb g contract β sβ (fun x => (unitβ x).2)
      inside S hS (C * T) (mul_pos hC hT)
  refine ⟨ψ, sψ, compact, unit, onS, ?_⟩
  intro x hx v
  obtain ⟨j, hj⟩ := mem_iUnion.mp x.property
  obtain ⟨ht, hj⟩ := mem_iUnion.mp hj
  obtain ⟨hn, z, hit⟩ := mem_iUnion.mp hj
  have same : (K j).lim.toSpaceTime (z, ⟨τ, interior_subset ht⟩) = (x.val : F.regularPart).val :=
    congrArg (fun y : SliceManifold F τ 4 => (y : F.regularPart).val) hit
  have pos := lt_of_not_ge fun lo => hx (zero j z (interior_subset ht) x same lo)
  have one : β x = 1 := by
    apply high
    change ENNReal.ofReal (2 * (r / 2)) ≤ R (x.val : F.regularPart).val
    rw [show 2 * (r / 2) = r by ring, ← same, chart]
    exact pos.le
  have along := slope x one v
  rwa [show C / (C * T) = 1 / T by field_simp] at along

/-- The small directional derivative required by the density-law consumer
is available for every compact subset of the original atlas slice. Its proof
uses closure of positive-radius points in that same selected smooth locus. -/
theorem original_compact_cutoff_with_small_signed_derivative
    (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full conc (σ ∘ κ) = P.originalSelectedSmoothLocus full conc σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full conc σ,
      ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z)
    (τ : (P.originalOpenPairs none).times) (dim : Module.finrank ℝ E = 4) (r : ℝ) (hr : 0 < r) :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K τ 4
    let g := (SliceManifold.metric F τ 4).restrictOpen V
    ∀ (χ b u : V → ℝ), (∀ x, χ x ∈ Icc 0 1) → (∀ x, b x ∈ Icc 0 1) →
      (∀ x, normGradSqFun g u x = 1) →
      (∀ j (p : (K j).lim.Carrier) (ht : (τ : ℝ) ∈ (K j).lim.times) (x : V),
        (K j).lim.toSpaceTime (p, ⟨τ, ht⟩) = (x.val : F.regularPart).val →
        P.originalAncientChartRadius σ (K j) τ p ≤ ENNReal.ofReal r → χ x = 0) →
      ∀ S : Set V, IsCompact S → ∀ T : ℝ, 0 < T → ∃ ψ : V → ℝ,
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ x ∈ Icc 0 1) ∧
        (∀ x ∈ S, ψ x = 1) ∧ ∀ x,
          |χ x * b x * g.inner x (gradientFun g u x) (gradientFun g ψ x)| ≤ 1 / T := by
  intro F V g χ b u unitχ unitb grad zero S hS T hT
  obtain ⟨ψ, sψ, compact, unit, onS, slope⟩ :=
    P.original_compact_cutoff_with_small_derivative full conc pole σ hσ stable K cover τ dim
      r hr χ zero S hS T hT
  refine ⟨ψ, sψ, compact, unit, onS, ?_⟩
  intro x
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul, abs_zero]
    exact one_div_nonneg.mpr hT.le
  have along := slope x hx (gradientFun g u x)
  have length : g.inner x (gradientFun g u x) (gradientFun g u x) = 1 := grad x
  rw [← inner_gradientFun, g.symm x (gradientFun g ψ x), length, Real.sqrt_one, mul_one] at along
  have cap : |χ x * b x| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (unitχ x).1 (unitb x).1)]
    exact (mul_le_of_le_one_right (unitχ x).1 (unitb x).2).trans (unitχ x).2
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) cap).trans
  exact along

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
