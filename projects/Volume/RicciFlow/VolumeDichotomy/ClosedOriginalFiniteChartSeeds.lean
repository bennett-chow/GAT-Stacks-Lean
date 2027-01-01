/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFiniteChartWeights
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice

/-! # Decomposition of a compact ambient test on the prescribed earlier slice -/

noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every compact smooth test on the selected regular slice is the pointwise sum
of zero extensions of finitely many compact smooth tests in the original charts.
The identity holds on the whole earlier slice, including overlapping chart images. -/
theorem original_compact_seed_is_sum_of_prescribed_chart_seeds (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (τ : (P.originalOpenPairs none).times) (n : ℕ) :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K τ n
    let e (x : V) := SliceManifold.toSlice (F := F) τ.2 x.val
    ∀ [SigmaCompactSpace V] (f : V → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      ∃ (J : Type u) (_ : Fintype J) (idx : J → ι)
        (ht : ∀ j, τ.val ∈ interior (K (idx j)).lim.times)
        (g : ∀ j, (K (idx j)).lim.Carrier → ℝ),
        (∀ j, Nonempty (K (idx j)).lim.Carrier ∧
          ContMDiff (𝓡 (K (idx j)).lim.dim) 𝓘(ℝ) ∞ (g j) ∧ HasCompactSupport (g j)) ∧
        ∀ z, (∑ j, ((K (idx j)).lim.slice ⟨τ,interior_subset (ht j)⟩).extend (g j) 0 z) =
          e.extend f 0 z := by
  classical
  intro F V e _ f smooth compact
  obtain ⟨U,J,hJ,idx,ht,dim,w,sub,total,weighted⟩ :=
    P.original_finite_compact_chart_weights σ K τ n (tsupport f) compact
  let : Fintype J := Fintype.ofFinite J
  let time (j : J) : τ.val ∈ (K (idx j)).lim.openTimes :=
    ⟨interior_subset (ht j), mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (ht j))⟩
  let φ j := (K (idx j)).lim
  let m (j : J) := (φ j).toSliceManifold (time j) (dim j)
  let a (j : J) (x : (φ j).Carrier) : V := ⟨m j x,mem_iUnion.mpr ⟨idx j,
    mem_iUnion.mpr ⟨ht j,mem_iUnion.mpr ⟨dim j,x,rfl⟩⟩⟩⟩
  let b (j : J) := (φ j).slice ⟨τ,interior_subset (ht j)⟩
  let g (j : J) (x : (φ j).Carrier) := w j (a j x) * f (a j x)
  have emb (j : J) : Injective (m j) := (φ j).injective_toSliceManifold _ _
  have eb : Injective e := (SliceManifold.injective_toSlice τ.2).comp Subtype.val_injective
  have ident (j : J) (x : (φ j).Carrier) : e (a j x) = b j x := rfl
  have inside (j : J) : support (w j) ⊆ range (a j) := by
    intro x hx
    obtain ⟨A,_,core⟩ := (weighted j).2.2.2.2
    have mem : x.val ∈ m j '' A := core.symm ▸ ⟨x,subset_tsupport _ hx,rfl⟩
    obtain ⟨y,_,hit⟩ := mem
    exact ⟨y,Subtype.ext hit⟩
  refine ⟨J,inferInstance,idx,ht,g,?_,?_⟩
  · intro j
    obtain ⟨ne,sw,_,_,A,cA,core⟩ := weighted j
    have sa : IsLocalDiffeomorph (𝓡 (φ j).dim) (𝓡 n) ∞ (a j) := by
      intro x
      have hc : Continuous (a j) := ((φ j).continuous_toSliceManifold (time j) (dim j)).subtype_mk _
      have hv := isLocalDiffeomorph_subtype_val (I := 𝓡 n) V
      exact isLocalDiffeomorphAt_of_comp_right hc.continuousAt (hv (a j x))
        ((φ j).isLocalDiffeomorph_toSliceManifold (time j) (dim j) x)
    refine ⟨ne,(sw.mul smooth).comp sa.contMDiff,cA.of_isClosed_subset isClosed_closure ?_⟩
    apply closure_minimal _ cA.isClosed
    intro x hx
    have nz : w j (a j x) ≠ 0 := left_ne_zero_of_mul hx
    have mem : m j x ∈ m j '' A := core.symm ▸ ⟨a j x,subset_tsupport _ nz,rfl⟩
    obtain ⟨y,hy,hit⟩ := mem
    exact emb j hit ▸ hy
  · intro z
    change (∑ j, (b j).extend (g j) 0 z) = e.extend f 0 z
    have binj (j : J) : Injective (b j) := (φ j).injective_slice _
    by_cases hz : z ∈ range e
    · obtain ⟨x,rfl⟩ := hz
      have term (j : J) : (b j).extend (g j) 0 (e x) = w j x * f x := by
        by_cases present : x ∈ range (a j)
        · obtain ⟨y,rfl⟩ := present
          rw [ident, (binj j).extend_apply]
        · have absent : e x ∉ range (b j) := by
            rintro ⟨y,hit⟩
            exact present ⟨y,eb ((ident j y).trans hit)⟩
          rw [extend_apply' _ (0 : F.Slice τ → ℝ) _ absent,Pi.zero_apply]
          rw [show w j x = 0 from not_not.mp (fun nz => present (inside j nz)),zero_mul]
      simp only [term,← Finset.sum_mul,eb.extend_apply]
      by_cases hf : f x = 0
      · simp only [hf,mul_zero]
      · have one := total x (sub (subset_tsupport f hf))
        rw [finsum_eq_sum_of_fintype] at one
        rw [one,one_mul]
    · have absent (j : J) : z ∉ range (b j) := by
        rintro ⟨x,hit⟩
        exact hz ⟨a j x,(ident j x).trans hit⟩
      simp only [extend_apply' _ (0 : F.Slice τ → ℝ) _ (absent _),
        extend_apply' _ (0 : F.Slice τ → ℝ) _ hz,Pi.zero_apply,Finset.sum_const_zero]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
