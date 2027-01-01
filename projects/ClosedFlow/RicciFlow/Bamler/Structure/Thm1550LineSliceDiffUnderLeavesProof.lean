/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceDiffUnderChildren
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import RicciFlow.Bamler.Structure.CurvatureDecayGenSweep2

/-! # Theorem 15.50 (v): the two generic DiffUnder leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. The two generic children of `Thm1550LineSliceDiffUnderChildren.lean`:

* `regularSliceVolumeDensity` (PROVED): `RegularSliceVolumeDensityStatement`. The slice `𝒳_s` is
  separable, so countably many open chart pieces `φ_s(U)` (with `U` relatively compact in `M'`)
  cover `ℛ_s` (Lindelöf); their disjointed pieces `D_k` carry the chart volumes `φ_{k,s *} dg'_s`,
  and `μ = Σ_k (φ_{k,s *} dg'_s)⌊D_k`. On each `D_k`,
  `ν_{z;s} = K(z; ·) φ_{k,s *} dg'_s` (`comap_kernel_eq_withDensity_regularPartHeatKernel`). A
  compact `Kset ⊆ ℛ_s` meets finitely many `D_k` (finite subcover by the open chart images),
  each of finite volume. No chart compatibility is used.
* `thm1550LineKernelDerivLocalBound_of_point`: `Thm1550LineKernelDerivLocalBoundStatement` over
  the pointwise child `Thm1550LineKernelDerivPointBoundStatement` (compactness of `Kset`).
* `thm1550Completeness_of_greenLeaves_pointBound`: Theorem 15.50 (v) over the Green leaves
  (SliceGreenZero, SlicePairingContinuous) and the pointwise child alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (b-i-1) The volume of the regular slice -/

/-- **`RegularSliceVolumeDensityStatement`, proved.** The measure
`μ = Σ_k (φ_{k,s *} dg'_{k,s})⌊D_k` over a countable disjointed family of relatively compact chart
pieces `D_k` covering `ℛ_s`. -/
theorem regularSliceVolumeDensity : RegularSliceVolumeDensityStatement.{u} := by
  classical
  intro I F hI hIl _hcompat s
  have hacc : IsLeftAccumulationTime I (s : ℝ) := isLeftAccumulationTime_of_leftOpen hI hIl s.2
  -- a relatively compact chart piece through every regular point of the slice
  have hch : ∀ y : regularSlice F s, ∃ (φ : F.RegularChart) (hs : (s : ℝ) ∈ φ.openTimes)
      (U : Set φ.Carrier), IsOpen U ∧
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) U < ⊤ ∧
      (y : F.Slice s) ∈ φ.slice ⟨s, hs.1⟩ '' U := by
    rintro ⟨y, φ, hφ, ⟨p, σ⟩, hpσ⟩
    have hσ : (σ : ℝ) = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hpσ
    have hsφ : (s : ℝ) ∈ φ.times := hσ ▸ σ.2
    obtain ⟨-, hpy⟩ := φ.eq_slice_of_toSpaceTime_eq (p := (p, σ)) (t := ⟨s, hsφ⟩) hpσ
    let _ : MeasurableSpace φ.Carrier := borel _
    have : LocallyCompactSpace φ.Carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
    have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 φ.dim) (M := φ.Carrier)
      (φ.metric s)
    obtain ⟨Kc, hKc, hKcn⟩ := exists_compact_mem_nhds p
    refine ⟨φ, ⟨hsφ, hφ⟩, interior Kc, isOpen_interior,
      (measure_mono interior_subset).trans_lt hKc.measure_lt_top,
      p, mem_interior_iff_mem_nhds.2 hKcn, hpy⟩
  choose φ hs U hUo hUfin hyU using hch
  let V : regularSlice F s → Set (F.Slice s) := fun y => (φ y).slice ⟨s, (hs y).1⟩ '' U y
  have hVo : ∀ y, IsOpen (V y) := fun y =>
    ((φ y).isOpenEmbedding_slice_of_leftAccumulation ⟨s, (hs y).1⟩ hacc).isOpenMap _ (hUo y)
  have hVS : ∀ y, V y ⊆ regularSlice F s := by
    rintro y _ ⟨p, -, rfl⟩
    exact ⟨φ y, (hs y).2, ⟨(p, ⟨s, (hs y).1⟩), rfl⟩⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  rcases (regularSlice F s).eq_empty_or_nonempty with hSe | hSne
  · refine ⟨0, fun _ _ _ _ => by simp, fun t hst z => ?_⟩
    simp [hSe]
  have hcovT : ∀ y ∈ regularSlice F s, ∃ i ∈ T, y ∈ V i := by
    intro y hy
    have h : y ∈ ⋃ i ∈ T, V i := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩
    obtain ⟨i, hiT, hi⟩ := mem_iUnion₂.1 h
    exact ⟨i, hiT, hi⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hSne
    obtain ⟨i, hiT, -⟩ := hcovT y hy
    exact ⟨i, hiT⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  let A : ℕ → Set (F.Slice s) := fun k => V (f k)
  have hAo : ∀ k, IsOpen (A k) := fun k => hVo (f k)
  have hSA : regularSlice F s = ⋃ k, A k := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun k => hVS (f k))
    obtain ⟨i, hiT, hi⟩ := hcovT y hy
    rw [hf] at hiT
    obtain ⟨k, rfl⟩ := hiT
    exact mem_iUnion.2 ⟨k, hi⟩
  let D : ℕ → Set (F.Slice s) := disjointed A
  have hDm : ∀ k, MeasurableSet (D k) :=
    MeasurableSet.disjointed fun k => (hAo k).measurableSet
  have hSD : regularSlice F s = ⋃ k, D k := hSA.trans iUnion_disjointed.symm
  let e : ∀ k, (φ (f k)).Carrier → F.Slice s := fun k => (φ (f k)).slice ⟨s, (hs (f k)).1⟩
  have hemb := fun k =>
    (φ (f k)).measurableEmbedding_slice_of_leftAccumulation ⟨s, (hs (f k)).1⟩ hacc
  let vol : ∀ k, Measure[borel _] (φ (f k)).Carrier := fun k =>
    riemannianVolumeMeasure (𝓡 (φ (f k)).dim) (φ (f k)).Carrier ((φ (f k)).metric s)
  let ν : ℕ → Measure (F.Slice s) := fun k =>
    (@Measure.map _ _ (borel _) _ (e k) (vol k)).restrict (D k)
  refine ⟨Measure.sum ν, ?_, ?_⟩
  · -- finiteness on compact subsets of `ℛ_s`
    intro Kset hK hKR hKt
    let W : ℕ → Set F.SpaceTime := fun k => (φ (f k)).toSpaceTime '' (U (f k) ×ˢ univ)
    have hWo : ∀ k, IsOpen (W k) := fun k =>
      (φ (f k)).isOpenEmbedding_toSpaceTime.isOpenMap _ ((hUo (f k)).prod isOpen_univ)
    have hKW : Kset ⊆ ⋃ k, W k := by
      rintro ⟨τ, y⟩ hx
      obtain rfl : τ = s := hKt _ hx
      have hy : y ∈ regularSlice F τ := hKR hx
      rw [hSA] at hy
      obtain ⟨k, p, hpU, hpy⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨k, (p, ⟨τ, (hs (f k)).1⟩), ⟨hpU, mem_univ _⟩, by rw [← hpy]; rfl⟩
    obtain ⟨t₀, ht₀⟩ := hK.elim_finite_subcover W hWo hKW
    let N := t₀.sup id
    let B : Set (F.Slice s) := ⋃ k ∈ Finset.range (N + 1), A k
    have hBm : MeasurableSet B :=
      Finset.measurableSet_biUnion _ fun k _ => (hAo k).measurableSet
    have hsub : {y | (⟨s, y⟩ : F.SpaceTime) ∈ Kset} ⊆ B := by
      intro y hy
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (ht₀ hy)
      obtain ⟨⟨p, σ⟩, ⟨hpU, -⟩, hpy⟩ := hyk
      have h2 := (φ (f k)).eq_slice_of_toSpaceTime_eq (t := ⟨s, (hs (f k)).1⟩) hpy
      refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le
        (Finset.le_sup (f := id) hk)), ?_⟩
      exact ⟨p, hpU, h2.2⟩
    have hzero : ∀ k ∉ Finset.range (N + 1), ν k B = 0 := by
      intro k hk
      change (@Measure.map _ _ (borel _) _ (e k) (vol k)).restrict (D k) B = 0
      rw [Measure.restrict_apply hBm]
      have hBD : B ∩ D k = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro y ⟨hyB, hyD⟩
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hyB
        have hik : i < k := by
          rw [Finset.mem_range] at hi hk
          omega
        have hyD' : y ∈ disjointed A k := hyD
        rw [disjointed_eq_inter_compl] at hyD'
        exact mem_iInter₂.1 hyD'.2 i hik hyi
      rw [hBD, measure_empty]
    have hterm : ∀ k, ν k B ≤ vol k (U (f k)) := by
      intro k
      change (@Measure.map _ _ (borel _) _ (e k) (vol k)).restrict (D k) B ≤ _
      calc (@Measure.map _ _ (borel _) _ (e k) (vol k)).restrict (D k) B
          ≤ (@Measure.map _ _ (borel _) _ (e k) (vol k)).restrict (D k) univ :=
            measure_mono (subset_univ B)
        _ = @Measure.map _ _ (borel _) _ (e k) (vol k) (D k) := Measure.restrict_apply_univ _
        _ ≤ @Measure.map _ _ (borel _) _ (e k) (vol k) (A k) :=
            measure_mono (disjointed_subset A k)
        _ = vol k (e k ⁻¹' A k) := (hemb k).map_apply _ _
        _ = vol k (U (f k)) := by
            rw [((φ (f k)).injective_slice _).preimage_image]
    calc Measure.sum ν {y | (⟨s, y⟩ : F.SpaceTime) ∈ Kset} ≤ Measure.sum ν B := measure_mono hsub
      _ = ∑' k, ν k B := Measure.sum_apply _ hBm
      _ = ∑ k ∈ Finset.range (N + 1), ν k B := tsum_eq_sum hzero
      _ ≤ ∑ k ∈ Finset.range (N + 1), vol k (U (f k)) := Finset.sum_le_sum fun k _ => hterm k
      _ < ⊤ := ENNReal.sum_lt_top.2 fun k _ => hUfin (f k)
  · -- the density identity, piece by piece
    intro t hst z
    rw [hSD, Measure.restrict_iUnion (disjoint_disjointed A) hDm, withDensity_sum]
    congr 1
    funext k
    change _ = ((@Measure.map _ _ (borel _) _ (e k) (vol k)).restrict (D k)).withDensity _
    rw [← restrict_withDensity (hDm k)]
    have hDr : D k ⊆ range (e k) := (disjointed_subset A k).trans (image_subset_range _ _)
    rw [← Measure.restrict_restrict_of_subset hDr, ← (hemb k).map_comap]
    congr 1
    let _ : MeasurableSpace (φ (f k)).Carrier := borel _
    have e1 : Measure.comap (e k) (F.kernel s t hst.le z) = (vol k).withDensity
        fun p => ENNReal.ofReal (F.regularPartHeatKernel ⟨t, z⟩ ⟨s, e k p⟩) :=
      comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl (φ (f k)) ⟨t, z⟩ (hs (f k)) hst
    rw [e1]
    ext A' hA'
    rw [(hemb k).map_apply, withDensity_apply _ ((hemb k).measurable hA'),
      withDensity_apply _ hA', Measure.restrict_map (hemb k).measurable hA',
      (hemb k).lintegral_map]

/-! ## (b-i-2) The local bound of the line derivative, over a pointwise child -/

/-- **Child (b-i-2-P): the line derivative of the kernel is bounded near one regular point.**
Same data as `Thm1550LineKernelDerivLocalBoundStatement`; for one point `x₀ ∈ ℛ_u` (instead of a
compact `Kset ⊆ ℛ_u`) there are a space-time neighbourhood `W` of `x₀` and a constant `C` with
`|∂_s K(x_{s'}; y)| ≤ C` for `s'` near `s ∈ (α, β)` and `y ∈ W` at time `u`.

TeX: proof of Theorem 15.50 (v), lines 5398–5430 (differentiation under the integral sign).

*Why true.* Take a regular chart `c₀` with `u ∈ openTimes c₀` through `x₀ = c₀(p₀, u)`; its
slice at `u` lies in `ℛ_{(a,0)}`. By `Elc1550KernelLineDeriv` at `y = c₀(p, u)`,
`∂_s K(x_{s'}; y) = -⟨∇K(x_{s'}; c₀(·, u)), ∇y∞_l⟩_{g_u}(p)` and `|∇y∞_l| = 1`
(`Thm1550Gram`, `j = l`), so `|∂_s K| ≤ |∇K(x_{s'}; c₀(·, u))|_{g_u}(p)` (Cauchy–Schwarz). Near
`x_s = (t, γ s) ∈ ℛ_t` take a regular chart `ψ` with `t ∈ openTimes ψ`; `γ` is continuous, so
`x_{s'} = ψ(q(s'), t)` with `q` continuous near `s`. `K` is jointly smooth on chart products
(`contMDiffOn_regularPartHeatKernel_chartProd`, `t < T ∈ I`), so
`(s', p) ↦ |∇K(ψ(q(s'), t); c₀(·, u))|(p)` is continuous, hence bounded on
`[s - ε, s + ε] × B̄(p₀, r)`; `W = c₀(B(p₀, r) × J)` for an open time interval `J ∋ u`.

*Size.* 200–300 lines (joint continuity of the chart gradient of a jointly smooth function is the
main generic step). -/
def Thm1550LineKernelDerivPointBoundStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (a : ℝ) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ), Thm1550Gram F a yinf →
    ∀ (t : I) (l : Fin k) (α β : ℝ) (γ : ℝ → F.Slice t), (∃ T ∈ I, (t : ℝ) < T) →
      (t : ℝ) < 0 → (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : F.SpaceTime) ∈ F.regularPart) →
      ContinuousOn γ (Icc α β) → Elc1550KernelLineDeriv F a yinf t l α β γ →
      ∀ (u : ℝ) (hu : u ∈ I), a < u → u < t →
      ∀ x₀ : F.SpaceTime, x₀ ∈ F.regularPart → (x₀.time : ℝ) = u → ∀ s ∈ Ioo α β,
        ∃ W ∈ 𝓝 x₀, ∃ C : ℝ, ∀ᶠ s' in 𝓝 s,
          ∀ y : F.Slice ⟨u, hu⟩, (⟨⟨u, hu⟩, y⟩ : F.SpaceTime) ∈ W →
            |deriv (fun s'' => F.regularPartHeatKernel ⟨t, γ s''⟩ ⟨⟨u, hu⟩, y⟩) s'| ≤ C

/-- **`Thm1550LineKernelDerivLocalBoundStatement` over the pointwise child**: cover the compact
`Kset` by finitely many of the neighbourhoods of (b-i-2-P), take the sum of the constants and the
intersection of the finitely many `𝓝 s`-events. -/
theorem thm1550LineKernelDerivLocalBound_of_point
    (h : Thm1550LineKernelDerivPointBoundStatement.{u}) :
    Thm1550LineKernelDerivLocalBoundStatement.{u} := by
  classical
  intro I F hI hIl a k yinf hG t l α β γ hT ht0 hreg hγ hD u hu hau hut Kset hK hKR hKt s hs
  have hloc : ∀ x ∈ Kset, ∃ W ∈ 𝓝 x, ∃ C : ℝ, ∀ᶠ s' in 𝓝 s,
      ∀ y : F.Slice ⟨u, hu⟩, (⟨⟨u, hu⟩, y⟩ : F.SpaceTime) ∈ W →
        |deriv (fun s'' => F.regularPartHeatKernel ⟨t, γ s''⟩ ⟨⟨u, hu⟩, y⟩) s'| ≤ C :=
    fun x hx => h F hI hIl a yinf hG t l α β γ hT ht0 hreg hγ hD u hu hau hut x (hKR hx)
      (hKt x hx) s hs
  choose! W hW C hC using hloc
  obtain ⟨fs, hfsK, hcov⟩ := hK.elim_nhds_subcover W hW
  refine ⟨∑ x ∈ fs, |C x|, ?_⟩
  have hev := (Filter.eventually_all_finset fs).2 fun x hx => hC x (hfsK x hx)
  filter_upwards [hev] with s' hs' y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  calc |deriv (fun s'' => F.regularPartHeatKernel ⟨t, γ s''⟩ ⟨⟨u, hu⟩, y⟩) s'| ≤ C x :=
        hs' x hx y hyx
    _ ≤ |C x| := le_abs_self _
    _ ≤ ∑ x ∈ fs, |C x| :=
        Finset.single_le_sum (f := fun x => |C x|) (fun _ _ => abs_nonneg _) hx

/-! ## Theorem 15.50 (v) over the remaining leaves -/

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`) over the two Green leaves and (b-i-2-P)**:
leaf 6 is `regularSliceVolumeDensity`, leaf 7 is `thm1550LineKernelDerivLocalBound_of_point`. -/
theorem thm1550Completeness_of_greenLeaves_pointBound {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ k : ℕ}
    (hkp : Thm1550LineKernelDerivPointBoundStatement.{u})
    (hgz : Thm1550SliceGreenZeroStatement.{u})
    (hpc : Thm1550SlicePairingContinuousStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_greenLeaves regularSliceVolumeDensity
    (thm1550LineKernelDerivLocalBound_of_point hkp) hgz hpc

end RicciFlow.Bamler.Structure
