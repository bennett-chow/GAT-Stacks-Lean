/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenter
import RicciFlow.Bamler.Structure.CodimTwoConeRadialAtAgeProof

/-! # Transfer of the slice metrics through the centre-of-mass reparametrizations

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21); Hamilton 1995, §4.

`limitRowGlueCenterSliceMetric` proves `LimitRowGlueCenterSliceMetricStatement E`. Fix a chart
time `s` and a compact `K` of slice coordinates over `W_α`. Choose an open `O ⊇ K` with compact
closure `K̄` in the slice coordinates over `W_α`, and a `δ`-thickening `S₂` of `K̄` still there.
For large `k`:

* `Θ^α_k` maps the slice points of `K̄` into the image of `c'.source` under the chart
  (`reparam_tendsto` and compactness), so the slice read `θ_k` of `Θ^α_k` is honest there:
  `c(c'⁻¹(θ_k z), s) = Θ^α_k(c(c'⁻¹ z, s))`, and `ψ_k ∘ c'⁻¹ = (ψ^α_k ∘ c'⁻¹) ∘ θ_k` on `O`
  (`reparam_eq`);
* `θ_k` is smooth on `O`, `δ`-close to the identity and has `‖Dθ_k‖ ≤ 2` (`reparam_slice`);
* `ψ^α_k ∘ c'⁻¹` is smooth on `S₂` (`eventually_slice_smooth` of the atlas).

By the chain rule the coordinate metric of `ψ_k` at `(z, v, w)` is that of `ψ^α_k` at
`(θ_k z, Dθ_k v, Dθ_k w) = 4 · B_k(z, v, w)` (bilinearity, `B_k` with `v, w` scaled by `1/4`,
so `B_k` maps `O × B₂ × B₂` into `S₂ × B₁ × B₁`), and `B_k → (z, v/4, w/4)` in `C^∞`. The
convergence of the coordinate metrics of `ψ^α_k` on `S₂ × B₁ × B₁` (`slice_metric` of the
atlas) composes (`MapCInfConvergenceOnCompacts.comp`, after dropping a finite prefix).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The slice read of a reparametrization where it is honest -/

section ChartRead

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Where `Θ` maps a chart slice point to a chart slice point over `c'.source`, the slice read
of `Θ` is the chart coordinate of that point. -/
theorem lrgcRead_eq_of_eq (Θ : F.SpaceTime → F.SpaceTime) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {s : ℝ}
    (hs : s ∈ c.times) {z : EuclideanSpace ℝ (Fin c.dim)} {y : c.Carrier}
    (h : Θ (c.toSpaceTime (c'.symm z, ⟨s, hs⟩)) = c.toSpaceTime (y, ⟨s, hs⟩)) :
    lrgcRead Θ c c' (s, z) = c' y := by
  simp only [lrgcRead, hs, ↓reduceDIte, h, lrgcChartInv_toSpaceTime]

end ChartRead

/-! ## The chain rule for coordinate metrics -/

section ChainRule

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Chain rule for the coordinate metric**: if `ψ ∘ c⁻¹ = (ψ' ∘ c⁻¹) ∘ θ` near `z`, the
coordinate metric of `ψ` at `(z, v, w)` is that of `ψ'` at `(θ z, Dθ v, Dθ w)`. -/
theorem rowSliceMetricCoord_eq_comp (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ ψ' : N → M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin d)} (v w : EuclideanSpace ℝ (Fin d))
    (hid : ∀ᶠ z' in 𝓝 z, ψ (c.symm z') = ψ' (c.symm (θ z')))
    (hψ' : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (ψ' ∘ c.symm) (θ z))
    (hθ : DifferentiableAt ℝ θ z) :
    rowSliceMetricCoord g ψ c (z, v, w) =
      rowSliceMetricCoord g ψ' c (θ z, fderiv ℝ θ z v, fderiv ℝ θ z w) := by
  have heq : (ψ ∘ c.symm) =ᶠ[𝓝 z] (ψ' ∘ c.symm) ∘ θ := hid
  have hmf : mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) z =
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ' ∘ c.symm) (θ z)).comp (fderiv ℝ θ z) := by
    rw [heq.mfderiv_eq, mfderiv_comp z hψ' (mdifferentiableAt_iff_differentiableAt.mpr hθ),
      mfderiv_eq_fderiv]
    rfl
  change g.inner (ψ (c.symm z)) (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) z v)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) z w) =
    g.inner (ψ' (c.symm (θ z))) (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ' ∘ c.symm) (θ z) (fderiv ℝ θ z v))
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ' ∘ c.symm) (θ z) (fderiv ℝ θ z w))
  rw [hmf, hid.self_of_nhds]
  rfl

end ChainRule

/-! ## Composition after a finite prefix -/

/-- **`C^∞` convergence of composites** when both sequences are smooth (and the inner one maps
into the domain of the outer one) only after a finite prefix. -/
theorem mapCInf_comp_of_eventually {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [ProperSpace F] {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {B : ℕ → E → F} {Binf : E → F} {A : ℕ → F → G} {Ainf : F → G}
    (hB : MapCInfConvergenceOnCompacts U B Binf) (hA : MapCInfConvergenceOnCompacts V A Ainf)
    (hBc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (B k) U ∧ MapsTo (B k) U V)
    (hBinfc : ContDiffOn ℝ ∞ Binf U) (hAc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) V)
    (hAinfc : ContDiffOn ℝ ∞ Ainf V) (hmap : MapsTo Binf U V) :
    MapCInfConvergenceOnCompacts U (fun k x => A k (B k x)) (fun x => Ainf (Binf x)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hBc.and hAc)
  have hB' := (mapCInfConvergenceOnCompacts_shift_iff U B Binf N).mpr hB
  have hA' := (mapCInfConvergenceOnCompacts_shift_iff V A Ainf N).mpr hA
  have h := hB'.comp hU hV hA' (fun k => (hN (k + N) (by omega)).1.1) hBinfc
    (fun k => (hN (k + N) (by omega)).2) hAinfc hmap (fun k => (hN (k + N) (by omega)).1.2)
  exact (mapCInfConvergenceOnCompacts_shift_iff U (fun k x => A k (B k x))
    (fun x => Ainf (Binf x)) N).mp h

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Transfer of the slice metrics** (`LimitRowGlueCenterSliceMetricStatement E`). See the
module docstring. -/
theorem limitRowGlueCenterSliceMetric : LimitRowGlueCenterSliceMetricStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D α c s hs c' hc' K hKt hK hKS p
  -- the slice points and the slice coordinates over `W_α`
  set x : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun z => c.toSpaceTime (c'.symm z, ⟨s, hs⟩) with hxdef
  have hxc : ContinuousOn x c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  set S : Set (EuclideanSpace ℝ (Fin c.dim)) := c'.target ∩ x ⁻¹' A.dom α with hSdef
  have hSo : IsOpen S := hxc.isOpen_inter_preimage c'.open_target (A.dom_open α)
  have hKS' : K ⊆ S := fun z hz => ⟨hKt hz, hKS z hz⟩
  obtain ⟨O, hO, hKO, hOS, hOc⟩ := exists_open_between_and_isCompact_closure hK hSo hKS'
  obtain ⟨δ, hδ, hδS⟩ := hOc.exists_cthickening_subset_open hSo hOS
  have hS2S : thickening δ (closure O) ⊆ S := (thickening_subset_cthickening δ _).trans hδS
  have hKcS2 : closure O ⊆ thickening δ (closure O) := self_subset_thickening hδ _
  have hLc : IsCompact (x '' cthickening δ (closure O)) :=
    hOc.cthickening.image_of_continuousOn (hxc.mono fun z hz => (hδS hz).1)
  have hLW : x '' cthickening δ (closure O) ⊆ A.dom α := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hδS hz).2
  have hXc : IsCompact (x '' closure O) :=
    hOc.image_of_continuousOn (hxc.mono fun z hz => (hOS hz).1)
  have hXW : x '' closure O ⊆ A.dom α := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hOS hz).2
  -- the slice reads of the reparametrizations
  set θ : ℕ → EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim) :=
    fun k w => lrgcRead (D.reparam α k) c c' (s, w) with hθdef
  have hθconv : MapCInfConvergenceOnCompacts S θ (fun w => w) :=
    D.reparam_slice α c s hs c' hc'
  have hθsm : ∀ᶠ k in atTop, ∀ z ∈ closure O, ContDiffAt ℝ ∞ (θ k) z :=
    D.reparam_slice_smooth α c s hs c' hc' (closure O) hOc (fun z hz => (hOS hz).1)
      fun z hz => (hOS hz).2
  have hθ01 : ∀ᶠ k in atTop, ∀ z ∈ closure O,
      ‖θ k z - z‖ ≤ δ / 2 ∧ ‖fderiv ℝ (fun y => θ k y - y) z‖ ≤ 1 := by
    obtain ⟨k0, hk0⟩ := hθconv (closure O) hOc hOS 1 (min (δ / 2) 1)
      (lt_min (by positivity) one_pos)
    filter_upwards [eventually_ge_atTop k0] with k hk z hz
    have h0 := hk0 k hk 0 (Nat.zero_le _) z hz
    have h1 := hk0 k hk 1 le_rfl z hz
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    rw [mapDerivNorm, norm_iteratedFDeriv_one] at h1
    exact ⟨h0.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
  have hθd : ∀ᶠ k in atTop, ∀ z ∈ closure O,
      ‖θ k z - z‖ ≤ δ / 2 ∧ ‖fderiv ℝ (θ k) z‖ ≤ 2 := by
    filter_upwards [hθsm, hθ01] with k hk1 hk2 z hz
    obtain ⟨h0, h1⟩ := hk2 z hz
    have hdiff : DifferentiableAt ℝ (θ k) z := (hk1 z hz).differentiableAt (by simp)
    have hsub : fderiv ℝ (fun y => θ k y - y) z =
        fderiv ℝ (θ k) z - ContinuousLinearMap.id ℝ _ := by
      rw [fderiv_fun_sub hdiff differentiableAt_fun_id, fderiv_fun_id]
    refine ⟨h0, ?_⟩
    calc ‖fderiv ℝ (θ k) z‖
        = ‖fderiv ℝ (fun y => θ k y - y) z + ContinuousLinearMap.id ℝ _‖ := by
          rw [hsub, sub_add_cancel]
      _ ≤ 1 + 1 := (norm_add_le _ _).trans (add_le_add h1 ContinuousLinearMap.norm_id_le)
      _ = 2 := by norm_num
  -- honesty of the slice reads: `Θ^α_k` keeps the slice points over `c'.source`
  set N0 : Set R.flow.SpaceTime := c.toSpaceTime '' (c'.source ×ˢ univ) with hN0def
  have hN0o : IsOpen N0 :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (c'.open_source.prod isOpen_univ)
  have hloc : ∀ y ∈ x '' closure O, ∃ N' ∈ 𝓝 y, ∀ᶠ k in atTop, ∀ y' ∈ N',
      D.reparam α k y' ∈ N0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact D.reparam_tendsto α (x z) (hXW ⟨z, hz, rfl⟩) N0
      (hN0o.mem_nhds ⟨(c'.symm z, ⟨s, hs⟩), ⟨c'.map_target (hOS hz).1, trivial⟩, rfl⟩)
  choose! N' hN' hkN using hloc
  obtain ⟨t, htX, hcov⟩ := hXc.elim_nhds_subcover N' hN'
  have hhon : ∀ᶠ k in atTop, ∀ y ∈ x '' closure O, D.reparam α k y ∈ N0 := by
    filter_upwards [(eventually_all_finset t).2 fun y hy => hkN y (htX y hy)] with k hk y hy
    obtain ⟨y0, hy0, hyy⟩ := mem_iUnion₂.1 (hcov hy)
    exact hk y0 hy0 y hyy
  obtain ⟨K', -, -, hK'⟩ := D.reparam_eq α _ hXc hXW
  have hid : ∀ᶠ k in atTop, ∀ z ∈ closure O, D.map k (x z) = A.map α k (x (θ k z)) := by
    filter_upwards [hK', hhon] with k hk1 hk2 z hz
    obtain ⟨⟨y, t'⟩, ⟨hy, -⟩, hyt⟩ := hk2 (x z) ⟨z, hz, rfl⟩
    have ht : t' = ⟨s, hs⟩ := by
      apply Subtype.ext
      have h1 := congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hyt
      simp only [RegularChart.toSpaceTime_time] at h1
      rw [h1, D.reparam_time]
      rfl
    subst ht
    have hθz : θ k z = c' y := lrgcRead_eq_of_eq _ c c' hs hyt.symm
    have hxθ : x (θ k z) = D.reparam α k (x z) := by
      rw [hθz]
      simp only [hxdef, c'.left_inv hy]
      exact hyt
    rw [(hk1 (x z) ⟨z, hz, rfl⟩).2, hxθ]
  -- smoothness of the local maps on the thickening
  have hψα : ∀ᶠ k in atTop, ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      ((fun y => A.map α k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm)
      (thickening δ (closure O)) := by
    filter_upwards [A.eventually_slice_smooth α _ hLc hLW] with k hk
    refine (hk c s hs).comp ((contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc')).mono fun z hz => (hS2S hz).1) ?_
    intro z hz
    exact ⟨z, thickening_subset_cthickening δ _ hz, rfl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hθsm.and (hθd.and (hψα.and hid)))
  -- the composite after dropping the first `N` terms
  have hlam0 : (0 : ℝ) < 4 := by norm_num
  set U0 : Set (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
    EuclideanSpace ℝ (Fin c.dim)) :=
    O ×ˢ (ball (0 : EuclideanSpace ℝ (Fin c.dim)) 2 ×ˢ ball 0 2) with hU0def
  have hU0 : IsOpen U0 := hO.prod (isOpen_ball.prod isOpen_ball)
  set V0 : Set (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
    EuclideanSpace ℝ (Fin c.dim)) :=
    thickening δ (closure O) ×ˢ (ball (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ ball 0 1)
    with hV0def
  have hV0 : IsOpen V0 := isOpen_thickening.prod (isOpen_ball.prod isOpen_ball)
  set Φ : EuclideanSpace ℝ (Fin c.dim) ×
      (EuclideanSpace ℝ (Fin c.dim) →L[ℝ] EuclideanSpace ℝ (Fin c.dim)) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) →
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) :=
    fun q => (q.1, (4 : ℝ)⁻¹ • q.2.1 q.2.2.1, (4 : ℝ)⁻¹ • q.2.1 q.2.2.2) with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := by
    refine contDiff_fst.prodMk (ContDiff.prodMk ?_ ?_)
    · exact (contDiff_fst.comp contDiff_snd).clm_apply
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)) |>.const_smul _
    · exact (contDiff_fst.comp contDiff_snd).clm_apply
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) |>.const_smul _
  have hθs : ∀ k, ContDiffOn ℝ ∞ (θ (k + N)) O := fun k z hz =>
    ((hN (k + N) (by omega)).1 z (subset_closure hz)).contDiffWithinAt
  have hθ' : MapCInfConvergenceOnCompacts O (fun k => θ (k + N)) (fun w => w) :=
    (mapCInfConvergenceOnCompacts_shift_iff O θ _ N).mpr fun L hL hLO =>
      hθconv L hL (hLO.trans (subset_closure.trans hOS))
  have hid' : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin c.dim) => w) O := contDiffOn_id
  have hfst : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => q.1) U0 := contDiffOn_fst
  have hmfst : MapsTo (fun q : EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => q.1) U0 O :=
    fun q hq => hq.1
  have hDs : ∀ k, ContDiffOn ℝ ∞ (fun w => fderiv ℝ (θ (k + N)) w) O := fun k =>
    (hθs k).fderiv_of_isOpen hO (by simp)
  have hDinf : ContDiffOn ℝ ∞
      (fun w => fderiv ℝ (fun w : EuclideanSpace ℝ (Fin c.dim) => w) w) O :=
    hid'.fderiv_of_isOpen hO (by simp)
  have h1 := hθ'.precomp hU0 hO hfst hmfst hθs hid'
  have h2 := (hθ'.fderivOn hO hθs hid').precomp hU0 hO hfst hmfst hDs hDinf
  have h3 : MapCInfConvergenceOnCompacts U0
      (fun (_ : ℕ) (q : EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) => q.2) (fun q => q.2) :=
    mapCInfConvergence_const _
  have hPc : ∀ k, ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) =>
        (θ (k + N) q.1, fderiv ℝ (θ (k + N)) q.1, q.2)) U0 := fun k =>
    ((hθs k).comp hfst hmfst).prodMk (((hDs k).comp hfst hmfst).prodMk contDiffOn_snd)
  have hPinfc : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) =>
        (q.1, fderiv ℝ (fun w : EuclideanSpace ℝ (Fin c.dim) => w) q.1, q.2)) U0 :=
    (hid'.comp hfst hmfst).prodMk ((hDinf.comp hfst hmfst).prodMk contDiffOn_snd)
  have hP := mapCInfConvergence_prodMk hU0 h1
    (mapCInfConvergence_prodMk hU0 h2 h3 (fun k => (hDs k).comp hfst hmfst)
      (hDinf.comp hfst hmfst) (fun _ => contDiffOn_snd) contDiffOn_snd)
    (fun k => (hθs k).comp hfst hmfst) (hid'.comp hfst hmfst)
    (fun k => ((hDs k).comp hfst hmfst).prodMk contDiffOn_snd)
    ((hDinf.comp hfst hmfst).prodMk contDiffOn_snd)
  have hBc : ∀ k, ContDiffOn ℝ ∞ (fun q => Φ (θ (k + N) q.1, fderiv ℝ (θ (k + N)) q.1, q.2))
      U0 := fun k => hΦ.comp_contDiffOn (hPc k)
  have hBinfc : ContDiffOn ℝ ∞
      (fun q => Φ (q.1, fderiv ℝ (fun w : EuclideanSpace ℝ (Fin c.dim) => w) q.1, q.2)) U0 :=
    hΦ.comp_contDiffOn hPinfc
  have hB := hP.comp_of_finiteDimensional hU0 isOpen_univ (mapCInfConvergence_const Φ) hPc
    hPinfc (fun _ => hΦ.contDiffOn) hΦ.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  -- the coordinate metrics of the local maps
  have hGconv : MapCInfConvergenceOnCompacts V0
      (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
        (fun y => A.map α k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c') := by
    intro Q hQ hQV p'
    have hQ1 : IsCompact (Prod.fst '' Q) := hQ.image continuous_fst
    have hQ1t : Prod.fst '' Q ⊆ c'.target := by
      rintro _ ⟨q, hq, rfl⟩
      exact (hS2S (hQV hq).1).1
    refine (A.slice_metric α c s hs c' hc' _ hQ1t hQ1 (fun z hz => ?_) p').mono_set ?_
    · obtain ⟨q, hq, rfl⟩ := hz
      exact (hS2S (hQV hq).1).2
    · intro q hq
      exact ⟨⟨q, hq, rfl⟩, ball_subset_closedBall (hQV hq).2.1,
        ball_subset_closedBall (hQV hq).2.2⟩
  have hGconv' := (mapCInfConvergenceOnCompacts_shift_iff V0 _ _ N).mpr hGconv
  have hGc : ∀ k, ContDiffOn ℝ ∞
      (rowSliceMetricCoord ((Z (φ (κ (k + N)))).S.base.metric ((Z (φ (κ (k + N)))).T + s))
        (fun y => A.map α (k + N) (c.toSpaceTime (y, ⟨s, hs⟩))) c') V0 := fun k =>
    (rowSliceMetricCoord_contDiffOn _ _ c' isOpen_thickening
      (hN (k + N) (by omega)).2.2.1).mono (prod_mono subset_rfl (subset_univ _))
  have hGinfc : ContDiffOn ℝ ∞ (sliceMetricCoord (c.metric s) c') V0 :=
    (sliceMetricCoord_contDiffOn (c.metric s) hc').mono
      (prod_mono (fun z hz => (hS2S hz).1) (subset_univ _))
  have hsmall : ∀ L : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] EuclideanSpace ℝ (Fin c.dim),
      ‖L‖ ≤ 2 → ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin c.dim)) 2,
        (4 : ℝ)⁻¹ • L v ∈ ball (0 : EuclideanSpace ℝ (Fin c.dim)) 1 := by
    intro L hL v hv
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam0, inv_mul_lt_iff₀ hlam0]
    calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ 2 * ‖v‖ := by gcongr
      _ < 2 * 2 := by gcongr
      _ = 4 * 1 := by norm_num
  have hBmap : ∀ k, MapsTo
      (fun q => Φ (θ (k + N) q.1, fderiv ℝ (θ (k + N)) q.1, q.2)) U0 V0 := by
    rintro k ⟨z, v, w⟩ ⟨hz, hv, hw⟩
    obtain ⟨h0, hD⟩ := (hN (k + N) (by omega)).2.1 z (subset_closure hz)
    refine ⟨?_, hsmall _ hD v hv, hsmall _ hD w hw⟩
    rw [mem_thickening_iff]
    exact ⟨z, subset_closure hz, by rw [dist_eq_norm]; linarith⟩
  have hDid : ∀ z : EuclideanSpace ℝ (Fin c.dim),
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin c.dim) => w) z = ContinuousLinearMap.id ℝ _ :=
    fun z => fderiv_fun_id
  have hBinfmap : MapsTo
      (fun q => Φ (q.1, fderiv ℝ (fun w : EuclideanSpace ℝ (Fin c.dim) => w) q.1, q.2))
      U0 V0 := by
    rintro ⟨z, v, w⟩ ⟨hz, hv, hw⟩
    have hD : ‖fderiv ℝ (fun w : EuclideanSpace ℝ (Fin c.dim) => w) z‖ ≤ 2 := by
      rw [hDid]
      exact ContinuousLinearMap.norm_id_le.trans (by norm_num)
    exact ⟨hKcS2 (subset_closure hz), hsmall _ hD v hv, hsmall _ hD w hw⟩
  have hGB := hB.comp_of_finiteDimensional hU0 hV0 hGconv' hBc hBinfc hGc hGinfc hBinfmap hBmap
  have h4 := mapCInfConvergenceOnCompacts_const_mul hU0 hGB
    (Eventually.of_forall fun k => (hGc k).comp (hBc k) (hBmap k))
    (hGinfc.comp hBinfc hBinfmap) (4 * 4)
  have h5 : MapCInfConvergenceOnCompacts U0
      (fun k => rowSliceMetricCoord
        ((Z (φ (κ (k + N)))).S.base.metric ((Z (φ (κ (k + N)))).T + s))
        (fun y => D.map (k + N) (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c') := by
    refine h4.congr_eventually hU0 (Eventually.of_forall fun k => ?_) ?_
    · rintro ⟨z, v, w⟩ ⟨hz, hv, hw⟩
      obtain ⟨hsm, -, hψ, hidk⟩ := hN (k + N) (by omega)
      have hzθ : θ (k + N) z ∈ thickening δ (closure O) := (hBmap k ⟨hz, hv, hw⟩).1
      have hidz : ∀ᶠ z' in 𝓝 z, D.map (k + N) (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)) =
          A.map α (k + N) (c.toSpaceTime (c'.symm (θ (k + N) z'), ⟨s, hs⟩)) := by
        filter_upwards [hO.mem_nhds hz] with z' hz'
        exact hidk z' (subset_closure hz')
      have hce := rowSliceMetricCoord_eq_comp
        ((Z (φ (κ (k + N)))).S.base.metric ((Z (φ (κ (k + N)))).T + s))
        (fun y => D.map (k + N) (c.toSpaceTime (y, ⟨s, hs⟩)))
        (fun y => A.map α (k + N) (c.toSpaceTime (y, ⟨s, hs⟩))) c' (θ (k + N)) v w hidz
        (((hψ _ hzθ).contMDiffAt (isOpen_thickening.mem_nhds hzθ)).mdifferentiableAt
          (by simp))
        ((hsm z (subset_closure hz)).differentiableAt (by simp))
      have hsc := rowSliceMetricCoord_smul_smul
        ((Z (φ (κ (k + N)))).S.base.metric ((Z (φ (κ (k + N)))).T + s))
        (fun y => A.map α (k + N) (c.toSpaceTime (y, ⟨s, hs⟩))) c' (θ (k + N) z)
        ((4 : ℝ)⁻¹ • fderiv ℝ (θ (k + N)) z v) ((4 : ℝ)⁻¹ • fderiv ℝ (θ (k + N)) z w) 4
      rw [smul_inv_smul₀ hlam0.ne', smul_inv_smul₀ hlam0.ne'] at hsc
      rw [hce, hsc]
    · rintro ⟨z, v, w⟩ -
      have hsc := sliceMetricCoord_smul_smul (c.metric s) c' z ((4 : ℝ)⁻¹ • v)
        ((4 : ℝ)⁻¹ • w) 4
      rw [smul_inv_smul₀ hlam0.ne', smul_inv_smul₀ hlam0.ne'] at hsc
      simp only [hΦdef, hDid, ContinuousLinearMap.id_apply]
      exact hsc
  have h6 := (mapCInfConvergenceOnCompacts_shift_iff U0
    (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
      (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) c') _ N).mp h5
  exact h6 _ (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    (prod_mono hKO (prod_mono (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num)))) p

/-- **Centre-of-mass gluing over the construction and four transfers**: the slice-metric
transfer is `limitRowGlueCenterSliceMetric`. -/
theorem limitRowGlueLocalGlued_of_center (hcen : LimitRowGlueCenterStatement.{u} E)
    (hjm : LimitRowGlueCenterJointMetricStatement.{u} E)
    (htv : LimitRowGlueCenterTimeVectorStatement.{u} E)
    (hden : LimitRowGlueCenterDensityStatement.{u} E)
    (hker : LimitRowGlueCenterKernelStatement.{u} E) :
    LimitRowGlueLocalGluedStatement.{u} E :=
  limitRowGlueLocalGlued_of_children hcen limitRowGlueCenterSliceMetric hjm htv hden hker

end RicciFlow.Bamler.Structure
