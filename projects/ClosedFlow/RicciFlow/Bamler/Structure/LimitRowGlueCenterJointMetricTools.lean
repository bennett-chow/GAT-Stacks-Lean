/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionJointCInf

/-! # Tools for the joint transfers through the centre-of-mass reparametrizations

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21); Hamilton 1995, §4.

* `mapCInf_comp_jointReparamJet` (generic, Euclidean): if `θ_k → snd` in `C^∞` on an open
  `O ⊆ ℝ × V`, `a_k → a` in `C^∞` on an open `W`, and `Φ` is smooth, then
  `a_k ∘ Φ ∘ J θ_k → a ∘ Φ ∘ J snd` on `{x | (x.1, x.2.1) ∈ O}`, where
  `J θ (σ, z, y) = ((σ, z), θ(σ, z), Dθ(σ, z), y)` is the first jet of `θ` with a passive
  variable `y` (`jointReparamJet`). Only eventual smoothness and mapping are needed.
* `fderiv_partial_snd_apply`: the spatial partial derivative through the full derivative.
* `lrgcjm_honest`: for centre-of-mass data, on a compact set of chart coordinates over `W_α`,
  for large `k`, `Ψ_k(σ, z) = Ψ^α_k(σ, θ_k(σ, z))` with `θ_k = lrgcRead Θ^α_k` (the joint read
  is honest; from `reparam_tendsto`, `reparam_time` and `reparam_eq`).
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

/-! ## Composition with the first jet of a reparametrization -/

section Jet

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The first jet `(σ, z, y) ↦ ((σ, z), θ(σ, z), Dθ(σ, z), y)` of a map `θ : ℝ × V → V`, with
a passive variable `y`. -/
def jointReparamJet (θ : ℝ × V → V) (x : ℝ × V × Y) :
    (ℝ × V) × V × ((ℝ × V) →L[ℝ] V) × Y :=
  ((x.1, x.2.1), θ (x.1, x.2.1), fderiv ℝ θ (x.1, x.2.1), x.2.2)

/-- The spatial partial derivative of `θ : ℝ × V → W` through its full derivative. -/
theorem fderiv_partial_snd_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} {q : ℝ × V} (hF : DifferentiableAt ℝ F q) (v : V) :
    fderiv ℝ (fun z => F (q.1, z)) q.2 v = fderiv ℝ F q (0, v) := by
  obtain ⟨σ, z⟩ := q
  have h : HasFDerivAt (fun z' => F (σ, z'))
      ((fderiv ℝ F (σ, z)).comp ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V))) z :=
    hF.hasFDerivAt.comp z ((hasFDerivAt_const σ z).prodMk (hasFDerivAt_id z))
  rw [h.fderiv]
  simp

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y]
  {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **`C^∞` convergence along the first jets of reparametrizations.** If `θ_k → snd` in `C^∞`
on an open `O ⊆ ℝ × V` and `a_k → a` in `C^∞` on an open `W`, with `θ_k` and `a_k` smooth and
`Φ ∘ J θ_k` mapping into `W` for large `k`, then `a_k ∘ Φ ∘ J θ_k → a ∘ Φ ∘ J snd` in `C^∞` on
`{x | (x.1, x.2.1) ∈ O}`. -/
theorem mapCInf_comp_jointReparamJet {O : Set (ℝ × V)} (hO : IsOpen O) {W : Set X}
    (hW : IsOpen W) {θ : ℕ → ℝ × V → V} (hθ : MapCInfConvergenceOnCompacts O θ Prod.snd)
    (hθc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) O)
    {Φ : (ℝ × V) × V × ((ℝ × V) →L[ℝ] V) × Y → X} (hΦ : ContDiff ℝ ∞ Φ)
    {a : ℕ → X → G} {ainf : X → G} (ha : MapCInfConvergenceOnCompacts W a ainf)
    (hac : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (a k) W) (hainf : ContDiffOn ℝ ∞ ainf W)
    (hmap : ∀ᶠ k in atTop, ∀ x : ℝ × V × Y, (x.1, x.2.1) ∈ O →
      Φ (jointReparamJet (θ k) x) ∈ W)
    (hmapinf : ∀ x : ℝ × V × Y, (x.1, x.2.1) ∈ O → Φ (jointReparamJet Prod.snd x) ∈ W) :
    MapCInfConvergenceOnCompacts {x : ℝ × V × Y | (x.1, x.2.1) ∈ O}
      (fun k x => a k (Φ (jointReparamJet (θ k) x)))
      (fun x => ainf (Φ (jointReparamJet Prod.snd x))) := by
  set U : Set (ℝ × V × Y) := {x | (x.1, x.2.1) ∈ O} with hUdef
  have hπ : ContDiff ℝ ∞ (fun x : ℝ × V × Y => (x.1, x.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hU : IsOpen U := hO.preimage hπ.continuous
  have hmU : MapsTo (fun x : ℝ × V × Y => (x.1, x.2.1)) U O := fun x hx => hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hθc.and (hac.and hmap))
  have hθs : ∀ k, ContDiffOn ℝ ∞ (θ (k + N)) O := fun k => (hN (k + N) (by omega)).1
  have hθ' : MapCInfConvergenceOnCompacts O (fun k => θ (k + N)) Prod.snd :=
    (mapCInfConvergenceOnCompacts_shift_iff O θ _ N).mpr hθ
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : ℝ × V → V) O := contDiffOn_snd
  have hD : ∀ k, ContDiffOn ℝ ∞ (fun q => fderiv ℝ (θ (k + N)) q) O := fun k =>
    (hθs k).fderiv_of_isOpen hO (by simp)
  have hDinf : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (Prod.snd : ℝ × V → V) q) O :=
    hsnd.fderiv_of_isOpen hO (by simp)
  have h1 : MapCInfConvergenceOnCompacts U (fun (_ : ℕ) (x : ℝ × V × Y) => (x.1, x.2.1))
      (fun x => (x.1, x.2.1)) := mapCInfConvergence_const _
  have h2 := hθ'.precomp hU hO hπ.contDiffOn hmU hθs hsnd
  have h3 := (hθ'.fderivOn hO hθs hsnd).precomp hU hO hπ.contDiffOn hmU hD hDinf
  have h4 : MapCInfConvergenceOnCompacts U (fun (_ : ℕ) (x : ℝ × V × Y) => x.2.2)
      (fun x => x.2.2) := mapCInfConvergence_const _
  have c1 : ContDiffOn ℝ ∞ (fun x : ℝ × V × Y => (x.1, x.2.1)) U := hπ.contDiffOn
  have c2 : ∀ k, ContDiffOn ℝ ∞ (fun x : ℝ × V × Y => θ (k + N) (x.1, x.2.1)) U := fun k =>
    (hθs k).comp hπ.contDiffOn hmU
  have c2i : ContDiffOn ℝ ∞ (fun x : ℝ × V × Y => Prod.snd (x.1, x.2.1)) U :=
    hsnd.comp hπ.contDiffOn hmU
  have c3 : ∀ k, ContDiffOn ℝ ∞
      (fun x : ℝ × V × Y => fderiv ℝ (θ (k + N)) (x.1, x.2.1)) U := fun k =>
    (hD k).comp hπ.contDiffOn hmU
  have c3i : ContDiffOn ℝ ∞
      (fun x : ℝ × V × Y => fderiv ℝ (Prod.snd : ℝ × V → V) (x.1, x.2.1)) U :=
    hDinf.comp hπ.contDiffOn hmU
  have c4 : ContDiffOn ℝ ∞ (fun x : ℝ × V × Y => x.2.2) U :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hJ : MapCInfConvergenceOnCompacts U (fun k => jointReparamJet (θ (k + N)))
      (jointReparamJet Prod.snd) :=
    mapCInfConvergence_prodMk hU h1
      (mapCInfConvergence_prodMk hU h2 (mapCInfConvergence_prodMk hU h3 h4 c3 c3i
        (fun _ => c4) c4) c2 c2i (fun k => (c3 k).prodMk c4) (c3i.prodMk c4))
      (fun _ => c1) c1 (fun k => (c2 k).prodMk ((c3 k).prodMk c4))
      (c2i.prodMk (c3i.prodMk c4))
  have hJc : ∀ k, ContDiffOn ℝ ∞ (jointReparamJet (θ (k + N)) : ℝ × V × Y → _) U :=
    fun k => c1.prodMk ((c2 k).prodMk ((c3 k).prodMk c4))
  have hJi : ContDiffOn ℝ ∞ (jointReparamJet Prod.snd : ℝ × V × Y → _) U :=
    c1.prodMk (c2i.prodMk (c3i.prodMk c4))
  have hB := hJ.comp_of_finiteDimensional hU isOpen_univ (mapCInfConvergence_const Φ) hJc hJi
    (fun _ => hΦ.contDiffOn) hΦ.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  have hBc : ∀ k, ContDiffOn ℝ ∞ (fun x => Φ (jointReparamJet (θ (k + N)) x)) U := fun k =>
    hΦ.comp_contDiffOn (hJc k)
  have hBi : ContDiffOn ℝ ∞ (fun x => Φ (jointReparamJet Prod.snd x)) U :=
    hΦ.comp_contDiffOn hJi
  have ha' := (mapCInfConvergenceOnCompacts_shift_iff W a ainf N).mpr ha
  have hR := hB.comp_of_finiteDimensional hU hW ha' hBc hBi
    (fun k => (hN (k + N) (by omega)).2.1) hainf (fun x hx => hmapinf x hx)
    (fun k x hx => (hN (k + N) (by omega)).2.2 x hx)
  exact (mapCInfConvergenceOnCompacts_shift_iff U
    (fun k x => a k (Φ (jointReparamJet (θ k) x))) _ N).mp hR

end Jet

/-! ## Honest joint reads of the reparametrizations -/

section Atlas

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **Honest joint reads of the centre-of-mass reparametrizations.** On a compact set `K` of
chart coordinates over `W_α`, for large `k`, `Ψ_k(σ, z) = Ψ^α_k(σ, θ_k(σ, z))`, where `Ψ_k`,
`Ψ^α_k` are the space-time reads of `ψ_k`, `ψ^α_k` and `θ_k` is the joint read of `Θ^α_k`. -/
theorem lrgcjm_honest {A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ}
    (D : LimitRowGlueCenterData A) (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact K)
    (hKU : K ⊆ lrstChartRegion₀ c c' (A.dom α)) :
    ∀ᶠ k in atTop, ∀ q ∈ K, lrstRead (D.map k) (Z (φ (κ k))).p c c' q =
      lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q.1, lrgcRead (D.reparam α k) c c' q) := by
  rcases isEmpty_or_nonempty R.flow.SpaceTime with hE | ⟨⟨d⟩⟩
  · refine Eventually.of_forall fun k q hq => ?_
    obtain ⟨h1, -, -⟩ := hKU hq
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  set x : ℝ × EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    lrstRead (fun y : R.flow.SpaceTime => y) d c c' with hxdef
  have hXc : IsCompact (x '' K) := hK.image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
      ⟨interior_subset (hKU hq).1, (hKU hq).2.1⟩)
  have hXW : x '' K ⊆ A.dom α := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d _ q).1 (hKU hq)).2.2
  set N0 : Set R.flow.SpaceTime := c.toSpaceTime '' (c'.source ×ˢ univ) with hN0def
  have hN0o : IsOpen N0 :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (c'.open_source.prod isOpen_univ)
  have hloc : ∀ y ∈ x '' K, ∃ N' ∈ 𝓝 y, ∀ᶠ k in atTop, ∀ y' ∈ N',
      D.reparam α k y' ∈ N0 := by
    rintro _ ⟨q, hq, rfl⟩
    have hq1 : q.1 ∈ c.times := interior_subset (hKU hq).1
    refine D.reparam_tendsto α (x q) (hXW ⟨q, hq, rfl⟩) N0 (hN0o.mem_nhds ?_)
    rw [hxdef, lrstRead_id_of_mem c c' d hq1]
    exact ⟨(c'.symm q.2, ⟨q.1, hq1⟩), ⟨c'.map_target (hKU hq).2.1, trivial⟩, rfl⟩
  choose! N' hN' hkN using hloc
  obtain ⟨t, htX, hcov⟩ := hXc.elim_nhds_subcover N' hN'
  have hhon : ∀ᶠ k in atTop, ∀ y ∈ x '' K, D.reparam α k y ∈ N0 := by
    filter_upwards [(eventually_all_finset t).2 fun y hy => hkN y (htX y hy)] with k hk y hy
    obtain ⟨y0, hy0, hyy⟩ := mem_iUnion₂.1 (hcov hy)
    exact hk y0 hy0 y hyy
  obtain ⟨K', -, -, hK'⟩ := D.reparam_eq α _ hXc hXW
  filter_upwards [hK', hhon] with k hk1 hk2 q hq
  have hq1 : q.1 ∈ c.times := interior_subset (hKU hq).1
  have hxq : x q = c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩) := lrstRead_id_of_mem c c' d hq1
  obtain ⟨⟨y, t'⟩, ⟨hy, -⟩, hyt⟩ := hk2 (x q) ⟨q, hq, rfl⟩
  have ht : t' = ⟨q.1, hq1⟩ := by
    apply Subtype.ext
    have h1 := congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hyt
    simp only [RegularChart.toSpaceTime_time] at h1
    rw [h1, D.reparam_time, hxq, RegularChart.toSpaceTime_time]
  subst ht
  have hread : lrgcRead (D.reparam α k) c c' q = c' y :=
    lrgcRead_eq_of_eq _ c c' hq1 (z := q.2) (y := y) (by rw [← hxq]; exact hyt.symm)
  have e1 : lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q.1, c' y) =
      A.map α k (c.toSpaceTime (y, ⟨q.1, hq1⟩)) := by
    rw [lrstRead_of_mem _ _ c c' (q := (q.1, c' y)) hq1]
    simp only [c'.left_inv hy]
  have e2 : lrstRead (D.map k) (Z (φ (κ k))).p c c' q = D.map k (x q) := by
    rw [lrstRead_of_mem _ _ c c' hq1, hxq]
  rw [hread, e1, e2, hyt]
  exact (hk1 (x q) ⟨q, hq, rfl⟩).2

end Atlas

end RicciFlow.Bamler.Structure
