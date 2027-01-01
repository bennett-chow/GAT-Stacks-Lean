/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowHeatChartJetProof

/-! # Chart jet bounds for heat solutions on a window ending before the pole time (generic)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7129 ("standard local derivative
estimates").

`limitRowHeatChartJet` (`LimitRowHeatChartJetProof.lean`) asks the heat solutions to be smooth
and to solve the heat equation on `[Tₘ + w, Tₘ]`. `limitRowHeatChartJetWindow` is the same
estimate when they do so only on `[Tₘ + w, Tₘ + b₀]`, `b₀ ≤ 0`, with the `C⁰` bound asked only
on compacta of `ℛ*` with times in `(w, b₀)`, and the chart window `[a, b] ⊆ (w, b₀)`. The proof
is that of `limitRowHeatChartJet`; only the two steps reading the heat solution at row time
`Tₘ + s` change, as `lrhcgw_read_contDiffAt` and `lrhcgw_heatDrift` (copies of
`lrhcg_read_contDiffAt`, `lrhcg_heatDrift` with the end `Tₘ + b₀`), since `Tₘ + s` is interior
to `[Tₘ + w, Tₘ + b₀]`.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash transfer,
`NoncollapsedRFLimit*`, `prop161_frontier`, `Box210NullEvery`, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Window

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {w b₀ : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}

/-- The row time of a point of the window is interior to `[Tᵢ + w, Tᵢ + b₀]`. -/
theorem lrhcgw_rowTime_mem {T : ℝ} {a b : ℝ} (hwe : Icc a b ⊆ Ioo w b₀) {s : ℝ}
    (hs : s ∈ Ioo a b) : T + s ∈ Ioo (T + w) (T + b₀) := by
  have hσ := hwe (Ioo_subset_Icc_self hs)
  exact mem_Ioo.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The read of a smooth function in the moving chart is smooth** at a good chart point. -/
theorem lrhcgw_read_contDiffAt
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0) (hwe : Icc a b ⊆ Ioo w b₀)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w) (v : ℝ → (Z (φ i)).M → ℝ)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Icc ((Z (φ i)).T + w) ((Z (φ i)).T + b₀) ×ˢ univ))
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i) :
    ContDiffAt ℝ ∞ (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      v ((Z (φ i)).T + x'.2)
        (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2)))) x := by
  have hTs := lrhcgw_rowTime_mem (T := (Z (φ i)).T) hwe hx.2
  have hΦ := lrhcg_moving_contMDiffAt Dg c hab hsub hwin hch i hst hx hD
  have hu : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      ((Z (φ i)).T + x.2, Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))) :=
    hsm.contMDiffAt (prod_mem_nhds (Icc_mem_nhds hTs.1 hTs.2) univ_mem)
  have hτs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (Z (φ i)).T + x'.2) x :=
    (contDiff_const.add contDiff_snd).contMDiff.contMDiffAt
  exact contMDiffAt_iff_contDiffAt.1 (hu.comp x (hτs.prodMk hΦ))

/-- **The heat read solves the drift equation** (window `(w, 0)`; Lane A's
`centredChartCoordHeatDrift_of_children` for a general heat solution `v`). -/
theorem lrhcgw_heatDrift
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0) (hwe : Icc a b ⊆ Ioo w b₀)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w) (v : ℝ → (Z (φ i)).M → ℝ)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Icc ((Z (φ i)).T + w) ((Z (φ i)).T + b₀) ×ˢ univ))
    (hheat : ∀ s ∈ Icc ((Z (φ i)).T + w) ((Z (φ i)).T + b₀), ∀ q,
      HasDerivWithinAt (fun s => v s q) (sliceLaplacian (Z (φ i)).S.base.metric s (v s) q)
        (Icc ((Z (φ i)).T + w) ((Z (φ i)).T + b₀)) s)
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i)
    (hdet : (ccpMetric Z φ Dg.map c ch i x).det ≠ 0) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        v ((Z (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
        (0, 1) =
      ∑ k, ∑ l, ccpA Z φ Dg.map c ch i k l x *
        iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          v ((Z (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
          ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] +
      ∑ k, ccpB Z φ Dg.map c ch i k x *
        fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          v ((Z (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
          (EuclideanSpace.single k (1 : ℝ), 0) := by
  have hs : x.2 ∈ Icc a b := Ioo_subset_Icc_self hx.2
  have hsT : x.2 ∈ c.times := interior_subset (hsub hs)
  have hdimc : c.dim = Module.finrank ℝ E :=
    Dg.dim_eq c (ch.symm x.1, stChartWindowTime c hab hsub x.2) (Dg.domain_subset i hD)
  have hTs := lrhcgw_rowTime_mem (T := (Z (φ i)).T) hwe hx.2
  have hΦsm := lrhcg_moving_contMDiffAt Dg c hab hsub hwin hch i hst hx hD
  -- the slice and its open set
  have hslice : lrstSliceRead (Dg.map i) c ch x.2 hsT =
      fun z => Dg.map i (stChartWindowPoint c hab hsub (ch.symm z, x.2)) :=
    funext fun z => (cchd_window_slice (Dg.map i) c hab hsub ch hs hsT z).symm
  have hreg : ((x.2, x.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion₀ c ch (Dg.domain i) := by
    refine ⟨hsub hs, hx.1, fun h' => ?_⟩
    have he : stChartWindowTime c hab hsub x.2 = ⟨x.2, h'⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hs)
    rw [show stChartWindowPoint c hab hsub (ch.symm x.1, x.2) =
      c.toSpaceTime (ch.symm x.1, ⟨x.2, h'⟩) from
        congrArg (fun t => c.toSpaceTime (ch.symm x.1, t)) he] at hD
    exact hD
  have hUo : IsOpen {z : EuclideanSpace ℝ (Fin c.dim) |
      (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)} :=
    (isOpen_lrstChartRegion₀ c ch (Dg.domain_open i)).preimage
      (continuous_const.prodMk continuous_id)
  have hΨ : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (lrstSliceRead (Dg.map i) c ch x.2 hsT)
      {z | (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)} := by
    have h1 := (Dg.joint_smooth c i ch hch).comp
      ((contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin c.dim) => (x.2, z)).contMDiff.contMDiffOn)
      (fun z hz => hz)
    refine h1.congr fun z _ => ?_
    exact (congrFun (lrstRead_slice_eq (Dg.map i) _ c ch hsT) z).symm
  -- the time vector of the moving chart
  have hI4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun σ => lrstRead (Dg.map i) (Z (φ i)).p c ch (σ, x.1)) x.2 1 =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E)
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x (0, 1) := by
    have hev : (fun σ => lrstRead (Dg.map i) (Z (φ i)).p c ch (σ, x.1)) =ᶠ[𝓝 x.2]
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) ∘
          fun σ => (x.1, σ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx.2] with σ hσ
      exact (cchd_window_read (Dg.map i) _ c hab hsub ch (Ioo_subset_Icc_self hσ) x.1).symm
    have hκ : HasFDerivAt (fun σ : ℝ => (x.1, σ))
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin c.dim)).prod (ContinuousLinearMap.id ℝ ℝ)) x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have hcomp := HasMFDerivAt.comp (f := fun σ : ℝ => (x.1, σ)) x.2
      (hΦsm.mdifferentiableAt (by simp)).hasMFDerivAt hκ.hasMFDerivAt
    rw [(hcomp.congr_of_eventuallyEq_abuse hev).mfderiv]
    rfl
  have hτ : ∀ m : Fin c.dim, ccpTime Z φ Dg.map c ch i x m =
      ((Z (φ i)).S.base.metric ((Z (φ i)).T + x.2)).inner
        (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E)
          (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
            Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x (0, 1))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (Dg.map i) c ch x.2 hsT) x.1
          (EuclideanSpace.single m 1)) := by
    intro m
    have e1 := cchd_inner_congr
      ((Z (φ i)).S.base.metric ((Z (φ i)).T + x.2))
      (cchd_window_read (Dg.map i) (Z (φ i)).p c hab hsub ch hs x.1).symm
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun σ => lrstRead (Dg.map i) (Z (φ i)).p c ch (σ, x.1)) x.2 1)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
        (fun z => lrstRead (Dg.map i) (Z (φ i)).p c ch (x.2, z)) x.1
        (EuclideanSpace.single m 1))
    refine e1.trans ?_
    rw [hI4, lrstRead_slice_eq (Dg.map i) _ c ch hsT]
    rfl
  exact cchd_core chartHeatTimeChain gramTimeVector movingSliceLaplacian
    ((Z (φ i)).S.base.metric ((Z (φ i)).T + x.2)) v
    (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2)))
    (Z (φ i)).T x (lrstSliceRead (Dg.map i) c ch x.2 hsT)
    {z | (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)}
    (ccpMetric Z φ Dg.map c ch i) (ccpTime Z φ Dg.map c ch i)
    hdimc hΦsm (hsm.contMDiffAt (prod_mem_nhds (Icc_mem_nhds hTs.1 hTs.2) univ_mem))
    (hsm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      fun _ => ⟨Ioo_subset_Icc_self hTs, mem_univ _⟩)
    ((hheat _ (Ioo_subset_Icc_self hTs) _).hasDerivAt (Icc_mem_nhds hTs.1 hTs.2))
    hUo hreg hΨ hslice
    (fun z a' b' => by
      simp only [ccpMetric, Matrix.of_apply, lrstRowMetricCoord, hsT, ↓reduceDIte])
    (fun a' b' =>
      (lrhcg_metric_contDiffAt Dg c hab hsub hwin hch i hst hx hD a' b').differentiableAt
        (by simp))
    hτ hdet

end Window

/-- **Chart jets of heat solutions on a window ending at `b₀`.** As `limitRowHeatChartJet`, for
heat solutions smooth on `[Tₘ + w, Tₘ + b₀]` and `C⁰`-bounded on compacta of `ℛ*` with times in
`(w, b₀)`, on a chart window `[a, b] ⊆ (w, b₀)`. -/
theorem limitRowHeatChartJetWindow [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit Z φ R C) {w b₀ : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < w)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id)
    (u : ∀ m, ℝ → (Z (φ m)).M → ℝ)
    (hsm : ∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u m))
      (Icc ((Z (φ m)).T + w) ((Z (φ m)).T + b₀) ×ˢ univ))
    (hheat : ∀ᶠ m in atTop, ∀ s ∈ Icc ((Z (φ m)).T + w) ((Z (φ m)).T + b₀), ∀ x,
      HasDerivWithinAt (fun s => u m s x) (sliceLaplacian (Z (φ m)).S.base.metric s (u m s) x)
        (Icc ((Z (φ m)).T + w) ((Z (φ m)).T + b₀)) s)
    (hC0 : ∀ S : Set R.flow.SpaceTime, IsCompact S →
      S ⊆ limitRowStar Z φ R C M w hI hIn hcompat → (∀ x ∈ S, (x.time : ℝ) ∈ Ioo w b₀) →
      ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
        |u m ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0) (hwe : Icc a b ⊆ Ioo w b₀)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) (r : ℕ) :
    ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ K,
      ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        u m ((Z (φ m)).T + x.2) (Dg.map m (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x ∧
      ‖iteratedFDeriv ℝ r (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        u m ((Z (φ m)).T + x.2)
          (Dg.map m (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x‖ ≤ Cb := by
  have hst : ∀ n, M ≤ n → (Z (φ n)).shiftStart < w := fun n hn => by
    have h := hlt (n - M)
    rwa [Nat.sub_add_cancel hn] at h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hsm
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hheat
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max (max N₁ N₂) M := ⟨_, rfl⟩
  have hN1 : ∀ i, N ≤ i → N₁ ≤ i := fun i hi => by
    rw [hN] at hi
    exact (le_max_left _ _).trans ((le_max_left _ _).trans hi)
  have hN2 : ∀ i, N ≤ i → N₂ ≤ i := fun i hi => by
    rw [hN] at hi
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hi)
  have hNM : ∀ i, N ≤ i → M ≤ i := fun i hi => by
    rw [hN] at hi
    exact (le_max_right _ _).trans hi
  set U : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ) := ch.target ×ˢ Ioo a b
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2)
  have hUo : IsOpen U := ch.open_target.prod isOpen_Ioo
  have hPc : ContinuousOn P U :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hPstar : ∀ x, P x ∈ limitRowStar Z φ R C M w hI hIn hcompat := fun x =>
    lrhcg_mem_star htol hlim hS c hab hsub hwin (ch.symm x.1) x.2
  let W : ℕ → Set (EuclideanSpace ℝ (Fin c.dim) × ℝ) := fun i =>
    ((U ∩ P ⁻¹' Dg.domain i) ∩
      interior {x | (ccpMetric Z φ Dg.map c ch i x).det ≠ 0}) ∩ {_x | N ≤ i}
  have hWdet : ∀ i, ∀ x ∈ W i, (ccpMetric Z φ Dg.map c ch i x).det ≠ 0 :=
    fun i x hx => interior_subset hx.1.2
  -- the drift parabolic family
  have hP : DriftParabolicFamily U W (ccpA Z φ Dg.map c ch) (ccpB Z φ Dg.map c ch)
      (fun i (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) =>
        u i ((Z (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) := by
    refine
      { isOpen := fun i => ((hPc.isOpen_inter_preimage hUo (Dg.domain_open i)).inter
          isOpen_interior).inter isOpen_const
        subset := fun i x hx => hx.1.1.1
        exhausts := ?_
        smooth_A := fun i k l x hx => ((lrhcg_coeffSmooth Dg c hab hsub hwin hch i
          (hst i (hNM i hx.2)) hx.1.1.1 hx.1.1.2 (hWdet i x hx)).1 k l).contDiffWithinAt
        smooth_b := fun i k x hx => ((lrhcg_coeffSmooth Dg c hab hsub hwin hch i
          (hst i (hNM i hx.2)) hx.1.1.1 hx.1.1.2 (hWdet i x hx)).2 k).contDiffWithinAt
        eqn := fun i x hx => lrhcgw_heatDrift Dg c hab hsub hwin hwe hch i (hst i (hNM i hx.2))
          (u i) (hN₁ i (hN1 i hx.2)) (hN₂ i (hN2 i hx.2)) hx.1.1.1 hx.1.1.2
          (hWdet i x hx)
        bound := fun K' hK' hK'U r =>
          lrhcg_coeffBound htol hlim hS Dg c hab hsub hwin hch hst hK' hK'U r
        elliptic := fun K' hK' hK'U => lrhcg_elliptic htol hlim hS Dg c hsub hwin hch hK' hK'U }
    -- the exhaustion
    intro K' hK' hK'U
    obtain ⟨K'', hK'', hKK'', hK''U⟩ := exists_compact_between hK' hUo hK'U
    have hSs : P '' K'' ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
      rintro _ ⟨x, -, rfl⟩
      exact hPstar x
    obtain ⟨lam, hlam, hev⟩ := lrhcg_elliptic htol hlim hS Dg c hsub hwin hch hK'' hK''U
    filter_upwards [Dg.exhausts _ (hK''.image_of_continuousOn (hPc.mono hK''U)) hSs, hev,
      eventually_ge_atTop N] with i hi hel hiN
    intro x hx
    have hxK'' := interior_subset (hKK'' hx)
    refine ⟨⟨⟨hK''U hxK'', hi (mem_image_of_mem _ hxK'')⟩, interior_mono ?_ (hKK'' hx)⟩, hiN⟩
    intro x' hx'
    exact det_ne_zero_of_inv_elliptic hlam (hel x' hx')
  -- the reads are smooth on `W i`
  have hfsm : ∀ i, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      u i ((Z (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))))
      (W i) := fun i x hx =>
    (lrhcgw_read_contDiffAt Dg c hab hsub hwin hwe hch i (hst i (hNM i hx.2)) (u i)
      (hN₁ i (hN1 i hx.2)) hx.1.1.1 hx.1.1.2).contDiffWithinAt
  -- the `C⁰` bound on compacta of `U`
  have hsup : ∀ K', IsCompact K' → K' ⊆ U → ∃ C' : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K',
      |u i ((Z (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))| ≤
        C' := by
    intro K' hK' hK'U
    have hSs : P '' K' ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
      rintro _ ⟨x, -, rfl⟩
      exact hPstar x
    have hSt : ∀ q ∈ P '' K', (q.time : ℝ) ∈ Ioo w b₀ := by
      rintro _ ⟨x, hx, rfl⟩
      have hx2 : x.2 ∈ Icc a b := Ioo_subset_Icc_self (hK'U hx).2
      rw [show ((P x).time : ℝ) = x.2 from stChartWindowTime_coe_of_mem c hab hsub hx2]
      exact hwe hx2
    obtain ⟨Cb, hCb⟩ := hC0 _ (hK'.image_of_continuousOn (hPc.mono hK'U)) hSs hSt
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have htime : ((stChartWindowPoint c hab hsub (ch.symm x.1, x.2)).time : ℝ) = x.2 :=
      stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self (hK'U hx).2)
    have hb := hi _ ⟨x, hx, rfl⟩
    rw [htime] at hb
    exact hb
  -- the interior estimate
  obtain ⟨Cb, hCb⟩ := RicciFlow.Analysis.Heat.DriftParabolic.driftParabolicJetFromSup c.dim U W
    (ccpA Z φ Dg.map c ch) (ccpB Z φ Dg.map c ch)
    (fun i (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) =>
      u i ((Z (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))))
    hUo hP hfsm hsup K hK hKU r
  refine ⟨Cb, ?_⟩
  filter_upwards [hCb, hP.exhausts K hK hKU] with m hm hKW x hx
  exact ⟨(hfsm m).contDiffAt ((hP.isOpen m).mem_nhds (hKW hx)), hm x hx⟩

end RicciFlow.Bamler.Structure
