/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowHeatChartGradCoeffPrime
import RicciFlow.Bamler.Structure.CentredChartCoordHeatDriftProof

/-! # Heat solutions read in a moving chart solve the drift equation (window `(w, 0)`) (primed copy)

Add-only primed copy of `LimitRowHeatChartGradDriftProof.lean` for glued maps
`Dg : LimitRowSpacetimeMapsAlong' …` (the original takes `LimitRowSpacetimeMapsAlong'' …`); every
`lrhcg_*` lemma is renamed `lrhcg_*_prime`. No `point_tendsto` is read.

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10` (line 7129).

For glued maps `Dg` on the window `(w, 0)` and a solution `v` of the heat equation of the row
`Z (φ i)`, smooth on `[Tᵢ + w, Tᵢ] × M`, the read `f(x₁, s) = v(Tᵢ + s, Ψᵢ(x₁, s))`,
`Ψᵢ(x₁, s) = Dg.map i (c(ch⁻¹ x₁, s))`, is smooth near every point of `ch.target × (a, b)`
whose chart point lies in `U_i` (`lrhcg_read_contDiffAt_prime`), and there, if `det Gᵢ ≠ 0`,
it solves
`∂_s f = G^{kl} ∂_k∂_l f + b^k ∂_k f` with `b^k = -G^{ab} Γ^k_ab + G^{km} τ_m`
(`lrhcg_heatDrift_prime`). This is Lane A's `centredChartCoordHeatDrift_of_children` with the
centred
coordinates replaced by `v` and the window `(-1, 0)` by `(w, 0)`; the generic core is
`cchd_core` with the proved children `chartHeatTimeChain`, `gramTimeVector` and
`movingSliceLaplacian`. The row time `Tᵢ + s`, `s ∈ (w, 0)`, is interior to `[Tᵢ + w, Tᵢ]`, so
the one-sided heat equation gives the two-sided time derivative.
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
    (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}

/-- **The moving chart is smooth at a good chart point** (window `(w, 0)`). -/
theorem lrhcg_moving_contMDiffAt_prime
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x := by
  obtain ⟨hF, -⟩ := lrhcg_read_setup_prime Dg c hab hsub hwin hch i hst hx hD
  have hΦev : (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) =ᶠ[𝓝 x]
      lrstRead (Dg.map i) (Z (φ i)).p c ch ∘
        fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (x'.2, x'.1) := by
    have hev : ∀ᶠ x' : EuclideanSpace ℝ (Fin c.dim) × ℝ in 𝓝 x, x'.2 ∈ Ioo a b :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.2)
    filter_upwards [hev] with x' hx'
    exact cchd_window_read (Dg.map i) _ c hab hsub ch (Ioo_subset_Icc_self hx') x'.1
  have hsw : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ)
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (x'.2, x'.1)) x :=
    (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
  exact (hF.comp x hsw).congr_of_eventuallyEq hΦev

/-- The row time of a point of the window is interior to `[Tᵢ + w, Tᵢ]`. -/
theorem lrhcg_rowTime_mem_prime {T : ℝ} {a b : ℝ} (hwin : Icc a b ⊆ Ioo w 0) {s : ℝ}
    (hs : s ∈ Ioo a b) : T + s ∈ Ioo (T + w) T := by
  have hσ := hwin (Ioo_subset_Icc_self hs)
  exact mem_Ioo.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The read of a smooth function in the moving chart is smooth** at a good chart point. -/
theorem lrhcg_read_contDiffAt_prime
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w) (v : ℝ → (Z (φ i)).M → ℝ)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Icc ((Z (φ i)).T + w) (Z (φ i)).T ×ˢ univ))
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i) :
    ContDiffAt ℝ ∞ (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      v ((Z (φ i)).T + x'.2)
        (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2)))) x := by
  have hTs := lrhcg_rowTime_mem_prime (T := (Z (φ i)).T) hwin hx.2
  have hΦ := lrhcg_moving_contMDiffAt_prime Dg c hab hsub hwin hch i hst hx hD
  have hu : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      ((Z (φ i)).T + x.2, Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))) :=
    hsm.contMDiffAt (prod_mem_nhds (Icc_mem_nhds hTs.1 hTs.2) univ_mem)
  have hτs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (Z (φ i)).T + x'.2) x :=
    (contDiff_const.add contDiff_snd).contMDiff.contMDiffAt
  exact contMDiffAt_iff_contDiffAt.1 (hu.comp x (hτs.prodMk hΦ))

/-- **The heat read solves the drift equation** (window `(w, 0)`; Lane A's
`centredChartCoordHeatDrift_of_children` for a general heat solution `v`). -/
theorem lrhcg_heatDrift_prime
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w) (v : ℝ → (Z (φ i)).M → ℝ)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Icc ((Z (φ i)).T + w) (Z (φ i)).T ×ˢ univ))
    (hheat : ∀ s ∈ Icc ((Z (φ i)).T + w) (Z (φ i)).T, ∀ q,
      HasDerivWithinAt (fun s => v s q) (sliceLaplacian (Z (φ i)).S.base.metric s (v s) q)
        (Icc ((Z (φ i)).T + w) (Z (φ i)).T) s)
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
  have hTs := lrhcg_rowTime_mem_prime (T := (Z (φ i)).T) hwin hx.2
  have hΦsm := lrhcg_moving_contMDiffAt_prime Dg c hab hsub hwin hch i hst hx hD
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
      (lrhcg_metric_contDiffAt_prime Dg c hab hsub hwin hch i hst hx hD a' b').differentiableAt
        (by simp))
    hτ hdet

end Window

end RicciFlow.Bamler.Structure
