/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowHeatChartGradDriftProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlongSplitSqEquicontProof
import RicciFlow.Analysis.Heat.DriftParabolicInteriorChildren

/-! # Child (E-y-ii-a), the chart gradient bound for heat solutions, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7129 ("standard local derivative
estimates") and `Lem_splitting_map_HE_control_beyond` (l.6454).

`limitRowHeatChartGrad` proves the frozen `LimitRowHeatChartGradStatement`
(`WeakBckwdsDevAlongSplitSqEquicontProof.lean`). For the chart `ch` of the regular chart `c` and
the window `(a', b')`, put `U = ch.target × (a', b')`, `P(x₁, s) = c(ch⁻¹ x₁, s)` and

  `W m = U ∩ P⁻¹(U_m) ∩ interior {det Gₘ ≠ 0} ∩ {m ≥ N}`,

where `N` is past the indices from which the heat solutions are smooth and solve the heat
equation on `[Tₘ + a, Tₘ]`, and past `M` (so that the row slabs start before `a`). Then the reads
`fₘ(x₁, s) = uₘ(Tₘ + s, Dg.map m (P(x₁, s)))` form a `DriftParabolicFamily` on `U`, with
`A = G⁻¹`, `b = -G^{ab}Γ^k_ab + G^{km}τ_m` (`lrhcg_heatDrift`, `lrhcg_coeffSmooth`,
`lrhcg_coeffBound`, `lrhcg_elliptic`); the exhaustion holds because the chart image of a compact
neighbourhood lies in `ℛ*` (`mem_limitRowStar_of_regularStar`), hence eventually in `U_m`
(`Dg.exhausts`), and the eventual ellipticity of `G⁻¹` forces `det G ≠ 0` there. The `C⁰`
hypothesis on compacta of `ℛ*` transfers to compacta of `U` (the time of `P(x₁, s)` is `s`), so
the proved interior estimate `driftParabolicJetFromSup` bounds the first jet on `K`, and the
reads are differentiable there as they are smooth on the open `W m ⊇ K`.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash transfer,
`NoncollapsedRFLimit*`, `prop161_frontier`, `Box210NullEvery`, fixed-time nullity,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (E-y-ii-a), proved.** See the module docstring. -/
theorem limitRowHeatChartGrad : LimitRowHeatChartGradStatement.{u} E := by
  intro _ Y Z htol φ R C hlim w M _ hlt hS hI hIn hcompat Dg u hsm hheat hC0 c a b hab hsub
    hwin ch hch K hK hKU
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
        eqn := fun i x hx => lrhcg_heatDrift Dg c hab hsub hwin hch i (hst i (hNM i hx.2)) (u i)
          (hN₁ i (hN1 i hx.2)) (hN₂ i (hN2 i hx.2)) hx.1.1.1 hx.1.1.2 (hWdet i x hx)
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
    (lrhcg_read_contDiffAt Dg c hab hsub hwin hch i (hst i (hNM i hx.2)) (u i)
      (hN₁ i (hN1 i hx.2)) hx.1.1.1 hx.1.1.2).contDiffWithinAt
  -- the `C⁰` bound on compacta of `U`
  have hsup : ∀ K', IsCompact K' → K' ⊆ U → ∃ C' : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K',
      |u i ((Z (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))| ≤
        C' := by
    intro K' hK' hK'U
    have hSs : P '' K' ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
      rintro _ ⟨x, -, rfl⟩
      exact hPstar x
    obtain ⟨Cb, hCb⟩ := hC0 _ (hK'.image_of_continuousOn (hPc.mono hK'U)) hSs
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
    hUo hP hfsm hsup K hK hKU 1
  refine ⟨Cb, ?_⟩
  filter_upwards [hCb, hP.exhausts K hK hKU] with m hm hKW x hx
  have hd := (hfsm m).contDiffAt ((hP.isOpen m).mem_nhds (hKW hx))
  refine ⟨hd.differentiableAt (by simp), ?_⟩
  have h1 := hm x hx
  rw [norm_iteratedFDeriv_one] at h1
  exact h1

end RicciFlow.Bamler.Structure
