/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueKernelSliceBoundsProof
import RicciFlow.Bamler.Structure.Thm1560RowGramSmoothProof
import RicciFlow.Bamler.Structure.LimitRowGlueWorldlineChartFieldCalculus
import RicciFlow.Bamler.Structure.ConeLimitConeFlowTranslation
import RicciFlow.Analysis.ODE.UniformFlowCPBound
import RicciFlow.Analysis.Calculus.SolvedFieldCPConvergence

/-! # The slice transitions of the row maps over two generic children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGlueSliceTransitionGen_of_children` proves `RowSliceGlueSliceTransitionStatementGen`
(`RowSliceGenGlueKernelSliceBoundsProof.lean`) over two generic analytic children,

* `RicciFlow.Analysis.Calculus.SolvedFieldCPConvergenceStatement` (fields solving a coercive
  linear system with `C^∞`-convergent coefficients tend to `0` in `C^∞`), and
* `RicciFlow.Analysis.ODE.UniformFlowCPBoundStatement` (flows of `C^p`-small time-dependent
  fields have `C^p` bounds independent of the field).

*Proof.* Write `Ψ_i = lrstRead ψ_i p_i c c'` for the space-time read of `ψ_i = D.map i`, and
`g_i(σ, z, u, v) = g_i(T_i + σ)(d_zΨ_i u, d_zΨ_i v)`, `b_i(σ, z, u) = g_i(∂_σΨ_i, d_zΨ_i u)`
(`lrstRowMetricCoord`, `lrstTimeCoord`). Choose `N₀ ≥ M` with the chart image of `{-a} × K`
inside `U_{N₀}`, and the open `O` of chart coordinates over `U_{N₀}` with times within `ε / 2`
of `-a`, where `(-a - ε, -a + ε)` lies in the interior of the chart times. A compact tube
`T = [-a - ρ, -a + ρ] × B̄_ρ(K)` lies in `O`; it is the `K'` of the statement. On `O`:
`g_i → g^∞` (`joint_metric`), `b_i → 0` (`time_vector`), `g_i` is smooth
(`thm1560RowGramSmooth`), `b_i` is smooth (`contDiffAt_pullbackMetricCoefficients_partial` for
the full space-time Gram matrix), `g^∞` is smooth and positive definite (the chart metrics),
and where `g_i(q)` is positive definite `d_zΨ_i(q)` is invertible, so the field
`X_i = wcfField E Ψ_i` satisfies `dΨ_i(1, X_i) = 0`, i.e. `g_i(q, X_i, u) = -b_i(q, u)`. The
first child makes `X_i` smooth near `T` and `C^p`-small on `T`; the second gives the flow map
`Θ_i` with uniform `C^p` bounds; and `Ψ_i ∘ Θ_i(·, z)` has zero derivative on `(-η', η')`
(`curve_eq_of_mfderiv_eq_zero`), so it equals `Ψ_i(-a, z)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slice transitions over the two generic children.** See the module docstring. -/
theorem rowSliceGlueSliceTransitionGen_of_children {n k Δ : ℕ}
    (hS : RicciFlow.Analysis.Calculus.SolvedFieldCPConvergenceStatement.{0})
    (hF : RicciFlow.Analysis.ODE.UniformFlowCPBoundStatement.{0}) :
    RowSliceGlueSliceTransitionStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ yr hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv a
    ha b M hb hlt hSet hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKt hK
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  set Star := limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn
    hcompat with hStar
  have ha0 : 0 < a := by linarith [ha.1]
  -- the times near `-a`
  have hmem0 : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hint : -a ∈ interior φc.times :=
    RegularChart.mem_interior_times_of_mem_openTimes φc
      (by rw [hR]; exact ordConnected_Iic)
      (hmem0 (-a - 1) (by linarith)) (hmem0 0 le_rfl) (by linarith) (by linarith) ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
  have hin : ∀ r : ℝ, |r - -a| < ε → r ∈ interior φc.times := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  -- the chart points at time `-a` lie in `ℛ*`
  have hstar0 : ∀ z ∈ c'.target, φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩) ∈ Star := by
    intro z _
    exact hmem ⟨φc.toRegularPartChart (c'.symm z, ⟨-a, ht⟩), rfl, φc, hn, ⟨_, rfl⟩⟩
  -- `N₀`: the chart image of `{-a} × K` lies in `U_{N₀}`
  set d : R.flow.SpaceTime := φc.toSpaceTime (c'.symm 0, ⟨-a, ht.1⟩) with hd
  have hK0c : IsCompact ({-a} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim))) :=
    isCompact_singleton.prod hK
  have hK0r : ∀ q ∈ ({-a} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim))),
      q ∈ lrstChartRegion₀ φc c' Star := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact ⟨hint, hKt hz, fun _ => hstar0 z (hKt hz)⟩
  set L0 := lrstRead (fun x : R.flow.SpaceTime => x) d φc c' '' ({-a} ×ˢ K) with hL0
  have hL0c : IsCompact L0 :=
    hK0c.image_of_continuousOn ((continuousOn_lrstRead_id φc c' d).mono fun q hq =>
      ⟨interior_subset (hK0r q hq).1, (hK0r q hq).2.1⟩)
  have hL0s : L0 ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff φc c' d _ q).1 (hK0r q hq)).2.2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (D.exhausts L0 hL0c hL0s)
  set N₀ := max N₁ M with hN₀def
  have hN₀ : L0 ⊆ D.domain N₀ := hN₁ N₀ (le_max_left _ _)
  have hMκ : ∀ i, N₀ ≤ i → M ≤ κ i := fun i hi =>
    (le_max_right N₁ M).trans (hi.trans (hκ.id_le i))
  -- the open chart region `O`
  set O : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim)) :=
    lrstChartRegion₀ φc c' (D.domain N₀) ∩ {q | |q.1 - -a| < ε / 2} with hOdef
  have hOopen : IsOpen O :=
    (isOpen_lrstChartRegion₀ φc c' (D.domain_open _)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hOS : O ⊆ lrstChartRegion₀ φc c' Star := fun q hq =>
    ⟨hq.1.1, hq.1.2.1, fun h => D.domain_subset _ (hq.1.2.2 h)⟩
  have hOk : ∀ j, N₀ ≤ j → O ⊆ lrstChartRegion₀ φc c' (D.domain j) := fun j hj q hq =>
    ⟨hq.1.1, hq.1.2.1, fun h => D.domain_mono hj (hq.1.2.2 h)⟩
  have hK0O : ({-a} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim))) ⊆ O := by
    intro q hq
    refine ⟨(mem_lrstChartRegion₀_iff φc c' d _ q).2 ⟨(hK0r q hq).1, (hK0r q hq).2.1,
      hN₀ ⟨q, hq, rfl⟩⟩, ?_⟩
    have h1 : q.1 = -a := hq.1
    change |q.1 - -a| < ε / 2
    rw [h1, sub_self, abs_zero]
    linarith
  -- the compact tube `T ⊆ O`
  obtain ⟨δ', hδ', hδO⟩ := hK0c.exists_cthickening_subset_open hOopen hK0O
  set ρ : ℝ := δ' / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set T : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim)) :=
    Icc (-a - ρ) (-a + ρ) ×ˢ Metric.cthickening ρ K with hT
  have hTc : IsCompact T := isCompact_Icc.prod hK.cthickening
  have hTO : T ⊆ O := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    rw [hK.cthickening_eq_biUnion_closedBall hρ0.le] at hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    apply hδO
    refine Metric.cthickening_mono (show ρ ≤ δ' by linarith) _
      (Metric.closedBall_subset_cthickening
        (x := ((-a, y) : ℝ × EuclideanSpace ℝ (Fin φc.dim)))
        (E := ({-a} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim)))) ⟨mem_singleton _, hy⟩ ρ ?_)
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, Metric.mem_closedBall.1 hzy⟩
  -- the reads
  have hOP : O ⊆ Ioo (-a - ε / 2) (-a + ε / 2) ×ˢ c'.target := fun q hq => by
    have h1 := abs_sub_lt_iff.1 (show |q.1 - -a| < ε / 2 from hq.2)
    exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, hq.1.2.1⟩
  -- the limit chart metric coefficients: smooth and positive definite on `O`
  have hslab : Icc (-a - ε / 2) (-a + ε / 2) ⊆ φc.times := fun r hr =>
    interior_subset (hin r (abs_sub_lt_iff.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩))
  have hSol := φc.isRicciFlowOn.isSolutionOn_closed (by linarith) hslab
  have hcs : ContMDiffOn (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hmd : c'.MDifferentiable (𝓡 φc.dim) (𝓡 φc.dim) := mdifferentiable_of_mem_atlas hc'
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      pullbackMetricCoefficients (φc.metric q.1) c'.symm q.2)
      (Ioo (-a - ε / 2) (-a + ε / 2) ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  have hginf : ContDiffOn ℝ ∞ (lrstChartMetricCoord φc c')
      {x : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
        EuclideanSpace ℝ (Fin φc.dim) | (x.1, x.2.1) ∈ O} := by
    have hf : ContDiff ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin φc.dim) ×
        EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) => (x.1, x.2.1)) := by
      fun_prop
    have hu : ContDiff ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin φc.dim) ×
        EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) => x.2.2.1) := by
      fun_prop
    have hv : ContDiff ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin φc.dim) ×
        EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) => x.2.2.2) := by
      fun_prop
    have h1 := hP.comp hf.contDiffOn (s := {x : ℝ × EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) | (x.1, x.2.1) ∈ O})
      fun x hx => hOP hx
    have h2 := (h1.clm_apply hu.contDiffOn).clm_apply hv.contDiffOn
    refine h2.congr fun x _ => ?_
    rfl
  have hginfpos : ∀ q ∈ O, ∀ v : EuclideanSpace ℝ (Fin φc.dim), v ≠ 0 →
      0 < lrstChartMetricCoord φc c' (q.1, q.2, v, v) := fun q hq v hv =>
    pullbackMetricCoefficients_pos (φc.metric q.1) (hmd.symm.mfderiv_injective hq.1.2.1) hv
  -- the row coefficients
  set g : ℕ → ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim) → ℝ := fun i =>
    lrstRowMetricCoord (hrows.limitRow (φ (κ i))).S.base.metric (hrows.limitRow (φ (κ i))).T
      (D.map i) φc c' with hg
  set bb : ℕ → ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) → ℝ :=
    fun i => lrstTimeCoord (hrows.limitRow (φ (κ i))).S.base.metric
      (hrows.limitRow (φ (κ i))).T (D.map i) (hrows.limitRow (φ (κ i))).p φc c' with hbb
  have hgconv : MapCInfConvergenceOnCompacts
      {x : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
        EuclideanSpace ℝ (Fin φc.dim) | (x.1, x.2.1) ∈ O} g (lrstChartMetricCoord φc c') :=
    fun L hL hLO p => D.joint_metric φc c' hc' L hL (fun x hx => hOS (hLO hx)) p
  have hbconv : MapCInfConvergenceOnCompacts
      {x : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) |
        (x.1, x.2.1) ∈ O} bb (fun _ => 0) :=
    fun L hL hLO p => D.time_vector φc c' hc' L hL (fun x hx => hOS (hLO hx)) p
  have hgbil : ∀ i (q : ℝ × EuclideanSpace ℝ (Fin φc.dim)),
      ∃ B : EuclideanSpace ℝ (Fin φc.dim) →L[ℝ] EuclideanSpace ℝ (Fin φc.dim) →L[ℝ] ℝ,
        ∀ u v, g i (q.1, q.2, u, v) = B u v := by
    intro i q
    by_cases h : q.1 ∈ φc.times
    · refine ⟨(((hrows.limitRow (φ (κ i))).S.base.metric
          ((hrows.limitRow (φ (κ i))).T + q.1)).inner
          (lrstSliceRead (D.map i) φc c' q.1 h q.2)).bilinearComp
          (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (lrstSliceRead (D.map i) φc c' q.1 h) q.2)
          (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (lrstSliceRead (D.map i) φc c' q.1 h) q.2),
        fun u v => ?_⟩
      simp only [hg, lrstRowMetricCoord, h, ↓reduceDIte]
      rfl
    · exact ⟨0, fun u v => by simp only [hg, lrstRowMetricCoord, h, ↓reduceDIte]; rfl⟩
  have hblin : ∀ i (q : ℝ × EuclideanSpace ℝ (Fin φc.dim)),
      ∃ ℓ : EuclideanSpace ℝ (Fin φc.dim) →L[ℝ] ℝ, ∀ u, bb i (q.1, q.2, u) = ℓ u :=
    fun i q => ⟨(((hrows.limitRow (φ (κ i))).S.base.metric
        ((hrows.limitRow (φ (κ i))).T + q.1)).inner
        (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' (q.1, q.2))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
          (fun σ => lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' (σ, q.2)) q.1 1)).comp
        (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E)
          (fun z => lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' (q.1, z)) q.2),
      fun u => rfl⟩
  -- smoothness of the reads on `O`
  have hsmO : ∀ i, N₀ ≤ i → ∀ q ∈ lrstChartRegion₀ φc c' (D.domain i),
      ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') q := fun i _ q hq =>
    (D.joint_smooth φc i c' hc').contMDiffAt
      ((isOpen_lrstChartRegion₀ φc c' (D.domain_open i)).mem_nhds hq)
  have hmdO : ∀ i, N₀ ≤ i → ∀ q ∈ O,
      MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, E)
        (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') q := fun i hi q hq =>
    (hsmO i hi q (hOk i hi hq)).mdifferentiableAt (by simp)
  have hgsm : ∀ i, N₀ ≤ i → ContDiffOn ℝ ∞ (g i)
      {x : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
        EuclideanSpace ℝ (Fin φc.dim) | (x.1, x.2.1) ∈ O} := fun i hi =>
    (thm1560RowGramSmooth (E := E) A hrows.limitRow hlim φ R (hrows.pkbCorrespondence htime C)
      hZ b M hlt hSet hI hIn hcompat κ hκ D φc c' hc' i (hMκ i hi)).mono
      fun x hx => hOk i hi hx
  have hbsm : ∀ i, N₀ ≤ i → ContDiffOn ℝ ∞ (bb i)
      {x : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) |
        (x.1, x.2.1) ∈ O} := by
    intro i hi x hx
    have hO' := isOpen_lrstChartRegion₀ φc c' (D.domain_open i)
    have hxr : (x.1, x.2.1) ∈ lrstChartRegion₀ φc c' (D.domain i) := hOk i hi hx
    have hlt' : (hrows.limitRow (φ (κ i))).shiftStart < b := by
      have h := hlt (κ i - M)
      rwa [Nat.sub_add_cancel (hMκ i hi)] at h
    have hσ : x.1 ∈ Ioo b 0 := by
      obtain ⟨hsw, -⟩ := D.domain_subset i (hxr.2.2 (interior_subset hxr.1))
      simpa only [RegularChart.toSpaceTime_time] using hsw
    have htime' : (hrows.limitRow (φ (κ i))).T + (x.1, (x.1, x.2.1)).1 ∈
        Ioo (splittingStart (hrows.limitRow (φ (κ i))).T (hrows.limitRow (φ (κ i))).tolerance 1)
          (hrows.limitRow (φ (κ i))).T := by
      rw [LimitRow.shiftStart_eq] at hlt'
      exact ⟨by simp only; linarith [hσ.1], by simp only; linarith [hσ.2]⟩
    have hF2 : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × EuclideanSpace ℝ (Fin φc.dim))) 𝓘(ℝ, E) ∞
        (fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin φc.dim)) =>
          lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' p.2) (x.1, (x.1, x.2.1)) :=
      (hsmO i hi _ hxr).comp (x.1, (x.1, x.2.1)) contDiff_snd.contMDiff.contMDiffAt
    have hB := contDiffAt_pullbackMetricCoefficients_partial
      (hrows.limitRow (φ (κ i))).isSolutionOn.smoothMetric isOpen_Ioo
      (hrows.limitRow (φ (κ i))).regularSlab (hrows.limitRow (φ (κ i))).T hF2 htime'
    have hcomp := ((hB.comp x (contDiff_fst.prodMk
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).contDiffAt).clm_apply
      (contDiffAt_const (c := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin φc.dim)))))).clm_apply
      ((contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
        (f := fun y : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) =>
          ((0 : ℝ), y.2.2)))
    refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
      |>.preimage_mem_nhds (hO'.mem_nhds hxr)] with y hy
    have hmdy : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, E)
        (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') (y.1, y.2.1) :=
      (hsmO i hi _ hy).mdifferentiableAt (by simp)
    simp only [hbb, lrstTimeCoord, Function.comp_apply, pullbackMetricCoefficients_apply]
    rw [wcf_mfderiv_slice_left hmdy, wcf_mfderiv_slice_right hmdy, wcfSpaceDeriv]
    rfl
  -- the coefficients through `d_zΨ_i` and `dΨ_i(1, 0)`
  have hgW : ∀ i, N₀ ≤ i → ∀ q ∈ O, ∀ u v : EuclideanSpace ℝ (Fin φc.dim),
      g i (q.1, q.2, u, v) = ((hrows.limitRow (φ (κ i))).S.base.metric
        ((hrows.limitRow (φ (κ i))).T + q.1)).inner
        (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' q)
        (wcfSpaceDeriv E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') q u)
        (wcfSpaceDeriv E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') q v) := by
    rintro i hi ⟨σ, z⟩ hq u v
    have hσ : σ ∈ φc.times := interior_subset hq.1.1
    have hmdq := hmdO i hi (σ, z) hq
    simp only [hg, lrstRowMetricCoord, hσ, ↓reduceDIte]
    rw [← lrstRead_slice_eq (D.map i) (hrows.limitRow (φ (κ i))).p φc c' hσ,
      wcf_mfderiv_slice_right hmdq, wcf_mfderiv_slice_right hmdq]
  have hbW : ∀ i, N₀ ≤ i → ∀ q ∈ O, ∀ u : EuclideanSpace ℝ (Fin φc.dim),
      bb i (q.1, q.2, u) = ((hrows.limitRow (φ (κ i))).S.base.metric
        ((hrows.limitRow (φ (κ i))).T + q.1)).inner
        (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' q)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, E)
          (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') q
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin φc.dim))))
        (wcfSpaceDeriv E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') q u) := by
    rintro i hi ⟨σ, z⟩ hq u
    have hmdq := hmdO i hi (σ, z) hq
    simp only [hbb, lrstTimeCoord]
    rw [wcf_mfderiv_slice_left hmdq, wcf_mfderiv_slice_right hmdq]
  -- positivity of `g_i(q)` makes `d_zΨ_i(q)` invertible
  have hinv : ∀ i, N₀ ≤ i → ∀ q ∈ O,
      (∀ v : EuclideanSpace ℝ (Fin φc.dim), v ≠ 0 → 0 < g i (q.1, q.2, v, v)) →
      (wcfSpaceDeriv E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') q).IsInvertible := by
    intro i hi q hq hpos
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E)
        (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' q)) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    refine wcf_isInvertible_of_injective ?_ ?_
    · change Module.finrank ℝ (EuclideanSpace ℝ (Fin φc.dim)) = Module.finrank ℝ E
      rw [finrank_euclideanSpace_fin, hn, hdim]
    · rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hne
      have h1 := hpos v hne
      rw [hgW i hi q hq, hv] at h1
      simp only [map_zero, lt_self_iff_false] at h1
  have hev : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (g i)
        {x : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
          EuclideanSpace ℝ (Fin φc.dim) | (x.1, x.2.1) ∈ O} ∧
      ContDiffOn ℝ ∞ (bb i)
        {x : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) |
          (x.1, x.2.1) ∈ O} ∧
      ∀ q ∈ O, (∀ v : EuclideanSpace ℝ (Fin φc.dim), v ≠ 0 → 0 < g i (q.1, q.2, v, v)) →
        ∀ u, g i (q.1, q.2, wcfField E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') q,
          u) = -bb i (q.1, q.2, u) := by
    filter_upwards [eventually_ge_atTop N₀] with i hi
    refine ⟨hgsm i hi, hbsm i hi, fun q hq hpos u => ?_⟩
    rw [hgW i hi q hq, hbW i hi q hq, wcfSpaceDeriv_wcfField (hinv i hi q hq hpos), map_neg,
      neg_apply]
  -- the children
  have hSi := hS (EuclideanSpace ℝ (Fin φc.dim)) O g (lrstChartMetricCoord φc c') bb
    (fun i => wcfField E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c')) hOopen hgbil
    hblin hgconv hbconv hginf hginfpos hev T hTO hTc
  obtain ⟨η, hη, hFη⟩ := hF (EuclideanSpace ℝ (Fin φc.dim)) (-a) ρ K hρ0 hK
  refine ⟨η, hη, T, hTc, hTO.trans hOS, fun p => ?_⟩
  obtain ⟨εF, hεF, B, hFB⟩ := hFη p
  refine ⟨B, ?_⟩
  filter_upwards [hSi p εF hεF, eventually_ge_atTop N₀] with i hSi' hi
  obtain ⟨W, hWo, hTW, hXs, hWpos, hXb⟩ := hSi'
  obtain ⟨η', hηη', V', hV'o, hKV', Θ, hΘs, hΘmaps, hΘode, hΘb⟩ :=
    hFB (wcfField E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c')) (W ∩ O)
      (hWo.inter hOopen) (subset_inter hTW hTO) (hXs.mono inter_subset_left) hXb
  refine ⟨Ioo (-η') η' ×ˢ V', isOpen_Ioo.prod hV'o,
    prod_mono (Icc_subset_Ioo (by linarith) hηη') hKV', Θ, hΘs, hΘmaps,
    fun q hq => ⟨(hΘode q hq).2.1, fun h => ?_⟩, hΘb⟩
  -- `Ψ_i` is constant along the flow lines
  obtain ⟨σ, z⟩ := q
  have hzV : z ∈ V' := hq.2
  have hΘ0 : Θ (0, z) = (-a, z) := (hΘode (σ, z) hq).2.2.1
  let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin φc.dim) := fun τ => (-a + τ, (Θ (τ, z)).2)
  have hγΘ : ∀ τ ∈ Ioo (-η') η', γ τ = Θ (τ, z) := fun τ hτ =>
    Prod.ext (hΘode (τ, z) ⟨hτ, hzV⟩).2.1.symm rfl
  have hγW : ∀ τ ∈ Ioo (-η') η', γ τ ∈ W ∩ O := fun τ hτ => by
    rw [hγΘ τ hτ]
    exact (hΘode (τ, z) ⟨hτ, hzV⟩).1
  have hγd : ∀ τ ∈ Ioo (-η') η', HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) γ τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ),
        wcfField E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') (γ τ))) := by
    intro τ hτ
    have h1 := (hΘode (τ, z) ⟨hτ, hzV⟩).2.2.2
    rw [← hγΘ τ hτ] at h1
    have h2 : HasDerivAt γ ((1 : ℝ),
        wcfField E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') (γ τ)) τ :=
      ((hasDerivAt_id τ).const_add (-a)).prodMk h1
    exact hasMFDerivAt_iff_hasFDerivAt.2 h2.hasFDerivAt
  have hcomp : ∀ τ ∈ Ioo (-η') η', HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' ∘ γ) τ
      ((mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, E)
        (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') (γ τ)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ),
          wcfField E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') (γ τ)))) :=
    fun τ hτ => (hmdO i hi _ (hγW τ hτ).2).hasMFDerivAt.comp τ (hγd τ hτ)
  have hzero : ∀ τ ∈ Ioo (-η') η', mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' ∘ γ) τ = 0 := by
    intro τ hτ
    rw [(hcomp τ hτ).mfderiv]
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, E)
      (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') (γ τ) ((1 : ℝ) • ((1 : ℝ),
        wcfField E (lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c') (γ τ))) = 0
    rw [one_smul]
    exact wcfField_spec (hinv i hi _ (hγW τ hτ).2 (hWpos _ (hγW τ hτ).1))
  have hσU : σ ∈ Ioo (-η') η' := hq.1
  have h0U : (0 : ℝ) ∈ Ioo (-η') η' := ⟨by linarith, by linarith⟩
  have heq := curve_eq_of_mfderiv_eq_zero (I := 𝓘(ℝ, E))
    (f := lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' ∘ γ) isOpen_Ioo
    isPreconnected_Ioo (fun τ hτ => (hcomp τ hτ).mdifferentiableAt) hzero hσU h0U
  have hγ0 : γ 0 = (-a, z) := by
    change (-a + 0, (Θ (0, z)).2) = (-a, z)
    rw [hΘ0, add_zero]
  simp only [Function.comp_apply, hγΘ σ hσU, hγ0] at heq
  have e1 : D.map i (φc.toSpaceTime (c'.symm (Θ (σ, z)).2, ⟨(Θ (σ, z)).1, h⟩)) =
      lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' (Θ (σ, z)) := by
    simp only [lrstRead, h, ↓reduceDIte, lrstSliceRead]
  have e2 : lrstRead (D.map i) (hrows.limitRow (φ (κ i))).p φc c' (-a, z) =
      D.map i (φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩)) := by
    simp only [lrstRead, ht.1, ↓reduceDIte, lrstSliceRead]
  rw [e1, heq, e2]

end RicciFlow.Bamler.Structure
