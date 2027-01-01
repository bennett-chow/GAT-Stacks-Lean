/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionRegularPiece
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionJointCInfCalculus
import RicciFlow.Bamler.Structure.LimitRowGlueCenterSliceMetric
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Analysis.Calculus.ParamIsometryCInfConvergence

/-! # `C^∞` convergence of the joint reads of the transitions, over the parametrised bootstrap

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a), (b)); Hamilton 1995, §4.

`limitRowGlueTransitionJointCInf_of_paramIsometry` proves
`LimitRowGlueTransitionJointCInfStatement E` from the generic Euclidean statement
`ParamIsometryCInfConvergenceStatement` (`RicciFlow/Analysis/Calculus/
ParamIsometryCInfConvergence.lean`). Fix a regular chart `c` and a chart `c'` of its carrier;
write `U`, `V` for the chart regions over `W_α ∩ W_β` and `W_α`, and `Ψ^γ_k` for the space-time
read of `ψ^γ_k`. The data of the generic statement are:

* `F_k`: the joint reads of `τ_k`;
* `a_k`, `b_k`: the coordinate metrics `lrstRowMetricCoord` of `ψ^α_k`, `ψ^β_k`, and `m`: that of
  the chart metrics (`lrstChartMetricCoord`);
* `t^a_k`, `t^b_k`: the mixed coefficients `lrstTimeCoord` of `ψ^α_k`, `ψ^β_k`.

Convergence of the metrics is `joint_metric`, of the mixed coefficients `time_vector`; their
eventual smoothness comes from `eventually_joint_smooth` (`lrgt_gram_setup`,
`lrgtjc_timeCoord_eventually_contDiffAt`). On a compact `K ⊆ U`, for large `k`, the joint read is
honest and `Ψ^α_k(σ, F_k(σ, z)) = Ψ^β_k(σ, z)` near `K` (`lrgtjc_honest`, from `tendsto`,
`map_time`, `map_eq`); this gives the `C⁰` convergence and, by the chain rule
(`spaceCoefficient_eq_comp`, `timeCoefficient_eq_comp`), the isometry equation and the time law.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Reads at chart times -/

section Reads

variable {I : Set ℝ} {F : MetricFlow.{u} I} {N : Type*}

/-- The space-time read at a chart time. -/
theorem lrstRead_of_mem (ψ : F.SpaceTime → N) (d : N) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (h : q.1 ∈ c.times) :
    lrstRead ψ d c c' q = ψ (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) := by
  simp only [lrstRead, lrstSliceRead, h, ↓reduceDIte]

variable [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℝ E] in
/-- The coordinate metric of a space-time map at a chart time, through its space-time read. -/
theorem lrstRowMetricCoord_eq_read (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ)
    (ψ : F.SpaceTime → N) (d : N) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {σ : ℝ}
    (h : σ ∈ c.times) (z v w : EuclideanSpace ℝ (Fin c.dim)) :
    lrstRowMetricCoord g T ψ c c' (σ, z, v, w) =
      (g (T + σ)).inner (lrstRead ψ d c c' (σ, z))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun z' => lrstRead ψ d c c' (σ, z')) z v)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun z' => lrstRead ψ d c c' (σ, z')) z w) := by
  rw [lrstRead_slice_eq ψ d c c' h, lrstRead_of_mem ψ d c c' (q := (σ, z)) h]
  simp only [lrstRowMetricCoord, h, ↓reduceDIte]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The coordinate metric of a space-time map is bilinear in the two vector slots. -/
theorem lrstRowMetricCoord_bilinear (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ)
    (ψ : F.SpaceTime → N) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (q : ℝ × EuclideanSpace ℝ (Fin c.dim)) :
    ∃ B : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ,
      ∀ v w, lrstRowMetricCoord g T ψ c c' (q.1, q.2, v, w) = B v w := by
  by_cases h : q.1 ∈ c.times
  · exact ⟨((g (T + q.1)).inner (lrstSliceRead ψ c c' q.1 h q.2)).bilinearComp
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead ψ c c' q.1 h) q.2)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead ψ c c' q.1 h) q.2), fun v w => by
        simp only [lrstRowMetricCoord, h, ↓reduceDIte]
        rfl⟩
  · exact ⟨0, fun v w => by simp [lrstRowMetricCoord, h]⟩

omit [FiniteDimensional ℝ E] in
/-- The mixed coefficient of a space-time map is linear in its vector slot. -/
theorem lrstTimeCoord_linear (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ)
    (ψ : F.SpaceTime → N) (d : N) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (q : ℝ × EuclideanSpace ℝ (Fin c.dim)) :
    ∃ L : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ,
      ∀ v, lrstTimeCoord g T ψ d c c' (q.1, q.2, v) = L v :=
  ⟨((g (T + q.1)).inner (lrstRead ψ d c c' (q.1, q.2))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => lrstRead ψ d c c' (σ, q.2)) q.1 1)).comp
    (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun z => lrstRead ψ d c c' (q.1, z)) q.2), fun _ => rfl⟩

end Reads

/-! ## Over an atlas -/

section Atlas

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **Smooth joint reads near a compact set.** For a compact set `L` of chart coordinates over
`W_γ` there is an open `O ⊇ L` in the chart region over `W_γ` on which the space-time read of
`ψ^γ_k` is smooth for large `k` (`eventually_joint_smooth` on a compact neighbourhood). -/
theorem lrgtjc_joint_smooth_near (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (γ : A.ι) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {L : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hL : IsCompact L)
    (hLU : L ⊆ lrstChartRegion₀ c c' (A.dom γ)) :
    ∃ O : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsOpen O ∧ L ⊆ O ∧
      O ⊆ lrstChartRegion₀ c c' (A.dom γ) ∧ ∀ᶠ k in atTop,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (A.map γ k) (Z (φ (κ k))).p c c') O := by
  obtain ⟨L', hL'c, hLL', hL'U⟩ :=
    exists_compact_between hL (isOpen_lrstChartRegion₀ c c' (A.dom_open γ)) hLU
  refine ⟨interior L', isOpen_interior, hLL', interior_subset.trans hL'U, ?_⟩
  rcases isEmpty_or_nonempty R.flow.SpaceTime with hE | ⟨⟨d⟩⟩
  · refine Eventually.of_forall fun k q hq => ?_
    obtain ⟨h1, -, -⟩ := hL'U (interior_subset hq)
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  set K := lrstRead (fun x : R.flow.SpaceTime => x) d c c' '' L' with hK
  have hKc : IsCompact K := hL'c.image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
      ⟨interior_subset (hL'U hq).1, (hL'U hq).2.1⟩)
  have hKsub : K ⊆ A.dom γ := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d _ q).1 (hL'U hq)).2.2
  have hLK : L' ⊆ lrstChartRegion₀ c c' K := fun q hq =>
    (mem_lrstChartRegion₀_iff c c' d _ q).2 ⟨(hL'U hq).1, (hL'U hq).2.1, ⟨q, hq, rfl⟩⟩
  filter_upwards [A.eventually_joint_smooth γ K hKc hKsub] with k hJ
  exact (hJ c c' hc').mono (interior_subset.trans hLK)

/-- **The coordinate metrics are eventually smooth on compacta** of the chart region over
`W_γ`. -/
theorem lrgtjc_rowMetric_eventually_contDiffAt (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hκ : StrictMono κ) (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (γ : A.ι) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQU : Q ⊆ lrstChartRegion₀ c c' (A.dom γ)) :
    ∀ᶠ k in atTop, ∀ q ∈ Q, ∀ v w : EuclideanSpace ℝ (Fin c.dim), ContDiffAt ℝ ∞
      (lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map γ k) c c')
      (q.1, q.2, v, w) := by
  obtain ⟨L, -, hQL, -, hev⟩ := lrgt_gram_setup hlt hκ A γ c hc' hQ hQU
  have hOo : IsOpen ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' interior L) :=
    isOpen_interior.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  filter_upwards [hev] with k hk q hq v w
  exact hk.contDiffAt (hOo.mem_nhds (hQL hq))

/-- **The mixed coefficients are eventually smooth on compacta** of the chart region over
`W_γ`. -/
theorem lrgtjc_timeCoord_eventually_contDiffAt (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hκ : StrictMono κ) (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (γ : A.ι) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQU : Q ⊆ lrstChartRegion₀ c c' (A.dom γ)) :
    ∀ᶠ k in atTop, ∀ q ∈ Q, ∀ v : EuclideanSpace ℝ (Fin c.dim), ContDiffAt ℝ ∞
      (lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map γ k)
        (Z (φ (κ k))).p c c') (q.1, q.2, v) := by
  obtain ⟨O, hO, hQO, hOU, hev⟩ := lrgtjc_joint_smooth_near A γ c hc' hQ hQU
  filter_upwards [hev, lrgt_eventually_shiftStart_lt hlt hκ] with k hJ hk q hq v
  set Zk := Z (φ (κ k)) with hZk
  obtain ⟨hq1, -, hq3⟩ := hOU (hQO hq)
  have hσ : q.1 ∈ Ioo a 0 := by
    obtain ⟨hsw, -⟩ := A.dom_subset γ (hq3 (interior_subset hq1))
    simpa only [RegularChart.toSpaceTime_time] using hsw
  have hF := (hJ q (hQO hq)).contMDiffAt (hO.mem_nhds (hQO hq))
  rw [LimitRow.shiftStart_eq] at hk
  have htime : Zk.T + q.1 ∈ Ioo (splittingStart Zk.T Zk.tolerance 1) Zk.T :=
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  exact contDiffAt_timeCoefficient_partial Zk.isSolutionOn.smoothMetric isOpen_Ioo
    Zk.regularSlab Zk.T hF htime v

/-- **Honest joint reads of the transitions.** On a compact set `K` of chart coordinates over
`W_α ∩ W_β`, for large `k` the joint read `F_k` of `τ_k` is `ε`-close to `(σ, z) ↦ z` and
`Ψ^α_k(σ, F_k(σ, z)) = Ψ^β_k(σ, z)`. -/
theorem lrgtjc_honest (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {α β : A.ι} {τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (h0 : LimitRowGlueTransitionC0 A α β τ) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact K)
    (hKU : K ⊆ lrstChartRegion₀ c c' (A.dom α ∩ A.dom β)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ q ∈ K, dist (lrgcRead (τ k) c c' q) q.2 < ε ∧
      lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q.1, lrgcRead (τ k) c c' q) =
        lrstRead (A.map β k) (Z (φ (κ k))).p c c' q := by
  rcases isEmpty_or_nonempty R.flow.SpaceTime with hE | ⟨⟨d⟩⟩
  · refine Eventually.of_forall fun k q hq => ?_
    obtain ⟨h1, -, -⟩ := hKU hq
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  set x : ℝ × EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    lrstRead (fun y : R.flow.SpaceTime => y) d c c' with hxdef
  set O₀ : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) :=
    {q | q.1 ∈ interior c.times ∧ q.2 ∈ c'.target} with hO₀def
  have hO₀ : IsOpen O₀ :=
    (isOpen_interior.preimage continuous_fst).inter (c'.open_target.preimage continuous_snd)
  have hxc : ∀ q ∈ O₀, ContinuousAt x q := fun q hq =>
    (continuousOn_lrstRead_id c c' d).continuousAt (mem_of_superset (hO₀.mem_nhds hq)
      fun q' hq' => ⟨interior_subset hq'.1, hq'.2⟩)
  have hloc : ∀ q₀ ∈ K, ∃ W ∈ 𝓝 q₀, ∀ᶠ k in atTop, ∀ w ∈ W, ∃ y ∈ c'.source,
      ∃ hw : w.1 ∈ c.times, τ k (x w) = c.toSpaceTime (y, ⟨w.1, hw⟩) ∧
        dist (c' y) w.2 < ε := by
    intro q₀ hq₀
    obtain ⟨h1, h2, h3⟩ := hKU hq₀
    set N0 : Set R.flow.SpaceTime :=
      c.toSpaceTime '' ((c'.source ∩ c' ⁻¹' ball q₀.2 (ε / 2)) ×ˢ univ) with hN0def
    have hN0o : IsOpen N0 := c.isOpenEmbedding_toSpaceTime.isOpenMap _
      ((c'.isOpen_inter_preimage isOpen_ball).prod isOpen_univ)
    have hxq₀ : x q₀ = c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, interior_subset h1⟩) :=
      lrstRead_id_of_mem c c' d (interior_subset h1)
    have hxz : x q₀ ∈ N0 := by
      rw [hxq₀]
      refine ⟨(c'.symm q₀.2, ⟨q₀.1, interior_subset h1⟩), ⟨⟨c'.map_target h2, ?_⟩, trivial⟩,
        rfl⟩
      rw [mem_preimage, c'.right_inv h2]
      exact mem_ball_self (by positivity)
    have hxd : x q₀ ∈ A.dom α ∩ A.dom β := by
      rw [hxq₀]
      exact h3 _
    obtain ⟨N', hN', hk⟩ := h0.2.2 (x q₀) hxd N0 (hN0o.mem_nhds hxz)
    have hW : x ⁻¹' N' ∩ (ball q₀ (ε / 2) ∩ O₀) ∈ 𝓝 q₀ :=
      inter_mem ((hxc q₀ ⟨h1, h2⟩).preimage_mem_nhds hN')
        (inter_mem (ball_mem_nhds q₀ (by positivity)) (hO₀.mem_nhds ⟨h1, h2⟩))
    refine ⟨_, hW, ?_⟩
    filter_upwards [hk] with k hk w hw
    have hw1 : w.1 ∈ c.times := interior_subset hw.2.2.1
    obtain ⟨⟨y, t'⟩, ⟨⟨hy, hyb⟩, -⟩, hyt⟩ := hk (x w) hw.1
    have ht : t' = ⟨w.1, hw1⟩ := by
      apply Subtype.ext
      have h1' := congrArg (fun q : R.flow.SpaceTime => (q.time : ℝ)) hyt
      simp only [RegularChart.toSpaceTime_time] at h1'
      rw [h1', h0.1, hxdef, lrstRead_id_of_mem c c' d hw1, RegularChart.toSpaceTime_time]
    subst ht
    refine ⟨y, hy, hw1, hyt.symm, ?_⟩
    have hyb' : dist (c' y) q₀.2 < ε / 2 := hyb
    have hwz : dist q₀.2 w.2 < ε / 2 := by
      rw [dist_comm]
      refine lt_of_le_of_lt ?_ (mem_ball.1 hw.2.1)
      rw [Prod.dist_eq]
      exact le_max_right _ _
    calc dist (c' y) w.2 ≤ dist (c' y) q₀.2 + dist q₀.2 w.2 := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hyb' hwz
      _ = ε := add_halves ε
  choose! W hW hkW using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover W hW
  have hXc : IsCompact (x '' K) := hK.image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
      ⟨interior_subset (hKU hq).1, (hKU hq).2.1⟩)
  have hXW : x '' K ⊆ A.dom α ∩ A.dom β := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d _ q).1 (hKU hq)).2.2
  obtain ⟨K', -, -, hK'⟩ := h0.2.1 _ hXc hXW
  filter_upwards [(eventually_all_finset t).2 fun q hq => hkW q (htK q hq), hK'] with
    k hk hk' q hq
  obtain ⟨q₀, hq₀, hqq⟩ := mem_iUnion₂.1 (hcov hq)
  obtain ⟨y, hy, hq1, hyt, hyd⟩ := hk q₀ hq₀ q hqq
  have hxq : x q = c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩) := lrstRead_id_of_mem c c' d hq1
  have hread : lrgcRead (τ k) c c' q = c' y :=
    lrgcRead_eq_of_eq (τ k) c c' hq1 (z := q.2) (y := y) (by rw [← hxq]; exact hyt)
  refine ⟨by rw [hread]; exact hyd, ?_⟩
  have e1 : lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q.1, c' y) =
      A.map α k (c.toSpaceTime (y, ⟨q.1, hq1⟩)) := by
    rw [lrstRead_of_mem _ _ c c' (q := (q.1, c' y)) hq1]
    simp only [c'.left_inv hy]
  have e2 : lrstRead (A.map β k) (Z (φ (κ k))).p c c' q = A.map β k (x q) := by
    rw [lrstRead_of_mem _ _ c c' hq1, hxq]
  rw [hread, e1, e2, ← hyt]
  exact (hk' (x q) ⟨q, hq, rfl⟩).2

end Atlas

variable (E) in
/-- **`C^∞` convergence of the joint reads of the transitions over the parametrised
bootstrap** (`LimitRowGlueTransitionJointCInfStatement E`, over
`ParamIsometryCInfConvergenceStatement`). See the module docstring. -/
theorem limitRowGlueTransitionJointCInf_of_paramIsometry
    (hiso : RicciFlow.Analysis.ParamIsometryCInfConvergenceStatement) :
    LimitRowGlueTransitionJointCInfStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β τ h0 hsm c c' hc'
  have hUo := isOpen_lrstChartRegion₀ c c' ((A.dom_open α).inter (A.dom_open β))
  have hVo := isOpen_lrstChartRegion₀ c c' (A.dom_open α)
  have hUV : lrstChartRegion₀ c c' (A.dom α ∩ A.dom β) ⊆ lrstChartRegion₀ c c' (A.dom α) :=
    fun q hq => ⟨hq.1, hq.2.1, fun h => (hq.2.2 h).1⟩
  have hUW : lrstChartRegion₀ c c' (A.dom α ∩ A.dom β) ⊆ lrstChartRegion₀ c c' (A.dom β) :=
    fun q hq => ⟨hq.1, hq.2.1, fun h => (hq.2.2 h).2⟩
  refine hiso c.dim _ _ (fun k => lrgcRead (τ k) c c')
    (fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c')
    (fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map β k) c c')
    (lrstChartMetricCoord c c')
    (fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k)
      (Z (φ (κ k))).p c c')
    (fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map β k)
      (Z (φ (κ k))).p c c')
    hUo hVo hUV (fun x hx => lrgt_contDiffAt_chartMetricCoord c hc' hx.1 hx.2.1)
    (fun q hq v hv => sliceMetricCoord_pos (c.metric q.1) hc' hq.2.1 hv)
    (fun q => ⟨((c.metric q.1).inner (c'.symm q.2)).bilinearComp
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2),
      fun v w => rfl⟩)
    (fun k q => lrstRowMetricCoord_bilinear _ _ _ c c' q)
    (fun k q => lrstRowMetricCoord_bilinear _ _ _ c c' q)
    (fun k q => lrstTimeCoord_linear _ _ _ _ c c' q)
    (fun k q => lrstTimeCoord_linear _ _ _ _ c c' q)
    (A.joint_metric α c c' hc')
    (fun K hK hKU p => A.joint_metric β c c' hc' K hK (fun x hx => hUW (hKU hx)) p)
    (A.time_vector α c c' hc')
    (fun K hK hKU p => A.time_vector β c c' hc' K hK (fun x hx => hUW (hKU hx)) p)
    (fun K hKV hK => lrgtjc_rowMetric_eventually_contDiffAt hlt hκ A α c hc' hK hKV)
    (fun K hKU hK => lrgtjc_rowMetric_eventually_contDiffAt hlt hκ A β c hc' hK
      (hKU.trans hUW))
    (fun K hKV hK => lrgtjc_timeCoord_eventually_contDiffAt hlt hκ A α c hc' hK hKV)
    (fun K hKU hK => lrgtjc_timeCoord_eventually_contDiffAt hlt hκ A β c hc' hK
      (hKU.trans hUW)) ?_ ?_
  · intro K hKU hK
    obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hUo hKU
    have hK₁U : cthickening (δ / 2) K ⊆ lrstChartRegion₀ c c' (A.dom α ∩ A.dom β) :=
      (cthickening_mono (by linarith) K).trans hδU
    obtain ⟨O, hO, hLO, -, hevα⟩ := lrgtjc_joint_smooth_near A α c hc' hK.cthickening
      (hδU.trans hUV)
    filter_upwards [lrgtjc_honest A h0 c c' hK.cthickening hK₁U (half_pos hδ), hevα,
      hsm c c' hc' K hK hKU] with k hk1 hk2 hk3 q hq
    have hq1 : q.1 ∈ c.times := interior_subset (hKU hq).1
    have hqK₁ : q ∈ cthickening (δ / 2) K := self_subset_cthickening K hq
    have hFq : (q.1, lrgcRead (τ k) c c' q) ∈ cthickening δ K := by
      refine mem_cthickening_of_dist_le _ q δ K hq ?_
      rw [Prod.dist_eq, dist_self]
      exact max_le hδ.le ((hk1 q hqK₁).1.le.trans (by linarith))
    have hid : lrstRead (A.map β k) (Z (φ (κ k))).p c c' =ᶠ[𝓝 q]
        fun q' => lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q'.1, lrgcRead (τ k) c c' q') := by
      filter_upwards [ball_mem_nhds q (half_pos hδ)] with q' hq'
      exact ((hk1 q' (mem_cthickening_of_dist_le q' q (δ / 2) K hq
        (mem_ball.1 hq').le)).2).symm
    have hΨ' := ((hk2 _ (hLO hFq)).contMDiffAt (hO.mem_nhds (hLO hFq))).mdifferentiableAt
      (by simp)
    have hFd : DifferentiableAt ℝ (lrgcRead (τ k) c c') q :=
      (hk3 q hq).differentiableAt (by simp)
    refine ⟨hk3 q hq, fun v w => ?_, fun v => ?_⟩
    · rw [lrstRowMetricCoord_eq_read _ _ _ (Z (φ (κ k))).p c c' hq1,
        lrstRowMetricCoord_eq_read _ _ _ (Z (φ (κ k))).p c c' hq1]
      exact spaceCoefficient_eq_comp _ hid hΨ' hFd v w
    · rw [lrstRowMetricCoord_eq_read _ _ _ (Z (φ (κ k))).p c c' hq1]
      exact timeCoefficient_eq_comp _ hid hΨ' hFd v
  · intro K hKU hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [lrgtjc_honest A h0 c c' hK hKU hε] with k hk q hq
    rw [dist_comm]
    exact (hk q hq).1

end RicciFlow.Bamler.Structure
