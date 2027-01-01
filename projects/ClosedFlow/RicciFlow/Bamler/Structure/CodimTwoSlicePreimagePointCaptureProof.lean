/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimagePointCapture
import RicciFlow.Bamler.MetricFlow.RegularChartCoordImage
import RicciFlow.Analysis.Manifold.LocalInverseHetero

/-! # The capture near one point, over a sequential continuity child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838, with Bamler II,
Theorem 9.31. `CodimTwoSlicePreimagePointCaptureStatementGen`
(`CodimTwoSlicePreimagePointCapture.lean`) is proved here
(`codimTwoSlicePreimagePointCapture_of_seqContinuity`) over one Bamler-specific child:

* `CodimTwoSlicePreimageSeqContinuityStatementGen` (sequential continuity of the preimages): if
  `J_k → ∞`, `x_k → x` in `N` and `θ_{J_k}(x) → y ∈ ℛ*_{-a}`, then `θ_{J_k}(x_k) → y`.

Proved here:

* every point `y ∈ ℛ*_{-a}` lies in a regular chart `c` with `-a` interior to its times and
  `c.dim = dim E`, with a coordinate ball around the chart point of `y` whose time-`(-a)`
  points lie in `ℛ*` (`LimitRowSpacetimeMapsAlong'.exists_chart_ball`; `ℛ* ⊆ ℛ`,
  `R.times = Iic 0`, `exists_regularChart_interior`, `D.dim_eq`, `D.exhausts`);
* the uniform neighbourhood `U`, fixed before the subsequence: cover the compact `K'` given by
  the hypothesis on `θ` by finitely many chart neighbourhoods of radius `ρ_i / 4`; for some
  coordinate ball `U` around `e x` and all large `j`, if `θ_j x` lies in the `i`-th
  neighbourhood then `θ_j` maps `e⁻¹ U` into the coordinates of radius `ρ_i / 2`. Otherwise a
  sequence of counterexamples, after fixing the chart (finitely many) and extracting convergent
  chart coordinates (compactness of the closed coordinate ball), contradicts the child;
* given `ψ₀`, a further subsequence `ψ₁` along which `θ x` stays in one chart neighbourhood,
  the coordinates `F_j` of `θ_{ψ₀ ψ₁ j} ∘ e⁻¹`, and their smoothness: `D.map_j ∘ c(c'⁻¹ ·, -a)`
  is eventually smooth near the closed coordinate ball (`exists_slice_read_smooth`) with
  injective differential there (`D.slice_metric` in `C⁰` and the positivity of `g^∞`), it is
  injective at time `-a` (`D.injOn`), and `D.map_j ∘ c(c'⁻¹ F_j ·, -a) = L'.chart_j ∘ e⁻¹`;
  the local inverse theorem `contDiffAt_of_comp_eq_of_injOn` (generic) gives `F_j ∈ C^∞`.

*Why the child is true.* `L'.chart_j` is uniformly Lipschitz near `x` for `g_j(T_j - a)`
(`L'.metric_converges`), so `d_j(L'.chart_j x_k, L'.chart_j x) → 0`; `D.map_j` is uniformly
Lipschitz near `y` (`D.slice_metric`), so `d_j(D.map_j θ_j x, D.map_j y) → 0`. Hence
`L'.chart_{J_k} x_k` is `d_{J_k}`-close to `D.map_{J_k} y`, and the slice capture
(`LimitRowSpacetimeMapsSliceCaptureStatement`, `CodimTwoWindowCapturePrime.lean`) writes it as
`D.map_{J_k} z'_k` with `z'_k → y`; `D.injOn` at time `-a` gives `θ_{J_k} x_k = z'_k`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Manifold
open RicciFlow.Analysis.Manifold.ParamLocalInverse
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A chart ball around a point of `ℛ*` at a negative time `s`.** There is a regular chart `c`
with `s` interior to its times and `c.dim = dim E`, an atlas chart `c'` of `c.Carrier` and a
coordinate ball `B(q₀, ρ) ⊆ c'.target` whose time-`s` points lie in `ℛ*`, with
`c(c'⁻¹ q₀, s) = y`. -/
theorem LimitRowSpacetimeMapsAlong'.exists_chart_ball [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)} {κ : ℕ → ℕ}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ) (hR : R.times = Iic 0)
    {y : R.flow.SpaceTime} (hy : y ∈ limitRowStar Z φ R C M w hI hIn hcompat) {s : ℝ}
    (hys : (y.time : ℝ) = s) (hs0 : s < 0) :
    ∃ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (hs : s ∈ c.times),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ s ∈ interior c.times ∧
      c.dim = Module.finrank ℝ E ∧ ∃ (q₀ : EuclideanSpace ℝ (Fin c.dim)) (ρ : ℝ), 0 < ρ ∧
        ball q₀ ρ ⊆ c'.target ∧
        (∀ q ∈ ball q₀ ρ, c.toSpaceTime (c'.symm q, ⟨s, hs⟩) ∈
          limitRowStar Z φ R C M w hI hIn hcompat) ∧
        c.toSpaceTime (c'.symm q₀, ⟨s, hs⟩) = y := by
  subst hys
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hR]
    exact Iic_mem_nhds ht
  obtain ⟨c, p, hs, hint, hcp⟩ := MetricFlow.exists_regularChart_interior
    (D.star_subset_regular hy) (hkey _ hs0)
  have hpS : c.toSpaceTime (p, ⟨_, hs⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat := by
    rw [hcp]
    exact hy
  have hdim := D.dim_eq c (p, ⟨_, hs⟩) hpS
  obtain ⟨k, hk⟩ := (D.exhausts {y} isCompact_singleton (singleton_subset_iff.2 hy)).exists
  have hyk : y ∈ D.domain k := hk rfl
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'def
  have hp' : p ∈ c'.source := mem_chart_source _ p
  have hιc : ContinuousOn (fun q => c.toSpaceTime (c'.symm q, ⟨_, hs⟩)) c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  have hO : IsOpen (c'.target ∩ (fun q => c.toSpaceTime (c'.symm q, ⟨_, hs⟩)) ⁻¹' D.domain k) :=
    hιc.isOpen_inter_preimage c'.open_target (D.domain_open k)
  have hq₀ : c' p ∈ c'.target ∩ (fun q => c.toSpaceTime (c'.symm q, ⟨_, hs⟩)) ⁻¹' D.domain k := by
    refine ⟨c'.map_source hp', ?_⟩
    change c.toSpaceTime (c'.symm (c' p), ⟨_, hs⟩) ∈ D.domain k
    rw [c'.left_inv hp', hcp]
    exact hyk
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO _ hq₀
  refine ⟨c, c', hs, chart_mem_atlas _ p, hint, hdim, c' p, ρ, hρ, fun q hq => (hball hq).1,
    fun q hq => D.domain_subset k (hball hq).2, ?_⟩
  rw [c'.left_inv hp']
  exact hcp

variable (E) in
/-- **Child (sequential continuity of the preimages; Bamler III l.5815).** In the situation of
`CodimTwoSlicePreimagePointCaptureStatementGen`: if `J_k → ∞`, `x_k → x` in `N` and
`θ_{J_k}(x) → y` with `y ∈ ℛ*` at time `-a`, then `θ_{J_k}(x_k) → y`. See the module docstring
for why it is true. -/
def CodimTwoSlicePreimageSeqContinuityStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          κ), w < -a →
        ∀ θ : ℕ → N → R.flow.SpaceTime, (∀ K : Set N, IsCompact K →
          ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
            K' ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
            (∀ z ∈ K', (z.time : ℝ) = -a) ∧
            ∀ᶠ j in atTop, ∀ x ∈ K, θ j x ∈ K' ∧ θ j x ∈ D.domain j ∧
              L'.chart j x = D.map j (θ j x)) →
        ∀ (x : N) (J : ℕ → ℕ), Tendsto J atTop atTop → ∀ x' : ℕ → N,
          Tendsto x' atTop (𝓝 x) →
          ∀ y ∈ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat,
          (y.time : ℝ) = -a → Tendsto (fun k => θ (J k) x) atTop (𝓝 y) →
          Tendsto (fun k => θ (J k) (x' k)) atTop (𝓝 y)

/-- **The capture near one point** (`CodimTwoSlicePreimagePointCaptureStatementGen`) over the
sequential continuity child. See the module docstring. -/
theorem codimTwoSlicePreimagePointCapture_of_seqContinuity {n : ℕ}
    (hseq : CodimTwoSlicePreimageSeqContinuityStatementGen.{u} E n) :
    CodimTwoSlicePreimagePointCaptureStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D hwa θ hθ x
  classical
  have hcont := hseq hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ
    a ha N g L' D hwa θ hθ x
  have ha0 : -a < 0 := by linarith [ha.1]
  -- a finite pigeonhole over a finset
  have hpig : ∀ {ι : Type u} (t : Finset ι) {P : ι → ℕ → Prop},
      (∃ᶠ m in atTop, ∃ i ∈ t, P i m) → ∃ i ∈ t, ∃ᶠ m in atTop, P i m := by
    intro ι t P h
    by_contra hne
    have h' : ∀ i ∈ t, ∀ᶠ m in atTop, ¬ P i m := fun i hi =>
      Filter.not_frequently.1 fun hf => hne ⟨i, hi, hf⟩
    exact h (((Filter.eventually_all_finset t).2 h').mono fun m hm ⟨i, hi, hP⟩ => hm i hi hP)
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he_def
  have hem := IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) (chart_mem_atlas _ x)
  -- a compact coordinate ball and the hypothesis on `θ` there
  obtain ⟨r₀, hr₀, hr₀e⟩ := Metric.isOpen_iff.1 e.open_target (e x) (mem_chart_target _ x)
  set B := closedBall (e x) (r₀ / 2) with hBdef
  have hBe : B ⊆ e.target := (closedBall_subset_ball (by linarith)).trans hr₀e
  have hK₀ : IsCompact (e.symm '' B) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hBe)
  obtain ⟨K', hK'c, hK'S, hK't, hθK⟩ := hθ _ hK₀
  have hxB : x ∈ e.symm '' B :=
    ⟨e x, mem_closedBall_self (by positivity), e.left_inv (mem_chart_source _ x)⟩
  have hradB : ∀ m : ℕ, ball (e x) (r₀ / 2 / ((m : ℝ) + 1)) ⊆ B := fun m =>
    ball_subset_closedBall.trans (closedBall_subset_closedBall
      (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg m))))
  have hr : Tendsto (fun m : ℕ => r₀ / 2 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r₀ / 2)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    ring
  -- chart balls around the points of `K'`
  have hpack : ∀ i : K', ∃ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (hs : -a ∈ c.times),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ -a ∈ interior c.times ∧
      c.dim = Module.finrank ℝ E ∧ ∃ (q₀ : EuclideanSpace ℝ (Fin c.dim)) (ρ : ℝ), 0 < ρ ∧
        ball q₀ ρ ⊆ c'.target ∧
        (∀ q ∈ ball q₀ ρ, c.toSpaceTime (c'.symm q, ⟨-a, hs⟩) ∈
          limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) ∧
        c.toSpaceTime (c'.symm q₀, ⟨-a, hs⟩) = i.1 := fun i =>
    D.exists_chart_ball hRC.2.1 (hK'S i.2) (hK't i.1 i.2) ha0
  choose c c' hs hc' hint hdim q₀ ρ hρ hball hballS hq₀ using hpack
  have hιc : ∀ i, ContinuousOn (fun q => (c i).toSpaceTime ((c' i).symm q, ⟨-a, hs i⟩))
      (c' i).target := fun i =>
    (c i).isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      ((c' i).continuousOn_symm.prodMk continuousOn_const)
  have hP : ∀ i : K', i.1 ∈ (c i).coordImage (c' i) (ball (q₀ i) (ρ i / 4)) := fun i => by
    rw [← hq₀ i]
    exact RegularChart.mem_coordImage _ (mem_ball_self (by linarith [hρ i]))
      (hball i (mem_ball_self (hρ i))) _
  obtain ⟨t, ht⟩ := hK'c.elim_nhds_subcover'
    (fun y hy => (c ⟨y, hy⟩).coordImage (c' ⟨y, hy⟩) (ball (q₀ ⟨y, hy⟩) (ρ ⟨y, hy⟩ / 4)))
    (fun y hy => (RegularChart.isOpen_coordImage _ isOpen_ball).mem_nhds (hP ⟨y, hy⟩))
  -- the uniform neighbourhood, by contradiction with the child
  have hclaim : ∃ m : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ i ∈ t,
      θ j x ∈ (c i).coordImage (c' i) (ball (q₀ i) (ρ i / 4)) →
      ∀ z ∈ ball (e x) (r₀ / 2 / ((m : ℝ) + 1)), ∃ q ∈ ball (q₀ i) (ρ i / 2),
        θ j (e.symm z) = (c i).toSpaceTime ((c' i).symm q, ⟨-a, hs i⟩) := by
    by_contra hneg
    push Not at hneg
    choose J hJ i hit hPi z hz hbad using fun m : ℕ => hneg m m
    obtain ⟨i₀, -, hfreq⟩ := hpig t (P := fun i' m => i m = i')
      (Frequently.of_forall fun m => ⟨i m, hit m, rfl⟩)
    obtain ⟨ψ, hψ, hψi⟩ := extraction_of_frequently_atTop hfreq
    have hbad' : ∀ k, ∀ q ∈ ball (q₀ i₀) (ρ i₀ / 2), θ (J (ψ k)) (e.symm (z (ψ k))) ≠
        (c i₀).toSpaceTime ((c' i₀).symm q, ⟨-a, hs i₀⟩) := by
      intro k
      have h1 := hbad (ψ k)
      rw [hψi k] at h1
      exact h1
    have hPi' : ∀ k, θ (J (ψ k)) x ∈ (c i₀).coordImage (c' i₀) (ball (q₀ i₀) (ρ i₀ / 4)) := by
      intro k
      have h1 := hPi (ψ k)
      rw [hψi k] at h1
      exact h1
    have hJψ : Tendsto (fun k => J (ψ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hψ.id_le k).trans (hJ (ψ k))) tendsto_id
    obtain ⟨qs, hqs⟩ : ∃ qs : ℕ → EuclideanSpace ℝ (Fin (c i₀).dim), ∀ k, qs k =
        if h : ∃ q ∈ ball (q₀ i₀) (ρ i₀ / 4),
          θ (J (ψ k)) x = (c i₀).toSpaceTime ((c' i₀).symm q, ⟨-a, hs i₀⟩)
        then h.choose else q₀ i₀ := ⟨_, fun _ => rfl⟩
    have hqs_mem : ∀ k, qs k ∈ closedBall (q₀ i₀) (ρ i₀ / 4) := by
      intro k
      rw [hqs k]
      split_ifs with h
      · exact ball_subset_closedBall h.choose_spec.1
      · exact mem_closedBall_self (by linarith [hρ i₀])
    have hqs_eq : ∀ᶠ k in atTop,
        θ (J (ψ k)) x = (c i₀).toSpaceTime ((c' i₀).symm (qs k), ⟨-a, hs i₀⟩) := by
      filter_upwards [hJψ.eventually hθK] with k hk
      have hex : ∃ q ∈ ball (q₀ i₀) (ρ i₀ / 4),
          θ (J (ψ k)) x = (c i₀).toSpaceTime ((c' i₀).symm q, ⟨-a, hs i₀⟩) :=
        RegularChart.exists_eq_of_mem_coordImage (c' i₀) (hPi' k) (hs i₀) (hK't _ (hk x hxB).1)
      rw [hqs k, dite_eq_left_of_eq_true (eq_true hex)]
      exact hex.choose_spec.2
    obtain ⟨qs', hqs', φ', hφ', hlim⟩ := (isCompact_closedBall (q₀ i₀) (ρ i₀ / 4)).tendsto_subseq
      hqs_mem
    have hqs'b : qs' ∈ ball (q₀ i₀) (ρ i₀ / 2) :=
      closedBall_subset_ball (by linarith [hρ i₀]) hqs'
    have hqs't : qs' ∈ (c' i₀).target :=
      hball i₀ (closedBall_subset_ball (by linarith [hρ i₀]) hqs')
    have hθlim : Tendsto (fun k => θ (J (ψ (φ' k))) x) atTop
        (𝓝 ((c i₀).toSpaceTime ((c' i₀).symm qs', ⟨-a, hs i₀⟩))) := by
      have hιcont := (hιc i₀).continuousAt ((c' i₀).open_target.mem_nhds hqs't)
      refine (hιcont.tendsto.comp hlim).congr' ?_
      filter_upwards [hφ'.tendsto_atTop.eventually hqs_eq] with k hk
      exact hk.symm
    have hzt : Tendsto (fun k => z (ψ (φ' k))) atTop (𝓝 (e x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (mem_ball.1 (hz (ψ (φ' k)))).le)
        (hr.comp (hψ.comp hφ').tendsto_atTop)
    have hxs : Tendsto (fun k => e.symm (z (ψ (φ' k)))) atTop (𝓝 x) := by
      have h := (e.continuousAt_symm (mem_chart_target _ x)).tendsto.comp hzt
      rwa [e.left_inv (mem_chart_source _ x)] at h
    have hJ' : Tendsto (fun k => J (ψ (φ' k))) atTop atTop := hJψ.comp hφ'.tendsto_atTop
    have hconv := hcont (fun k => J (ψ (φ' k))) hJ' _ hxs _
      (hballS i₀ qs' (closedBall_subset_ball (by linarith [hρ i₀]) hqs')) rfl hθlim
    have hP' : ∀ᶠ k in atTop, θ (J (ψ (φ' k))) (e.symm (z (ψ (φ' k)))) ∈
        (c i₀).coordImage (c' i₀) (ball (q₀ i₀) (ρ i₀ / 2)) :=
      hconv ((RegularChart.isOpen_coordImage _ isOpen_ball).mem_nhds
        (RegularChart.mem_coordImage _ hqs'b hqs't _))
    obtain ⟨k, hk1, hk2⟩ := (hP'.and (hJ'.eventually hθK)).exists
    have hzB : e.symm (z (ψ (φ' k))) ∈ e.symm '' B := ⟨_, hradB _ (hz _), rfl⟩
    obtain ⟨q, hq, hqeq⟩ := RegularChart.exists_eq_of_mem_coordImage (c' i₀) hk1 (hs i₀)
      (hK't _ (hk2 _ hzB).1)
    exact hbad' (φ' k) q hq hqeq
  obtain ⟨m, j₀, hj₀⟩ := hclaim
  have hUB := hradB m
  have hUe : ball (e x) (r₀ / 2 / ((m : ℝ) + 1)) ⊆ e.target := hUB.trans hBe
  refine ⟨ball (e x) (r₀ / 2 / ((m : ℝ) + 1)), isOpen_ball, hUe, mem_ball_self (by positivity),
    fun ψ₀ hψ₀ => ?_⟩
  -- a further subsequence along which `θ x` stays in one chart neighbourhood
  have hfr : ∃ᶠ j in atTop, ∃ i ∈ t,
      θ (ψ₀ j) x ∈ (c i).coordImage (c' i) (ball (q₀ i) (ρ i / 4)) := by
    refine (hψ₀.tendsto_atTop.eventually hθK).frequently.mono fun j hj => ?_
    obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.1 (ht (hj x hxB).1)
    exact ⟨i, hi, hmem⟩
  obtain ⟨i₁, hi₁, hfr₁⟩ := hpig t hfr
  obtain ⟨ψ₁, hψ₁, hψ₁P⟩ := extraction_of_frequently_atTop hfr₁
  have hσ : StrictMono fun j => ψ₀ (ψ₁ j) := hψ₀.comp hψ₁
  obtain ⟨F, hF⟩ : ∃ F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (c i₁).dim),
      ∀ j z, F j z =
        if h : ∃ q ∈ ball (q₀ i₁) (ρ i₁ / 2),
          θ (ψ₀ (ψ₁ j)) (e.symm z) = (c i₁).toSpaceTime ((c' i₁).symm q, ⟨-a, hs i₁⟩)
        then h.choose else q₀ i₁ := ⟨_, fun _ _ => rfl⟩
  have hFmem : ∀ j z, F j z ∈ closedBall (q₀ i₁) (ρ i₁ / 2) := by
    intro j z
    rw [hF j z]
    split_ifs with h
    · exact ball_subset_closedBall h.choose_spec.1
    · exact mem_closedBall_self (by linarith [hρ i₁])
  have hFgood : ∀ᶠ j in atTop, ∀ z ∈ ball (e x) (r₀ / 2 / ((m : ℝ) + 1)),
      F j z ∈ ball (q₀ i₁) (ρ i₁ / 2) ∧
        θ (ψ₀ (ψ₁ j)) (e.symm z) = (c i₁).toSpaceTime ((c' i₁).symm (F j z), ⟨-a, hs i₁⟩) := by
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop j₀)] with j hj z hz
    have hex := hj₀ _ hj i₁ hi₁ (hψ₁P j) z hz
    rw [hF j z, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  set Q := closedBall (q₀ i₁) (ρ i₁ / 2) with hQdef
  have hQball : Q ⊆ ball (q₀ i₁) (ρ i₁) := closedBall_subset_ball (half_lt_self (hρ i₁))
  have hQt : Q ⊆ (c' i₁).target := hQball.trans (hball i₁)
  have hQS := fun z (hz : z ∈ Q) => hballS i₁ z (hQball hz)
  refine ⟨ψ₁, hψ₁, c i₁, c' i₁, hs i₁, hc' i₁, hint i₁, (hdim i₁).trans hE,
    ball (q₀ i₁) (ρ i₁), isOpen_ball, hball i₁, hballS i₁, F, ?_, ?_⟩
  · intro K _ _
    exact ⟨Q, hQball, isCompact_closedBall _ _, Eventually.of_forall fun j z _ => hFmem j z⟩
  intro K hKU hK
  -- smoothness of the slice reads of `D.map` near `Q`
  obtain ⟨O, hO, hQO, hsm⟩ := D.exists_slice_read_smooth (c i₁) (hs i₁) (hc' i₁)
    (isCompact_closedBall _ _) hQt hQS
  -- injectivity of their differentials on `Q`
  have hpos := eventually_pos_of_uniform_approx (l := atTop) (isCompact_closedBall _ _)
    (Φk := fun k q v => rowSliceMetricCoord (((X (φ (κ k))).toLimitRow.S.base.metric
        ((X (φ (κ k))).toLimitRow.T + -a)))
      (fun y => D.map k ((c i₁).toSpaceTime (y, ⟨-a, hs i₁⟩))) (c' i₁) (q, v, v))
    (Φ := fun q v => sliceMetricCoord ((c i₁).metric (-a)) (c' i₁) (q, v, v))
    (S := Q) ?conv ?cont ?pos
  case conv =>
    intro ε hε
    obtain ⟨k0, hk0⟩ := D.slice_metric (c i₁) (-a) (hs i₁) (c' i₁) (hc' i₁) Q hQt
      (isCompact_closedBall _ _) hQS 0 ε hε
    filter_upwards [eventually_ge_atTop k0] with k hk q hq v hv
    have hv1 : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (c i₁).dim)) 1 :=
      sphere_subset_closedBall hv
    have h := hk0 k hk 0 le_rfl (q, v, v) ⟨hq, hv1, hv1⟩
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  case cont =>
    refine ((sliceMetricCoord_contDiffOn ((c i₁).metric (-a)) (hc' i₁)).continuousOn.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)).continuousOn ?_)
    intro p hp
    exact ⟨hQt hp.1, mem_univ _⟩
  case pos =>
    intro q hq v hv
    refine sliceMetricCoord_pos _ (hc' i₁) (hQt hq) ?_
    rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.1 hv]
    exact one_ne_zero
  have hinjk : ∀ᶠ k in atTop, ∀ q ∈ Q, Function.Injective (mfderiv (𝓡 (c i₁).dim) 𝓘(ℝ, E)
      ((fun y => D.map k ((c i₁).toSpaceTime (y, ⟨-a, hs i₁⟩))) ∘ (c' i₁).symm) q) := by
    filter_upwards [hpos] with k hk q hq
    refine (injective_iff_map_eq_zero _).2
      fun (v : EuclideanSpace ℝ (Fin (c i₁).dim)) hv => ?_
    by_contra hne
    have hu : (‖v‖⁻¹ : ℝ) • v ∈ sphere (0 : EuclideanSpace ℝ (Fin (c i₁).dim)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)
    have h1 := hk q hq _ hu
    have h0 : mfderiv (𝓡 (c i₁).dim) 𝓘(ℝ, E)
        ((fun y => D.map k ((c i₁).toSpaceTime (y, ⟨-a, hs i₁⟩))) ∘ (c' i₁).symm) q
        ((‖v‖⁻¹ : ℝ) • v) = 0 := by
      refine (map_smul (mfderiv (𝓡 (c i₁).dim) 𝓘(ℝ, E)
        ((fun y => D.map k ((c i₁).toSpaceTime (y, ⟨-a, hs i₁⟩))) ∘ (c' i₁).symm) q)
        (‖v‖⁻¹ : ℝ) v).trans ?_
      exact (congrArg (fun w => (‖v‖⁻¹ : ℝ) • w) hv).trans (smul_zero _)
    simp only [rowSliceMetricCoord, h0, map_zero] at h1
    exact absurd h1 (lt_irrefl _)
  -- the reads of the slice charts of `L'`
  have hKN : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn (e.continuousOn_symm.mono (hKU.trans hUe))
  filter_upwards [hσ.tendsto_atTop.eventually hsm, hσ.tendsto_atTop.eventually hinjk,
    hσ.tendsto_atTop.eventually (L'.exhausts _ hKN), hσ.tendsto_atTop.eventually hθK, hFgood]
    with j hjsm hjinj hjL hjθ hjF z hz
  have hzU := hKU hz
  have hTo : IsOpen (O ∩ ((c' i₁).target ∩
      (fun q => (c i₁).toSpaceTime ((c' i₁).symm q, ⟨-a, hs i₁⟩)) ⁻¹'
        D.domain (ψ₀ (ψ₁ j)))) :=
    hO.inter ((hιc i₁).isOpen_inter_preimage (c' i₁).open_target (D.domain_open _))
  have hFT : ∀ z' ∈ ball (e x) (r₀ / 2 / ((m : ℝ) + 1)), F j z' ∈ O ∩ ((c' i₁).target ∩
      (fun q => (c i₁).toSpaceTime ((c' i₁).symm q, ⟨-a, hs i₁⟩)) ⁻¹'
        D.domain (ψ₀ (ψ₁ j))) := by
    intro z' hz'
    refine ⟨hQO (hFmem j z'), hQt (hFmem j z'), ?_⟩
    change (c i₁).toSpaceTime ((c' i₁).symm (F j z'), ⟨-a, hs i₁⟩) ∈ D.domain (ψ₀ (ψ₁ j))
    rw [← (hjF z' hz').2]
    exact (hjθ _ ⟨z', hUB hz', rfl⟩).2.1
  have hFeq : ∀ z' ∈ ball (e x) (r₀ / 2 / ((m : ℝ) + 1)),
      ((fun y => D.map (ψ₀ (ψ₁ j)) ((c i₁).toSpaceTime (y, ⟨-a, hs i₁⟩))) ∘ (c' i₁).symm)
        (F j z') = (L'.chart (ψ₀ (ψ₁ j)) ∘ e.symm) z' := by
    intro z' hz'
    change D.map (ψ₀ (ψ₁ j)) ((c i₁).toSpaceTime ((c' i₁).symm (F j z'), ⟨-a, hs i₁⟩)) =
      L'.chart (ψ₀ (ψ₁ j)) (e.symm z')
    rw [← (hjF z' hz').2]
    exact ((hjθ _ ⟨z', hUB hz', rfl⟩).2.2).symm
  have hHs : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L'.chart (ψ₀ (ψ₁ j)) ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' L'.domain (ψ₀ (ψ₁ j))) :=
    (L'.chart_smooth _).comp ((contMDiffOn_symm_of_mem_maximalAtlas hem).mono
      inter_subset_left) fun _ hq => hq.2
  have hHo : IsOpen (e.target ∩ e.symm ⁻¹' L'.domain (ψ₀ (ψ₁ j))) :=
    e.isOpen_inter_preimage_symm (L'.domain_open _)
  refine ⟨contDiffAt_of_comp_eq_of_injOn ?_ (hjsm.contMDiffAt (hO.mem_nhds (hQO (hFmem j z))))
    (hHs.contMDiffAt (hHo.mem_nhds ⟨hUe hzU, hjL ⟨z, hz, rfl⟩⟩)) (hjinj _ (hFmem j z))
    (hTo.mem_nhds (hFT z hzU)) ?_ ?_, (hjF z hzU).2⟩
  · rw [finrank_euclideanSpace_fin]
    exact hdim i₁
  · intro p hp p' hp' hpp
    have h1 := D.injOn _ ((c i₁).toSpaceTime ((c' i₁).symm p, ⟨-a, hs i₁⟩)) hp.2.2
      ((c i₁).toSpaceTime ((c' i₁).symm p', ⟨-a, hs i₁⟩)) hp'.2.2 rfl hpp
    have h2 := congrArg Prod.fst ((c i₁).injective_toSpaceTime h1)
    exact (c' i₁).symm.injOn hp.2.1 hp'.2.1 h2
  · filter_upwards [isOpen_ball.mem_nhds hzU] with z' hz'
    exact ⟨hFT z' hz', hFeq z' hz'⟩

end RicciFlow.Bamler.Structure
