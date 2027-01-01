/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FrontierGen
import RicciFlow.Bamler.Structure.Prop173ConeFiberPoints

/-! # Completeness of the limit fibers in Proposition 17.3, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (lines 7336–7345).

This file reduces the frozen `NSplitConeLinkCompletenessStatementGen E n` to one named
child, the general-`n` form of the floor-chord test (`NSplitConeFloorChordsStatementGen`).
It ports the four-dimensional assembly `twoSplitConeLinkCompleteness_of_children` and the
proved fiber-point child `twoSplitConeFiberPoints`, with `k = n - 2` split coordinates.

Proved here:

* `norm_le_card_succ_mul_of_forall_abs_le`: a coordinatewise bound in `ℝ^k`;
* `nSplitConeFiberPointsGen`: points of the exact selected fibers approach every point of the
  slice `u = α` of the cone product with `r > 0` (Brouwer's theorem in the transverse disk
  `{θ} × {r} × D(α, ε) ⊆ ℝ^k`, in place of the implicit function theorem; the charts only
  give `C⁰` convergence of the splitting coordinates);
* `nSplitConeLinkCompletenessGen_of_floorChords`: the target over the chord child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ## The child -/

/-- **Child (chord test from the curvature floor), dimension `n`.** Bamler III, proof of
`Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex`, lines 7336–7345: "for every `x' ∈ Σ∞`
with `f∞(x') < F` we have `r̃_Rm(x') ≥ σ(Y, F) > 0`. It follows that `Σ∞ ∩ {f∞ ≤ F}` is
complete ... thus it must be isometric to a disjoint union of copies of `ℝ²`"). As
`TwoSplitConeFloorChordsStatement` with `n - 2` coordinates: a uniform curvature-radius floor
`ρ` at chart points converging to each point of the ray `0 < r ≤ 1`, `u = α`, gives `2m`
periodic configurations in `ℝⁿ` whose one-step and two-step chord lengths tend to
`2 sin (h / 2)` and `2 sin h`, `h = ℓ / (2m)`.

Why true: in dimension four it is proved (`twoSplitConeFloorChords`, from the annulus charts
`twoSplitConeAnnulusCharts` and the buffered lower Lipschitz bound). That proof uses the
floor and the entropy noncollapsing of the rows to get nearly Euclidean normal charts of a
fixed physical radius (`exists_normal_chart_of_unit_curvature_volume`, valid in every
dimension), rescales the link circle at small cone radius into such a chart, and compares
chords on wedges through the polar developing map `(θ, r, u) ↦ (r cos θ, r sin θ, u)` into
`ℝ² × ℝ^{n-2} = ℝⁿ`. None of these steps uses `n = 4` beyond the size of the `u` factor. On
flat rows (`ℓ = 2π`) the conclusion holds with the chord lengths of a regular `2m`-gon; for
`ℓ < 2π` it holds because the floor hypothesis is unsatisfiable. It is not the target: its
conclusion is chord data, and the contradiction with `ℓ < 2π`
(`false_of_tendsto_cyclic_chords`) and the transfer of the floor from the fibers to the ray
are proved below. -/
def NSplitConeFloorChordsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : NSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (α : EuclideanSpace ℝ (Fin (n - 2))) (ρ : ℝ), 0 < ρ →
  (∀ p : NSplitConeModel (n - 2), 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = α →
    ∃ q : ℕ → NSplitConeModel (n - 2), Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
        (C.chart (φ i) (q i)) (t (C.subsequence (φ i)))) →
  ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → ℕ → EuclideanSpace ℝ (Fin n),
    (∀ i j, P i (j + 2 * m) = P i j) ∧
    (∀ j, Tendsto (fun i => ‖P i (j + 1) - P i j‖) atTop
      (𝓝 (2 * Real.sin (C.length / (2 * m) / 2)))) ∧
    (∀ j, Tendsto (fun i => ‖P i (j + 2) - P i j‖) atTop
      (𝓝 (2 * Real.sin (C.length / (2 * m)))))

/-! ## Fiber points near the slice -/

/-- A coordinatewise bound `|v j| ≤ c` in `ℝ^k` gives `‖v‖ ≤ (k + 1) c`. -/
theorem norm_le_card_succ_mul_of_forall_abs_le {k : ℕ} (v : EuclideanSpace ℝ (Fin k))
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, |v j| ≤ c) : ‖v‖ ≤ ((k : ℝ) + 1) * c := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : ‖v‖ ^ 2 ≤ (((k : ℝ) + 1) * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : Fin k, c ^ 2 := by
          gcongr with j
          exact (Real.norm_eq_abs _).trans_le (h j)
      _ = (k : ℝ) * c ^ 2 := by simp
      _ ≤ ((k : ℝ) + 1) ^ 2 * c ^ 2 := by gcongr; nlinarith
      _ = (((k : ℝ) + 1) * c) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Fiber points near the slice, `k` coordinates.** If along the subsequence `φ` the levels
converge to `α`, then every cone point `p` with `r > 0` and `u = α` is a limit of chart points
whose images lie on the exact selected fibers. Port of `twoSplitConeFiberPoints`. -/
theorem nSplitConeFiberPointsGen {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (hrows : NormalizedSplitRowsGen k A X δ y) {t : ℕ → ℝ}
    (ht : ∀ i, t i ∈ Icc (-2 : ℝ) (-1)) (C : NSplitConeLinkCharts X y t) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {a : ℕ → Fin k → ℝ} {α : EuclideanSpace ℝ (Fin k)}
    (hα : ∀ j, Tendsto (fun i => a (C.subsequence (φ i)) j) atTop (𝓝 (α j)))
    (p : NSplitConeModel k) (hr : 0 < p.2.1) (hu : p.2.2 = α) :
    ∃ q : ℕ → NSplitConeModel k, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      C.chart (φ i) (q i) ∈ splitFiber (y (C.subsequence (φ i))) (t (C.subsequence (φ i)))
        (a (C.subsequence (φ i))) := by
  refine exists_tendsto_eventually_of_forall_dist_le p (fun i q =>
    C.chart (φ i) q ∈ splitFiber (y (C.subsequence (φ i))) (t (C.subsequence (φ i)))
      (a (C.subsequence (φ i)))) ?_
  intro ε hε
  set ρ : ℝ := min (ε / 2) 1 with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) one_pos
  have hρε : 2 * ρ ≤ ε := by
    have := min_le_left (ε / 2) 1
    linarith
  set κ : ℝ := (k : ℝ) + 1 with hκdef
  have hκ : 0 < κ := by positivity
  set c : ℝ := ρ / (2 * κ) with hcdef
  have hc : 0 < c := by positivity
  have hκc : κ * c = ρ / 2 := by
    rw [hcdef]
    field_simp
  -- the transverse disk
  set e : EuclideanSpace ℝ (Fin k) → NSplitConeModel k := fun w => (p.1, p.2.1, w)
    with hedef
  have he : Continuous e := by
    simp only [hedef]
    fun_prop
  set K : Set (NSplitConeModel k) := e '' Metric.closedBall α 2 with hKdef
  have hK : IsCompact K := (isCompact_closedBall α 2).image he
  have hKsub : K ⊆ {p' | 0 < p'.2.1} := by
    rintro _ ⟨w, -, rfl⟩
    exact hr
  have hdom := hφ.tendsto_atTop.eventually (C.exhausts K hK hKsub)
  have hco := hφ.tendsto_atTop.eventually (C.coordinate_converges K hK hKsub c hc)
  have ha : ∀ᶠ i in atTop, ∀ j, dist (a (C.subsequence (φ i)) j) (α j) ≤ c :=
    eventually_all.mpr fun j => (hα j).eventually (Metric.closedBall_mem_nhds _ hc)
  filter_upwards [hdom, hco, ha] with i hdi hci hai
  set m := C.subsequence (φ i) with hmdef
  -- continuity of the splitting coordinates at the row time
  have htm : t m ∈ Icc (splittingStart 0 (δ m) 1) (splittingEnd 0 (δ m) 1) := by
    have hδ := hrows.tolerance_le m
    have hpos := hrows.tolerance_pos m
    have hinv : 4 ≤ (δ m)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos]
      linarith
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    exact ⟨by linarith [(ht m).1], by linarith [(ht m).2]⟩
  have hy : ∀ l : Fin k, Continuous (y m l (t m)) := fun l =>
    (splitting_component_contMDiff ((hrows.split m).smooth l) htm).continuous
  have hch : ContinuousOn (C.chart (φ i)) (C.openDomain (φ i)) :=
    (C.smooth (φ i)).continuousOn
  set cm : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (a m) with hcm
  set H : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun w => WithLp.toLp 2 (fun l => y m l (t m) (C.chart (φ i) (e w))) with hHdef
  have hcm0 : ‖cm - α‖ ≤ ρ / 2 := by
    rw [← hκc]
    refine norm_le_card_succ_mul_of_forall_abs_le _ hc.le fun l => ?_
    have := hai l
    rw [Real.dist_eq] at this
    simpa [hcm] using this
  have hsub : Metric.closedBall cm ρ ⊆ Metric.closedBall α 2 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have hρ1 : ρ ≤ 1 := min_le_right _ _
    calc ‖w - α‖ = ‖(w - cm) + (cm - α)‖ := by congr 1; abel
      _ ≤ ‖w - cm‖ + ‖cm - α‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hmapsK : MapsTo e (Metric.closedBall cm ρ) K := fun w hw =>
    mem_image_of_mem e (hsub hw)
  have hcont : ContinuousOn H (Metric.closedBall cm ρ) := by
    have hc' : ContinuousOn (fun w => C.chart (φ i) (e w)) (Metric.closedBall cm ρ) :=
      hch.comp he.continuousOn (hmapsK.mono_right hdi)
    have hpi : ContinuousOn (fun w => fun l => y m l (t m) (C.chart (φ i) (e w)))
        (Metric.closedBall cm ρ) :=
      continuousOn_pi.mpr fun l => (hy l).comp_continuousOn hc'
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn hpi
  have hnear : ∀ w ∈ Metric.closedBall cm ρ, ‖H w - w‖ ≤ ρ := by
    intro w hw
    have hb : ‖H w - w‖ ≤ ρ / 2 := by
      rw [← hκc]
      refine norm_le_card_succ_mul_of_forall_abs_le _ hc.le fun l => ?_
      have := hci (e w) (hmapsK hw) l
      simpa [hHdef, hedef] using this
    linarith
  obtain ⟨w, hw, hHw⟩ :=
    DifferentialGeometry.Topology.FixedPoint.exists_eq_center_of_norm_sub_le
      H hρ.le hcont hnear
  refine ⟨e w, ?_, ?_⟩
  · have hw0 : dist w α ≤ ε := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      rw [dist_eq_norm]
      calc ‖w - α‖ = ‖(w - cm) + (cm - α)‖ := by congr 1; abel
        _ ≤ ‖w - cm‖ + ‖cm - α‖ := norm_add_le _ _
        _ ≤ ε := by linarith
    have hp : p = (p.1, p.2.1, α) := by
      rw [← hu]
    rw [hp]
    simp only [hedef, Prod.dist_eq, dist_self, max_le_iff]
    exact ⟨hε.le, hε.le, hw0⟩
  · intro l
    exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v l) hHw

/-! ## Assembly -/

/-- **Completeness of the limit fibers, dimension `n`, over the chord child.** Port of
`twoSplitConeLinkCompleteness_of_children`: the levels subconverge to `α ∈ [-1, 1]^{n-2}`; the
fiber points (`nSplitConeFiberPointsGen`) carry the curvature floor on the potential sublevel
`{f ≤ F}` of the fibers to chart points converging to each point of the ray `0 < r ≤ 1`,
`u = α`; the chord child and `false_of_tendsto_cyclic_chords` then exclude `ℓ < 2π`. -/
theorem nSplitConeLinkCompletenessGen_of_floorChords (n : ℕ)
    (hChords : NSplitConeFloorChordsStatementGen.{u} E n) :
    NSplitConeLinkCompletenessStatementGen.{u} E n := by
  intro hdim hn A X δ y hrows t ht C a ha hfloor
  by_contra hlt
  rw [not_le] at hlt
  -- the levels subconverge
  set S : Set (Fin (n - 2) → ℝ) := Set.pi univ fun _ => Icc (-1 : ℝ) 1 with hSdef
  have hSc : IsClosed S := isClosed_set_pi fun _ _ => isClosed_Icc
  have hSb : Bornology.IsBounded S := (isCompact_univ_pi fun _ => isCompact_Icc).isBounded
  obtain ⟨α0, hα0, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hSb
    (x := fun m => a (C.subsequence m)) (fun m => fun j _ => ha _ j)
  rw [hSc.closure_eq] at hα0
  set α : EuclideanSpace ℝ (Fin (n - 2)) := WithLp.toLp 2 α0 with hαdef
  have hα : ∀ j, Tendsto (fun i => a (C.subsequence (φ i)) j) atTop (𝓝 (α j)) :=
    fun j => ((continuous_apply j).tendsto _).comp hlim
  have hK0 : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hαnorm : ‖α‖ ^ 2 ≤ ((n - 2 : ℕ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖α j‖ ^ 2 ≤ ∑ _j : Fin (n - 2), (1 : ℝ) := by
          gcongr with j
          have hj := hα0 j (mem_univ _)
          rw [Real.norm_eq_abs, sq_abs]
          change α0 j ^ 2 ≤ 1
          nlinarith [hj.1, hj.2]
      _ = ((n - 2 : ℕ) : ℝ) := by simp
  have hτ := C.age_pos
  -- the potential cutoff on the ray
  set F : ℝ := C.entropy + (((n - 2 : ℕ) : ℝ) + 1) / C.age + 1 with hFdef
  obtain ⟨ρ, hρ, hfl⟩ := hfloor F
  have hj : Tendsto (fun i => C.subsequence (φ i)) atTop atTop :=
    C.strictMono.tendsto_atTop.comp hφ.tendsto_atTop
  have hray : ∀ p : NSplitConeModel (n - 2), 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = α →
      ∃ q : ℕ → NSplitConeModel (n - 2), Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
        ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
          (C.chart (φ i) (q i)) (t (C.subsequence (φ i))) := by
    intro p hr hr1 hu
    obtain ⟨q, hq, hev⟩ := nSplitConeFiberPointsGen hrows ht C hφ hα p hr hu
    refine ⟨q, hq, ?_⟩
    set K : Set (NSplitConeModel (n - 2)) := Metric.closedBall p (p.2.1 / 2) with hKdef
    have hK : IsCompact K := isCompact_closedBall p _
    have hKsub : K ⊆ {p' | 0 < p'.2.1} := by
      intro p' hp'
      have hd : dist p' p ≤ p.2.1 / 2 := hp'
      have h1 : dist p'.2.1 p.2.1 ≤ dist p' p := by
        rw [Prod.dist_eq (x := p') (y := p)]
        refine le_trans ?_ (le_max_right _ _)
        rw [Prod.dist_eq (x := p'.2) (y := p.2)]
        exact le_max_left _ _
      rw [Real.dist_eq] at h1
      change 0 < p'.2.1
      have := (abs_le.mp (h1.trans hd)).1
      linarith
    have hpot := C.potential_converges K hK hKsub (1 / 2) (by norm_num)
    have hpot' := hφ.tendsto_atTop.eventually hpot
    have hqK : ∀ᶠ i in atTop, q i ∈ K := hq.eventually
      (Metric.closedBall_mem_nhds p (by positivity))
    have hcont : Continuous
        (nSplitConePotential C.entropy C.age : NSplitConeModel (n - 2) → ℝ) := by
      unfold nSplitConePotential
      fun_prop
    have hmod : ∀ᶠ i in atTop, nSplitConePotential C.entropy C.age (q i) <
        nSplitConePotential C.entropy C.age p + 1 / 2 :=
      ((hcont.tendsto p).comp hq).eventually (gt_mem_nhds (by linarith))
    have hpF : nSplitConePotential C.entropy C.age p + 1 / 2 + 1 / 2 ≤ F := by
      have hnum : p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 ≤ ((n - 2 : ℕ) : ℝ) + 1 := by
        rw [hu]
        nlinarith
      have hnn : 0 ≤ p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 := by positivity
      have : (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * C.age) ≤ (((n - 2 : ℕ) : ℝ) + 1) / C.age := by
        rw [div_le_div_iff₀ (by positivity) hτ]
        nlinarith
      simp only [nSplitConePotential, hFdef]
      linarith
    filter_upwards [hj.eventually hfl, hev, hpot', hqK, hmod] with i hfi hevi hpi hqi hmi
    refine hfi _ hevi ?_
    have := (abs_le.mp (hpi (q i) hqi)).2
    linarith
  obtain ⟨m, hm, P, hper, hone, htwo⟩ :=
    hChords hdim hn A X δ y hrows t ht C φ hφ α ρ hρ hray
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hℓ := C.length_pos
  refine false_of_tendsto_cyclic_chords m hm (h := C.length / (2 * m)) (by positivity) ?_
    P hper hone htwo
  rw [show (m : ℝ) * (C.length / (2 * m)) = C.length / 2 by field_simp]
  linarith

end RicciFlow.Bamler.Structure
