/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsChildren
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsStaticTransition
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Locality

/-! # Countable determination of the joint density field

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30.

`limitRowAlongWholeTestsDensityJoint` proves the frozen
`LimitRowAlongWholeTestsDensityJointStatement E` (`LimitRowAlongWholeTestsChildren.lean`).

*Tests.* The chart images `Ω(c, c')` of the chart regions of `ℛ*` are open subsets of the regular
part, which is second countable (`secondCountableTopology_regularPart_of_ordConnected`), so
countably many of them, `Ω(e_i)`, cover all (`TopologicalSpace.isOpen_iUnion_countable`). A test
`(i, m, p, n)` asks that the iterated derivatives of order `≤ p` of the difference of the density
read in `e_i` and its limit be `≤ 1/(n+1)` on the `m`-th compact `ldjExh` of an exhaustion of the
chart region of `e_i`.

(i) Along `κ`, the joint density field gives `C^∞` convergence on the compacta `ldjExh`.

(ii) Along the whole sequence, the tests give `C^∞` convergence on every region of `e_i`. Near a
point of the region of any chart `(c, c')`, `c` is related to some `e_i` by a static transition
(`regularChart_static_transition`), so the reads in `(c, c')` are those in `e_i` composed with the
smooth map `θ(σ, z) = (σ, e_i(χ(c'⁻¹ z)))`, for the stage maps and for the limit alike. On a small
ball of the region of `e_i` the stage reads are eventually smooth (the eventual smoothness of the
maps and of the kernel before the pole time, `KernelSmoothOn.contMDiffOn_fixed_pole`) and the limit
read is smooth (Theorem 9.12(d), `isConjugateHeatOn_regularPartConjugateDensity`), so
`MapCInfConvergenceOnCompacts.precomp` transfers the convergence, and
`MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact` globalizes it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Countable tests for `C^∞` convergence on an open set -/

section Tests

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The `m`-th compact of an exhaustion of `U`. -/
private def ldjExh (U : Set V) (m : ℕ) : Set V :=
  Metric.closedBall 0 m ∩ ⋂ y ∈ Uᶜ, {x | 1 / ((m : ℝ) + 1) ≤ dist x y}

omit [NormedSpace ℝ V] in
private theorem ldjExh_isCompact [ProperSpace V] (U : Set V) (m : ℕ) :
    IsCompact (ldjExh U m) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun _ _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

omit [NormedSpace ℝ V] in
private theorem ldjExh_subset (U : Set V) (m : ℕ) : ldjExh U m ⊆ U := by
  intro x hx
  by_contra h
  have h1 : 1 / ((m : ℝ) + 1) ≤ dist x x := mem_iInter₂.1 hx.2 x h
  rw [dist_self] at h1
  have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  linarith

omit [NormedSpace ℝ V] in
private theorem exists_subset_ldjExh {U : Set V} (hU : IsOpen U) {K : Set V} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ m, K ⊆ ldjExh U m := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge r
  refine ⟨max n m₁, fun x hx => ⟨?_, mem_iInter₂.2 fun y hy => ?_⟩⟩
  · exact Metric.closedBall_subset_closedBall (hm₁.trans (by exact_mod_cast le_max_right n m₁))
      (hr hx)
  · have hnm : (n : ℝ) + 1 ≤ ((max n m₁ : ℕ) : ℝ) + 1 := by
      have h := le_max_left n m₁
      exact_mod_cast Nat.add_le_add_right h 1
    have hle : 1 / (((max n m₁ : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hnm
    change 1 / (((max n m₁ : ℕ) : ℝ) + 1) ≤ dist x y
    refine le_of_not_gt fun h => hy (hδK (Metric.mem_cthickening_of_dist_le y x δ K hx ?_))
    rw [dist_comm]
    linarith

/-- The test `(m, p, n)` on `U`: the iterated derivatives of order `≤ p` of `Φ - Φinf` are
`≤ 1/(n+1)` on `ldjExh U m`. -/
private def ldjTest (U : Set V) (m p n : ℕ) (Φ Φinf : V → W) : Prop :=
  ∀ r ≤ p, ∀ x ∈ ldjExh U m, mapDerivNorm r Φ Φinf x ≤ 1 / ((n : ℝ) + 1)

private theorem eventually_ldjTest [ProperSpace V] {U : Set V} {Φ : ℕ → V → W} {Φinf : V → W}
    (h : MapCInfConvergenceOnCompacts U Φ Φinf) (m p n : ℕ) :
    ∀ᶠ k in atTop, ldjTest U m p n (Φ k) Φinf := by
  obtain ⟨k0, hk0⟩ := h _ (ldjExh_isCompact U m) (ldjExh_subset U m) p _
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  exact eventually_atTop.2 ⟨k0, fun k hk r hr x hx => hk0 k hk r hr x hx⟩

private theorem mapCInf_of_ldjTest {U : Set V} (hU : IsOpen U) {Φ : ℕ → V → W} {Φinf : V → W}
    (h : ∀ m p n, ∀ᶠ k in atTop, ldjTest U m p n (Φ k) Φinf) :
    MapCInfConvergenceOnCompacts U Φ Φinf := by
  intro K hK hKU p ε hε
  obtain ⟨m, hm⟩ := exists_subset_ldjExh hU hK hKU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (h m p n)
  exact ⟨k0, fun k hk r hr x hx => (hk0 k hk r hr x (hm hx)).trans hn.le⟩

/-- **Transfer of `C^∞` convergence through a smooth map**, when the maps are only eventually
smooth. -/
private theorem ldj_transfer [ProperSpace W] {D : Set V} {B : Set W} (hD : IsOpen D)
    (hB : IsOpen B) {θ : V → W} (hθ : ContDiffOn ℝ ∞ θ D) (hmap : MapsTo θ D B)
    {A : ℕ → W → ℝ} {Ainf : W → ℝ} (hA : MapCInfConvergenceOnCompacts B A Ainf)
    (hAc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) B) (hAinf : ContDiffOn ℝ ∞ Ainf B) :
    MapCInfConvergenceOnCompacts D (fun k x => A k (θ x)) (fun x => Ainf (θ x)) := by
  classical
  let A' : ℕ → W → ℝ := fun k => if ContDiffOn ℝ ∞ (A k) B then A k else Ainf
  have hA' : MapCInfConvergenceOnCompacts B A' Ainf :=
    hA.congr_eventually hB (hAc.mono fun k hk => by
      intro x _
      simp only [A', hk, ↓reduceIte]) (eqOn_refl _ _)
  have hA'c : ∀ k, ContDiffOn ℝ ∞ (A' k) B := by
    intro k
    by_cases hk : ContDiffOn ℝ ∞ (A k) B
    · simp only [A', hk, ↓reduceIte]
    · simp only [A', hk, ↓reduceIte]
      exact hAinf
  refine (hA'.precomp hD hB hθ hmap hA'c hAinf).congr_eventually hD
    (hAc.mono fun k hk => ?_) (eqOn_refl _ _)
  intro x _
  simp only [A', hk, ↓reduceIte]

end Tests

/-! ## Reads, chart images and the countable cover -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A regular chart together with a chart of its carrier. -/
private abbrev LdjCh {I : Set ℝ} (F : MetricFlow.{u} I) :=
  Σ c : F.RegularChart, OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))

open scoped Classical in
/-- The read `(σ, z) ↦ G σ (c(c'⁻¹ z, σ))` of a time-dependent space-time function, `0` off the
chart times. -/
private def ldjDite {I : Set ℝ} {F : MetricFlow.{u} I} (G : ℝ → F.SpaceTime → ℝ)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (q : ℝ × EuclideanSpace ℝ (Fin c.dim)) : ℝ :=
  if h : q.1 ∈ c.times then G q.1 (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) else 0

/-- The density read of a stage map. -/
private def ldjRead {Y : ℝ} (X : LimitRow.{u} E Y) {I : Set ℝ} {F : MetricFlow.{u} I}
    (f : F.SpaceTime → X.M) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  ldjDite (fun σ x => X.K X.p X.T (f x) (X.T + σ)) c c'

/-- The read of the limit density. -/
private def ldjLim (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0)
    (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  ldjDite (fun _ x => limitRowStarDensity R hR x) c c'

private theorem ldjDite_transfer {I : Set ℝ} {F : MetricFlow.{u} I} (G : ℝ → F.SpaceTime → ℝ)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (e : LdjCh F) {σ : ℝ} {z : EuclideanSpace ℝ (Fin c.dim)}
    {w : EuclideanSpace ℝ (Fin e.1.dim)} (h1 : σ ∈ c.times) (h2 : σ ∈ e.1.times)
    (hpt : e.1.toSpaceTime (e.2.symm w, ⟨σ, h2⟩) = c.toSpaceTime (c'.symm z, ⟨σ, h1⟩)) :
    ldjDite G c c' (σ, z) = ldjDite G e.1 e.2 (σ, w) := by
  unfold ldjDite
  dsimp only
  rw [dite_eq_left h1, dite_eq_left h2, hpt]

/-- The chart region over an open set of space-time is open. -/
private theorem ldj_isOpen_region₀ {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

/-- The chart image of the region of `e` over `S`. -/
private def ldjImg {I : Set ℝ} {F : MetricFlow.{u} I} (S : Set F.SpaceTime) (e : LdjCh F) :
    Set F.SpaceTime :=
  S ∩ e.1.toSpaceTime '' (e.2.source ×ˢ {t : e.1.times | (t : ℝ) ∈ interior e.1.times})

private theorem ldj_isOpen_img {I : Set ℝ} {F : MetricFlow.{u} I} {S : Set F.SpaceTime}
    (hS : IsOpen S) (e : LdjCh F) : IsOpen (ldjImg S e) :=
  hS.inter (e.1.isOpenEmbedding_toSpaceTime.isOpenMap _
    (e.2.open_source.prod (isOpen_interior.preimage continuous_subtype_val)))

private theorem ldj_mem_img {I : Set ℝ} {F : MetricFlow.{u} I} {S : Set F.SpaceTime}
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq : q ∈ lrstChartRegion₀ c c' S) :
    c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset hq.1⟩) ∈ ldjImg S ⟨c, c'⟩ :=
  ⟨hq.2.2 _, (c'.symm q.2, ⟨q.1, interior_subset hq.1⟩), ⟨c'.map_target hq.2.1, hq.1⟩, rfl⟩

/-- **The countable cover.** Countably many charts whose chart images cover the chart images
of all charts. -/
private theorem ldj_countable_cover {I : Set ℝ} {F : MetricFlow.{u} I}
    [SecondCountableTopology F.regularPart] {S : Set F.SpaceTime} (hS : IsOpen S)
    (hreg : S ⊆ F.regularPart) :
    ∃ g : ℕ → Option (LdjCh F),
      (∀ j e, g j = some e → e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier) ∧
      ∀ e : LdjCh F, e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier →
        ∀ x ∈ ldjImg S e, ∃ j e', g j = some e' ∧ x ∈ ldjImg S e' := by
  let ι := {e : LdjCh F // e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier}
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i : ι => (Subtype.val ⁻¹' ldjImg S i.1 : Set F.regularPart))
    (fun i => (ldj_isOpen_img hS i.1).preimage continuous_subtype_val)
  have : Countable T := hT.to_subtype
  obtain ⟨g₀, hg₀⟩ := exists_surjective_nat (Option T)
  refine ⟨fun j => (g₀ j).map fun i => i.1.1, ?_, ?_⟩
  · intro j e hj
    replace hj : (g₀ j).map (fun i => i.1.1) = some e := hj
    cases h0 : g₀ j with
    | none => simp [h0] at hj
    | some i =>
      rw [h0] at hj
      have hj' : i.1.1 = e := Option.some.inj hj
      subst hj'
      exact i.1.2
  · intro e he x hx
    have hmem : (⟨x, hreg hx.1⟩ : F.regularPart) ∈
        ⋃ i : ι, (Subtype.val ⁻¹' ldjImg S i.1 : Set F.regularPart) :=
      mem_iUnion.2 ⟨⟨e, he⟩, hx⟩
    rw [← hTU] at hmem
    obtain ⟨i, hiT, hi⟩ := mem_iUnion₂.1 hmem
    obtain ⟨j, hj⟩ := hg₀ (some ⟨i, hiT⟩)
    refine ⟨j, i.1, ?_, hi⟩
    change (g₀ j).map (fun i => i.1.1) = some i.1
    rw [hj]
    rfl

/-! ## Smoothness of the reads -/

/-- The stage density read is smooth where the space-time read of the map is smooth, at chart
times between the start of the row window and the pole time. -/
private theorem ldjRead_contDiffOn {Y : ℝ} (X : LimitRow.{u} E Y) {I : Set ℝ}
    {F : MetricFlow.{u} I} (f : F.SpaceTime → X.M) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {V : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hVt : ∀ q ∈ V, q.1 ∈ c.times)
    (hVs : ∀ q ∈ V, X.shiftStart < q.1 ∧ q.1 < 0)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (lrstRead f X.p c c') V) :
    ContDiffOn ℝ ∞ (ldjRead X f c c') V := by
  have hK := (X.kernel _ _ X.start_lt X.window).smooth
  have h1 := hK.contMDiffOn_fixed_pole le_rfl X.p
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (X.T + q.1, lrstRead f X.p c c' q)) V :=
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn.prodMk hf
  have hmaps : MapsTo
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (X.T + q.1, lrstRead f X.p c c' q)) V
      (Ico (splittingStart X.T X.tolerance 1) X.T ×ˢ univ) := by
    intro q hq
    have ha := (hVs q hq).1
    have hb := (hVs q hq).2
    rw [X.shiftStart_eq] at ha
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change splittingStart X.T X.tolerance 1 ≤ X.T + q.1
      linarith
    · change X.T + q.1 < X.T
      linarith
  rw [← contMDiffOn_iff_contDiffOn]
  refine (h1.comp h2 hmaps).congr fun q hq => ?_
  have h := hVt q hq
  simp only [ldjRead, ldjDite, lrstRead, lrstSliceRead, Function.comp_apply, h, ↓reduceDIte]

/-- The limit density read is smooth at the points of a chart region at negative times. -/
private theorem ldjLim_contDiffAt (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0)
    (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq1 : q.1 ∈ interior c.times) (hq0 : q.1 < 0)
    (hq2 : q.2 ∈ c'.target) : ContDiffAt ℝ ∞ (ldjLim R hR c c') q := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hτi : q.1 ∈ interior c.times ∩ Iio 0 := ⟨hq1, hq0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Iio) _ hτi
  have hin : ∀ r : ℝ, |r - q.1| < ε → r ∈ interior c.times ∩ Iio 0 := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  have hopen : ∀ r : ℝ, |r - q.1| < ε → r ∈ c.openTimes := fun r hr =>
    ⟨interior_subset (hin r hr).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
  have hJ : ∀ r : ℝ, |r - q.1| < ε → r ∈ R.times ∩ Iio 0 := fun r hr =>
    ⟨hmem r (hin r hr).2.le, (hin r hr).2⟩
  have h1 : |(q.1 - ε / 2) - q.1| < ε := by
    rw [show (q.1 - ε / 2) - q.1 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have h2 : |(q.1 + ε / 4) - q.1| < ε := by
    rw [show (q.1 + ε / 4) - q.1 = ε / 4 by ring, abs_of_pos (by linarith)]
    linarith
  have h3 : |(q.1 + ε / 2) - q.1| < ε := by
    rw [show (q.1 + ε / 2) - q.1 = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
    (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) c
    (q.1 - ε / 2) (q.1 + ε / 4) (hJ _ h1) (hopen _ h1) (hJ _ h2) (hopen _ h2)
    ⟨q.1 + ε / 2, hJ _ h3, hopen _ h3, by linarith⟩ (by linarith)
  have hw := hheat.jointSmooth.contMDiffAt (x := (q.1, c'.symm q.2))
    (prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem)
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2)) q :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hq2).comp q
        contDiff_snd.contMDiff.contMDiffAt)
  exact contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2)) q
      hw hg)

/-! ## The local transfer -/

/-- **The local transfer.** Near a point `q₀` of the region of `(c, c')`, whose chart point lies
in the chart image of `e`, convergence on the region of `e` gives convergence for the reads in
`(c, c')`. -/
private theorem ldj_local {Y a : ℝ} (Xs : ℕ → LimitRow.{u} E Y)
    (hXs : ∀ᶠ k in atTop, (Xs k).shiftStart < a)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0)
    (hTI : R.flow.TransitionsTimeIndependent) {S : Set R.flow.SpaceTime} (hSo : IsOpen S)
    (hSt : ∀ x ∈ S, (x.time : ℝ) ∈ Ioo a 0) (ψ : ∀ k, R.flow.SpaceTime → (Xs k).M)
    (hsm : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S → ∀ᶠ k in atTop,
      ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (ψ k) (Xs k).p c c') (lrstChartRegion₀ c c' K))
    (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq₀ : q₀ ∈ lrstChartRegion₀ c c' S)
    (e : LdjCh R.flow) (he : e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier)
    (hconv : MapCInfConvergenceOnCompacts (lrstChartRegion₀ e.1 e.2 S)
      (fun k => ldjRead (Xs k) (ψ k) e.1 e.2) (ldjLim R hR e.1 e.2))
    (hx₀ : c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, interior_subset hq₀.1⟩) ∈ ldjImg S e) :
    ∃ (W : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)))
      (g : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ),
      IsOpen W ∧ q₀ ∈ W ∧ MapCInfConvergenceOnCompacts W g (ldjLim R hR c c') ∧
      ∀ K, IsCompact K → K ⊆ lrstChartRegion₀ c c' S ∩ W →
        ∀ᶠ k in atTop, EqOn (ldjRead (Xs k) (ψ k) c c') (g k) K := by
  have htime : ∀ (c₁ : R.flow.RegularChart)
      (c₁' : OpenPartialHomeomorph c₁.Carrier (EuclideanSpace ℝ (Fin c₁.dim))) (q),
      q ∈ lrstChartRegion₀ c₁ c₁' S → q.1 ∈ Ioo a 0 :=
    fun c₁ c₁' q hq => hSt _ (hq.2.2 (interior_subset hq.1))
  obtain ⟨σ₀, z₀⟩ := q₀
  obtain ⟨hσint, hz₀, hxS⟩ := hq₀
  obtain ⟨-, ⟨y, ⟨σ₁, hσ₁⟩⟩, ⟨hysrc, hσ₁int⟩, hyx⟩ := hx₀
  have hσ : σ₁ = σ₀ := congrArg (fun x : R.flow.SpaceTime => (x.time : ℝ)) hyx
  subst σ₁
  obtain ⟨-, χ, U, O, hUo, hyU, hχy, hOo, hσO, hOc, hOe, hχd, hχ, -⟩ :=
    regularChart_static_transition hTI c e.1 hσint hσ₁int hyx.symm
  -- the smooth map `θ` on the open set `W`
  let θ : ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ × EuclideanSpace ℝ (Fin e.1.dim) :=
    fun q => (q.1, e.2 (χ (c'.symm q.2)))
  set Z1 : Set (EuclideanSpace ℝ (Fin c.dim)) := c'.target ∩ c'.symm ⁻¹' U with hZ1
  have hZ1o : IsOpen Z1 := c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hUo
  have hχc : ContinuousOn (fun z => χ (c'.symm z)) Z1 :=
    hχd.contMDiffOn.continuousOn.comp (c'.continuousOn_symm.mono inter_subset_left)
      (fun z hz => hz.2)
  set Z2 : Set (EuclideanSpace ℝ (Fin c.dim)) :=
    Z1 ∩ (fun z => χ (c'.symm z)) ⁻¹' e.2.source with hZ2
  have hZ2o : IsOpen Z2 := hχc.isOpen_inter_preimage hZ1o e.2.open_source
  set W : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := lrstChartRegion₀ c c' S ∩ O ×ˢ Z2 with hW
  have hWo : IsOpen W := (ldj_isOpen_region₀ c c' hSo).inter (hOo.prod hZ2o)
  have hθs : ContDiffOn ℝ ∞ θ W := by
    rintro ⟨σ, z⟩ ⟨-, -, ⟨hzt, hzU⟩, hzs⟩
    have h1 : ContMDiffAt (𝓡 c.dim) (𝓡 e.1.dim) ∞ (fun z => e.2 (χ (c'.symm z))) z :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hzs).comp z
        ((hχd.contMDiffOn.contMDiffAt (hUo.mem_nhds hzU)).comp z
          (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hzt))
    exact (contDiffAt_fst.prodMk
      ((contMDiffAt_iff_contDiffAt.1 h1).comp (σ, z) contDiffAt_snd)).contDiffWithinAt
  -- the reads in `(c, c')` are those in `e` composed with `θ`
  have hdite : ∀ G : ℝ → R.flow.SpaceTime → ℝ, ∀ q ∈ W,
      ldjDite G c c' q = ldjDite G e.1 e.2 (θ q) := by
    rintro G ⟨σ, z⟩ ⟨-, hσO', ⟨-, hzU⟩, hzs⟩
    have h1 : σ ∈ c.times := hOc hσO'
    have h2 : σ ∈ e.1.times := hOe hσO'
    refine ldjDite_transfer G c c' e h1 h2 ?_
    change e.1.toSpaceTime (e.2.symm (e.2 (χ (c'.symm z))), ⟨σ, h2⟩) = _
    rw [e.2.left_inv hzs]
    exact hχ _ hzU σ hσO' h1 h2
  -- a ball around `θ q₀` with compact closure in the region of `e`
  have hθq₀ : θ (σ₀, z₀) ∈ lrstChartRegion₀ e.1 e.2 S := by
    refine ⟨hσ₁int, ?_, fun h => ?_⟩
    · change e.2 (χ (c'.symm z₀)) ∈ e.2.target
      rw [hχy]
      exact e.2.map_source hysrc
    · change e.1.toSpaceTime (e.2.symm (e.2 (χ (c'.symm z₀))), ⟨σ₀, h⟩) ∈ S
      rw [hχy, e.2.left_inv hysrc, hyx]
      exact hxS _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (ldj_isOpen_region₀ e.1 e.2 hSo) _ hθq₀
  set B := Metric.ball (θ (σ₀, z₀)) (r / 2) with hB
  have hBcR : Metric.closedBall (θ (σ₀, z₀)) (r / 2) ⊆ lrstChartRegion₀ e.1 e.2 S :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hBR : B ⊆ lrstChartRegion₀ e.1 e.2 S := Metric.ball_subset_closedBall.trans hBcR
  -- eventual smoothness of the stage reads on `B`
  let x₀ := c.toSpaceTime (c'.symm z₀, ⟨σ₀, interior_subset hσint⟩)
  let Ksp := lrstRead (fun x : R.flow.SpaceTime => x) x₀ e.1 e.2 ''
    Metric.closedBall (θ (σ₀, z₀)) (r / 2)
  have hKc : IsCompact Ksp :=
    (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_lrstRead_id e.1 e.2 x₀).mono
      fun q hq => ⟨interior_subset (hBcR hq).1, (hBcR hq).2.1⟩)
  have hKS : Ksp ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff e.1 e.2 x₀ S q).1 (hBcR hq)).2.2
  have hBK : B ⊆ lrstChartRegion₀ e.1 e.2 Ksp := fun q hq =>
    (mem_lrstChartRegion₀_iff e.1 e.2 x₀ Ksp q).2 ⟨(hBR hq).1, (hBR hq).2.1,
      ⟨q, Metric.ball_subset_closedBall hq, rfl⟩⟩
  have hAc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (ldjRead (Xs k) (ψ k) e.1 e.2) B := by
    filter_upwards [hsm Ksp hKc hKS, hXs] with k hk hka
    refine ldjRead_contDiffOn (Xs k) (ψ k) e.1 e.2 (fun q hq => interior_subset (hBR hq).1)
      (fun q hq => ?_) ((hk e.1 e.2 he).mono hBK)
    have ht := htime e.1 e.2 q (hBR hq)
    exact ⟨hka.trans ht.1, ht.2⟩
  have hLc : ContDiffOn ℝ ∞ (ldjLim R hR e.1 e.2) B := fun q hq =>
    (ldjLim_contDiffAt R hR e.1 he (hBR hq).1 (htime e.1 e.2 q (hBR hq)).2
      (hBR hq).2.1).contDiffWithinAt
  -- the transfer
  set D := W ∩ θ ⁻¹' B with hD
  have hDo : IsOpen D := hθs.continuousOn.isOpen_inter_preimage hWo Metric.isOpen_ball
  have hT := ldj_transfer hDo Metric.isOpen_ball (hθs.mono inter_subset_left)
    (fun q hq => hq.2) (fun K hK hKB => hconv K hK (hKB.trans hBR)) hAc hLc
  have hq₀D : ((σ₀, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ D := by
    refine ⟨⟨⟨hσint, hz₀, hxS⟩, hσO, ⟨hz₀, hyU⟩, ?_⟩, Metric.mem_ball_self (half_pos hr)⟩
    change χ (c'.symm z₀) ∈ e.2.source
    rw [hχy]
    exact hysrc
  refine ⟨D, fun k q => ldjRead (Xs k) (ψ k) e.1 e.2 (θ q), hDo, hq₀D, ?_, ?_⟩
  · exact hT.congr hDo (fun _ _ _ => rfl) fun q hq => hdite _ q hq.1
  · intro K _ hK
    exact Eventually.of_forall fun k q hq => hdite _ q (hK hq).2.1

/-! ## The child -/

/-- The tests: `j = ⟨i, m, p, n⟩` is the test `(m, p, n)` on the region of the `i`-th chart of
the countable cover. -/
private def ldjTst {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0) (S : Set R.flow.SpaceTime)
    (g : ℕ → Option (LdjCh R.flow)) (j k : ℕ) (f : R.flow.SpaceTime → (Z (φ k)).M) : Prop :=
  (g j.unpair.1).elim True fun e =>
    ldjTest (lrstChartRegion₀ e.1 e.2 S) j.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.1
      j.unpair.2.unpair.2.unpair.2 (ldjRead (Z (φ k)) f e.1 e.2) (ldjLim R hR e.1 e.2)

/-- **Countable determination of the joint density field.** See the module docstring. -/
theorem limitRowAlongWholeTestsDensityJoint :
    LimitRowAlongWholeTestsDensityJointStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hR : R.times = Iic 0 := hZ.2.1
  set S := limitRowStar Z φ R C M a hI hIn hcompat with hSdef
  have hSo : IsOpen S := isOpen_limitRowStar hR hS hI hIn hcompat
  have hreg : S ⊆ R.flow.regularPart := limitRowStar_subset_regularPart hR hS hI hIn hcompat
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have : SecondCountableTopology R.flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected (F := R.flow)
      (by rw [hR]; exact ordConnected_Iic)
      (by rw [hR]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩)
  obtain ⟨g, hgat, hgcov⟩ := ldj_countable_cover hSo hreg
  refine ⟨ldjTst Z φ R hR S g, ?_, ?_⟩
  · -- (i) along `κ`, the joint density field passes every test
    intro κ _ ψ _ hdj j
    rcases hj : g j.unpair.1 with _ | e
    · exact Eventually.of_forall fun k => by
        unfold ldjTst
        rw [hj]
        trivial
    · filter_upwards [eventually_ldjTest (Φ := fun k => ldjRead (Z (φ (κ k))) (ψ k) e.1 e.2)
        (hdj e.1 e.2 (hgat _ _ hj)) j.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.1
        j.unpair.2.unpair.2.unpair.2] with k hk
      unfold ldjTst
      rw [hj]
      exact hk
  · -- (ii) along the whole sequence, passing every test gives the joint density field
    intro ψ hsm hpass c c' hc'
    have href : ∀ j e, g j = some e → MapCInfConvergenceOnCompacts (lrstChartRegion₀ e.1 e.2 S)
        (fun k => ldjRead (Z (φ k)) (ψ k) e.1 e.2) (ldjLim R hR e.1 e.2) := by
      intro j e hj
      refine mapCInf_of_ldjTest (ldj_isOpen_region₀ e.1 e.2 hSo) fun m p n => ?_
      filter_upwards [hpass (Nat.pair j (Nat.pair m (Nat.pair p n)))] with k hk
      unfold ldjTst at hk
      simp only [Nat.unpair_pair] at hk
      rw [hj] at hk
      exact hk
    have hXs : ∀ᶠ k in atTop, (Z (φ k)).shiftStart < a :=
      (eventually_ge_atTop M).mono fun k hk => by
        have h := hlt (k - M)
        rwa [Nat.sub_add_cancel hk] at h
    change MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' S)
      (fun k => ldjRead (Z (φ k)) (ψ k) c c') (ldjLim R hR c c')
    refine MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact
      (ldj_isOpen_region₀ c c' hSo) fun q₀ hq₀ => ?_
    obtain ⟨j, e, hj, hxe⟩ := hgcov ⟨c, c'⟩ hc' _ (ldj_mem_img c c' hq₀)
    exact ldj_local (fun k => Z (φ k)) hXs R hR hTI hSo (fun x hx => hx.1) ψ
      (fun K hK hKS => (hsm K hK hKS).mono fun _ hk => hk.2) c hc' hq₀ e (hgat _ _ hj)
      (href j e hj) hxe

end RicciFlow.Bamler.Structure
