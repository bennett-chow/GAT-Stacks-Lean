/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialWindow
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothClosedSets
import RicciFlow.Analysis.Calculus.Compactness.CanonicalSmoothConvergence
import RicciFlow.Analysis.Calculus.Compactness.SmoothConvergenceLocality

/-! # The time-window convergence child of the radial limit identities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). The child
`RadialWindowConvergenceStatement` of `ConeLimitRadialWindow.lean` is closed here over
two named analytic children:

* `RadialWindowPotentialBoundsStatement`: around every relatively compact open chart
  set `U` there is a time window `(-η, η)` on which the pulled back conjugate kernel
  potentials `f_i(t_i + σ)` are eventually smooth, with uniform bounds for every
  derivative on every compact set (conjugate heat equation, mean value inequality,
  lower density bound at `σ = 0`, parabolic interior estimates).
* `RadialWindowCoordinateBoundsStatement`: the same for the splitting coordinates
  `y_i(t_i + σ)` (heat equation, Gram bound, Poincaré, interior estimates).

Proved here: the restriction of the static limit's metric convergence to a window
around the closure of a relatively compact neighbourhood (`L.metric_converges` is
pointwise in the set), the Arzelà–Ascoli extraction of one common subsequence with
smooth limits on an open set (`exists_common_smooth_limits_of_bounds`), the
identification of the limits at `σ = 0` with the slice data of `L`, and the assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff Topology ENNReal BigOperators NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Extraction on an open set -/

section Extraction
variable {κ V : Type*} [Countable κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Compact smooth convergence is unchanged by changing the limit on the open set. -/
theorem mapCInfConvergenceOnCompacts_congr_limit {U : Set V} (hU : IsOpen U)
    {Φ : ℕ → V → ℝ} {g g' : V → ℝ} (h : MapCInfConvergenceOnCompacts U Φ g)
    (hg : EqOn g' g U) : MapCInfConvergenceOnCompacts U Φ g' :=
  h.congr_eventually_germ (fun _ _ _ => Eventually.of_forall (fun _ _ _ => EventuallyEq.rfl))
    (fun _ hz => eventually_of_mem (hU.mem_nhds hz) hg)

omit [FiniteDimensional ℝ V] in
/-- Pointwise convergence from `C^0` convergence at a point. -/
theorem tendsto_of_mapCInfConvergenceOnCompacts {U : Set V} {Φ : ℕ → V → ℝ} {g : V → ℝ}
    (h : MapCInfConvergenceOnCompacts U Φ g) {x : V} (hx : x ∈ U) :
    Tendsto (fun n => Φ n x) atTop (𝓝 (g x)) :=
  (tendstoUniformlyOn_of_cPConvergence
    (h {x} isCompact_singleton (singleton_subset_iff.mpr hx) 0)).tendsto_at rfl

/-- **Arzelà–Ascoli on an open set.** A countable family of sequences, eventually smooth
on an open set `W` of a finite-dimensional space, with eventual uniform bounds for every
derivative on every compact subset, has one common subsequence converging in `C^∞` on
the compact subsets of `W` to smooth limits. -/
theorem exists_common_smooth_limits_of_bounds {W : Set V} (hW : IsOpen W)
    (f : κ → ℕ → V → ℝ) (hf : ∀ a, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f a n) W)
    (hbound : ∀ a, ∀ Q, IsCompact Q → Q ⊆ W → ∀ m, ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ Q, ‖iteratedFDeriv ℝ m (f a n) x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : κ → V → ℝ, ∀ a,
      ContDiffOn ℝ ∞ (g a) W ∧ MapCInfConvergenceOnCompacts W (fun n => f a (φ n)) (g a) := by
  classical
  let B := {p : V × ℝ // 0 < p.2 ∧ closedBall p.1 p.2 ⊆ W}
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : B => ball p.1.1 p.1.2) (fun _ => isOpen_ball)
  have hcov : W ⊆ ⋃ p ∈ T, ball p.1.1 p.1.2 := by
    intro x hx
    rw [hTU]
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW x hx
    refine mem_iUnion.mpr ⟨⟨(x, ε / 2), half_pos hε,
      (closedBall_subset_ball (half_lt_self hε)).trans hεW⟩, mem_ball_self (half_pos hε)⟩
  have : Countable T := hTc.to_subtype
  let Q : T → Set V := fun j => closedBall j.1.1.1 j.1.1.2
  have hr (j : T) : j.1.1.2 ≠ 0 := j.1.2.1.ne'
  have hQW (j : T) : Q j ⊆ W := j.1.2.2
  have hQu (j : T) : UniqueDiffOn ℝ (Q j) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ (hr j)]; exact nonempty_ball.mpr j.1.2.1)
  obtain ⟨φ, u, hφ, hu⟩ := exists_common_smooth_closed_set_limits
    (fun i : κ × T => Q i.2) (fun i => Q i.2) (fun i => hQu i.2)
    (fun i => convex_closedBall _ _) (fun i => isCompact_closedBall _ _)
    (fun i => hQu i.2) (fun _ => Subset.rfl)
    (fun i => by
      change closure (interior (closedBall _ _)) = closedBall _ _
      rw [interior_closedBall _ (hr i.2), closure_ball _ (hr i.2)])
    (fun i => f i.1)
    (fun i => (hf i.1).mono (fun _ hn => hn.mono (hQW i.2)))
    (fun i m => by
      obtain ⟨C, hC⟩ := hbound i.1 (Q i.2) (isCompact_closedBall _ _) (hQW i.2) m
      refine ⟨C.toNNReal, ?_⟩
      filter_upwards [hC, hf i.1] with n hn hsm x hx
      have hxW := hQW i.2 hx
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (hQu i.2)
        ((hsm.contDiffAt (hW.mem_nhds hxW)).of_le (by exact_mod_cast le_top)) hx]
      exact (hn x hx).trans (Real.le_coe_toNNReal C))
  let g : κ → V → ℝ := fun a x => limUnder atTop (fun n => f a (φ n) x)
  have heq (a : κ) (j : T) : EqOn (g a) (u (a, j)) (Q j) :=
    fun x hx => ((hu (a, j)).2.1.tendsto_at hx).limUnder_eq
  have hgQ (a : κ) (j : T) : ContDiffOn ℝ ∞ (g a) (Q j) :=
    (hu (a, j)).1.congr (heq a j)
  refine ⟨φ, hφ, g, fun a => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcov hx)
    have hn : Q ⟨j, hj⟩ ∈ 𝓝 x :=
      mem_of_superset (isOpen_ball.mem_nhds hxj) ball_subset_closedBall
    exact ((hgQ a ⟨j, hj⟩).contDiffAt hn).contDiffWithinAt
  · refine mapCInfConvergenceOnCompacts_of_open_cover W (fun j : T => ball j.1.1.1 j.1.1.2)
      (fun _ => isOpen_ball) (fun x hx => ?_) _ _ (fun j => ?_)
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
    · have h := mapCInfConvergenceOnCompacts_interior_of_within_jets (Q j)
        (fun n => f a (φ n)) (g a)
        (hφ.tendsto_atTop.eventually ((hf a).mono (fun _ hn => hn.mono (hQW j))))
        (hgQ a j) (fun q => ((hu (a, j)).2.2 q).congr_right
          (fun x hx => (iteratedFDerivWithin_congr (heq a j) hx q).symm))
      rwa [interior_closedBall _ (hr j)] at h

end Extraction

/-! ## The window sequences and the two analytic children -/

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A sequence of functions on a set `W` is eventually smooth there, with eventual
uniform bounds for every derivative on every compact subset of `W`. -/
def EventuallySmoothBoundedOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Set V) (F : ℕ → V → ℝ) : Prop :=
  (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) W) ∧
    ∀ Q, IsCompact Q → Q ⊆ W → ∀ m, ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ Q, ‖iteratedFDeriv ℝ m (F n) x‖ ≤ C

/-- Eventual smooth bounds restrict to subsets. -/
theorem EventuallySmoothBoundedOn.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W W' : Set V} {F : ℕ → V → ℝ} (h : EventuallySmoothBoundedOn W F) (hW : W' ⊆ W) :
    EventuallySmoothBoundedOn W' F :=
  ⟨h.1.mono (fun _ hn => hn.mono hW), fun Q hQ hQW m => h.2 Q hQ (hQW.trans hW) m⟩

/-- The pulled back conjugate kernel potential `f_i(t_i + σ)` of the static split limit,
read in a chart `c` of the limit: `(σ, z) ↦ f_i(t_i + σ, φ_i(c⁻¹ z))`. -/
def radialWindowPotentialSeq {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))) (i : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
    (t (L.subsequence i) + p.1) (X (L.subsequence i)).time
    (X (L.subsequence i)).data.basepoint (L.chart i (c.symm p.2))

/-- The pulled back splitting coordinate `y_i(t_i + σ)` read in a chart of the limit. -/
def radialWindowCoordinateSeq {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))) (a : Fin k) (i : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  y (L.subsequence i) a (t (L.subsequence i) + p.1) (L.chart i (c.symm p.2))

/-- **Child (potential estimates).** Around every relatively compact open set `U` of a
chart of a static split limit there is a time window on which the pulled back conjugate
kernel potentials are eventually smooth with uniform bounds for every derivative on every
compact set. (The window lies in the regular kernel slab and the splitting band; the
density `(4πτ)^{-2} e^{-f}` solves the conjugate heat equation with mass one on a
cylinder of converging geometry; the mean value inequality bounds it above, its
positive limit at `σ = 0` and the time derivative bound give a lower bound for small
`η`; parabolic interior estimates bound every derivative.) -/
def RadialWindowPotentialBoundsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ c.target →
  ∃ η : ℝ, 0 < η ∧
    EventuallySmoothBoundedOn (Ioo (-η) η ×ˢ U) (radialWindowPotentialSeq L c)

/-- **Child (coordinate estimates).** The same for the splitting coordinates. (The
window lies in the splitting band, where each `y_a` solves the heat equation; the Gram
bound and the conjugate Poincaré inequality bound `∫∫ |∇y|² dν` and `∫∫ y² dν`; the
local lower density bound turns these into local `L²` bounds; parabolic interior
estimates bound every derivative.) -/
def RadialWindowCoordinateBoundsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ c.target →
  ∃ η : ℝ, 0 < η ∧ ∀ a : Fin k,
    EventuallySmoothBoundedOn (Ioo (-η) η ×ˢ U) (radialWindowCoordinateSeq L c a)

/-! ## Assembly -/

/-- **Time-window convergence**, closed over the two analytic children. -/
theorem radialWindowConvergence_of_children {k : ℕ}
    (hP : RadialWindowPotentialBoundsStatement.{u} E k)
    (hY : RadialWindowCoordinateBoundsStatement.{u} E k) :
    RadialWindowConvergenceStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L c hc K hK hKc
  obtain ⟨U, hUo, hKU, hUc, hUcpt⟩ :=
    exists_open_between_and_isCompact_closure hK c.open_target hKc
  have hUt : U ⊆ c.target := subset_closure.trans hUc
  obtain ⟨η₀, hη₀, hmet⟩ := L.metric_converges c hc (closure U) hUc hUcpt
  obtain ⟨ηf, hηf, hPf⟩ := hP hdim A X δ y hrows hself t hage L c hc U hUo hUcpt hUc
  obtain ⟨ηy, hηy, hYy⟩ := hY hdim A X δ y hrows hself t hage L c hc U hUo hUcpt hUc
  let η : ℝ := min (min ηf ηy) (min η₀ (1 / 2))
  have hη : 0 < η := lt_min (lt_min hηf hηy) (lt_min hη₀ (by norm_num))
  have hηf' : η ≤ ηf := (min_le_left _ _).trans (min_le_left _ _)
  have hηy' : η ≤ ηy := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀' : η ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hηh : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let W : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := Ioo (-η) η ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hUo
  have hWsub {η' : ℝ} (h : η ≤ η') : W ⊆ Ioo (-η') η' ×ˢ U :=
    prod_mono (Ioo_subset_Ioo (neg_le_neg h) h) Subset.rfl
  let F : Option (Fin k) → ℕ → ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun o =>
    o.elim (radialWindowPotentialSeq L c) (fun a => radialWindowCoordinateSeq L c a)
  have hFb (o : Option (Fin k)) : EventuallySmoothBoundedOn W (F o) := by
    cases o with
    | none => exact hPf.mono (hWsub hηf')
    | some a => exact (hYy a).mono (hWsub hηy')
  obtain ⟨φ, hφ, g, hg⟩ := exists_common_smooth_limits_of_bounds hW F
    (fun o => (hFb o).1) (fun o => (hFb o).2)
  have h0W {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ U) : ((0 : ℝ), z) ∈ W :=
    ⟨⟨neg_lt_zero.mpr hη, hη⟩, hz⟩
  have hidP {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ U) :
      g none (0, z) = L.potential (c.symm z) := by
    have h1 := tendsto_of_mapCInfConvergenceOnCompacts (hg none).2 (h0W hz)
    have h2 := (tendsto_of_mapCInfConvergenceOnCompacts (L.potential_converges c hc)
      (hUt hz)).comp hφ.tendsto_atTop
    refine tendsto_nhds_unique h1 ?_
    simpa only [F, Option.elim, radialWindowPotentialSeq, add_zero, Function.comp_def]
      using h2
  have hidY (a : Fin k) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ U) :
      g (some a) (0, z) = L.coordinate a (c.symm z) := by
    have h1 := tendsto_of_mapCInfConvergenceOnCompacts (hg (some a)).2 (h0W hz)
    have h2 := (tendsto_of_mapCInfConvergenceOnCompacts (L.coordinate_converges a c hc)
      (hUt hz)).comp hφ.tendsto_atTop
    refine tendsto_nhds_unique h1 ?_
    simpa only [F, Option.elim, radialWindowCoordinateSeq, add_zero, Function.comp_def]
      using h2
  let P : ℝ → L.Limit → ℝ := fun σ x => if σ = 0 then L.potential x else g none (σ, c x)
  let Y : Fin k → ℝ → L.Limit → ℝ := fun a σ x =>
    if σ = 0 then L.coordinate a x else g (some a) (σ, c x)
  have heqP : EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => P p.1 (c.symm p.2)) (g none) W := by
    rintro ⟨σ, z⟩ ⟨-, hz⟩
    by_cases h0 : σ = 0
    · subst h0
      simp only [P, ite_true]
      exact (hidP hz).symm
    · simp only [P, h0, ite_false, c.right_inv (hUt hz)]
  have heqY (a : Fin k) : EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => Y a p.1 (c.symm p.2))
      (g (some a)) W := by
    rintro ⟨σ, z⟩ ⟨-, hz⟩
    by_cases h0 : σ = 0
    · subst h0
      simp only [Y, ite_true]
      exact (hidY a hz).symm
    · simp only [Y, h0, ite_false, c.right_inv (hUt hz)]
  refine ⟨{
    subsequence := φ
    strictMono := hφ
    width := η
    width_pos := hη
    width_le := hηh
    nbhd := U
    nbhd_open := hUo
    subset_nbhd := hKU
    nbhd_subset := hUt
    potential := P
    coordinate := Y
    potential_zero := by funext x; simp only [P, ite_true]
    coordinate_zero := fun a => by funext x; simp only [Y, ite_true]
    potential_smooth := (hg none).1.congr heqP
    coordinate_smooth := fun a => (hg (some a)).1.congr (heqY a)
    metric_converges := fun K' hK'U _ p => ((hmet p).mono_set (prod_mono
      (Icc_subset_Icc (neg_le_neg hη₀') hη₀') (prod_mono (hK'U.trans subset_closure)
        Subset.rfl))).comp_subseq hφ
    potential_converges := mapCInfConvergenceOnCompacts_congr_limit hW (hg none).2 heqP
    coordinate_converges := fun a =>
      mapCInfConvergenceOnCompacts_congr_limit hW (hg (some a)).2 (heqY a) }⟩

end RicciFlow.Bamler.Structure
