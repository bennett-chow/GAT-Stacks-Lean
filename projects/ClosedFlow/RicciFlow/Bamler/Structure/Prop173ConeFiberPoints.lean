/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeCompleteness
import DifferentialGeometry.Topology.FixedPoint.NearIdentityHitsCenter

/-! # Fiber points near the slice in Proposition 17.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (~7332), and
the project notes, "Small annuli on the selected fibers".

Proof of the frozen `TwoSplitConeFiberPointsStatement`. The charts only give `C⁰`
convergence of the splitting coordinates, so instead of the implicit function theorem we
use Brouwer's fixed-point theorem (the foundation's
`DifferentialGeometry.Topology.FixedPoint.exists_eq_center_of_norm_sub_le`) on the
transverse disk `{θ} × {r} × D` of the cone product, identified with a disk in `ℂ`: the
coordinate map moves the points of a small disk around the selected levels by less than
the radius, so it hits the levels. A diagonal choice then gives points converging to `p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Diagonal choice: if for every `ε > 0` eventually some point within `ε` of `p`
satisfies `P i`, then a sequence converging to `p` eventually satisfies `P i`. -/
theorem exists_tendsto_eventually_of_forall_dist_le {Y : Type*} [PseudoMetricSpace Y]
    (p : Y) (P : ℕ → Y → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ q, dist q p ≤ ε ∧ P i q) :
    ∃ q : ℕ → Y, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop, P i (q i) := by
  classical
  set S : ℕ → Set Y := fun i => {q | P i q} with hSdef
  have hinf : Tendsto (fun i => Metric.infDist p (S i)) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro c hc
      exact Eventually.of_forall fun i => hc.trans_le Metric.infDist_nonneg
    · intro c hc
      filter_upwards [h (c / 2) (by positivity)] with i hi
      obtain ⟨q, hq, hPq⟩ := hi
      calc Metric.infDist p (S i) ≤ dist p q := Metric.infDist_le_dist_of_mem hPq
        _ ≤ c / 2 := by rw [dist_comm]; exact hq
        _ < c := by linarith
  have hne : ∀ᶠ i in atTop, (S i).Nonempty :=
    (h 1 one_pos).mono fun i hi => by
      obtain ⟨q, -, hq⟩ := hi
      exact ⟨q, hq⟩
  have hsel : ∀ i : ℕ, ∃ q, (S i).Nonempty →
      q ∈ S i ∧ dist p q < Metric.infDist p (S i) + 1 / ((i : ℝ) + 1) := by
    intro i
    by_cases hi : (S i).Nonempty
    · obtain ⟨q, hq, hd⟩ := (Metric.infDist_lt_iff hi).mp
        (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
      exact ⟨q, fun _ => ⟨hq, hd⟩⟩
    · exact ⟨p, fun h' => absurd h' hi⟩
  choose q hq using hsel
  refine ⟨q, ?_, hne.mono fun i hi => (hq i hi).1⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hb : Tendsto (fun i : ℕ => Metric.infDist p (S i) + 1 / ((i : ℝ) + 1)) atTop
      (𝓝 0) := by
    simpa using hinf.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ hb
  filter_upwards [hne] with i hi
  rw [dist_comm]
  exact (hq i hi).2.le

/-- **Fiber points near the slice.** -/
theorem twoSplitConeFiberPoints : TwoSplitConeFiberPointsStatement.{u} E := by
  intro hdim A X δ y hrows t ht C φ hφ a b α β hα hβ p hr hu
  refine exists_tendsto_eventually_of_forall_dist_le p (fun i q =>
    y (C.subsequence (φ i)) 0 (t (C.subsequence (φ i))) (C.chart (φ i) q) =
        a (C.subsequence (φ i)) ∧
      y (C.subsequence (φ i)) 1 (t (C.subsequence (φ i))) (C.chart (φ i) q) =
        b (C.subsequence (φ i))) ?_
  intro ε hε
  set ρ : ℝ := min (ε / 2) 1 with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) one_pos
  have hρε : 2 * ρ ≤ ε := by
    have := min_le_left (ε / 2) 1
    linarith
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  -- the transverse disk
  set c0 : ℂ := ⟨α, β⟩ with hc0
  set e : ℂ → TwoSplitConeModel := fun w => (p.1, p.2.1, w.re, w.im) with hedef
  have he : Continuous e := by
    simp only [hedef]
    fun_prop
  set K : Set TwoSplitConeModel := e '' Metric.closedBall c0 2 with hKdef
  have hK : IsCompact K := (isCompact_closedBall c0 2).image he
  have hKsub : K ⊆ {p' | 0 < p'.2.1} := by
    rintro _ ⟨w, -, rfl⟩
    exact hr
  have hj : Tendsto (fun i => C.subsequence (φ i)) atTop atTop :=
    C.strictMono.tendsto_atTop.comp hφ.tendsto_atTop
  have hdom := hφ.tendsto_atTop.eventually (C.exhausts K hK hKsub)
  have hco := hφ.tendsto_atTop.eventually (C.coordinate_converges K hK hKsub (ρ / 2)
    (by positivity))
  have ha := hα.eventually (Metric.closedBall_mem_nhds α (half_pos hρ))
  have hb := hβ.eventually (Metric.closedBall_mem_nhds β (half_pos hρ))
  filter_upwards [hdom, hco, ha, hb] with i hdi hci hai hbi
  set j := C.subsequence (φ i) with hjdef
  -- continuity of the splitting coordinates at the row time
  have htj : t j ∈ Icc (splittingStart 0 (δ j) 1) (splittingEnd 0 (δ j) 1) := by
    have hδ := hrows.tolerance_le j
    have hpos := hrows.tolerance_pos j
    have hinv : 4 ≤ (δ j)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos]
      linarith
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    exact ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩
  have hy : ∀ k : Fin 2, Continuous (y j k (t j)) := fun k =>
    (splitting_component_contMDiff ((hrows.split j).smooth k) htj).continuous
  have hch : ContinuousOn (C.chart (φ i)) (C.openDomain (φ i)) :=
    (C.smooth (φ i)).continuousOn
  set cj : ℂ := ⟨a j, b j⟩ with hcj
  set H : ℂ → ℂ := fun w => (y j 0 (t j) (C.chart (φ i) (e w)) : ℂ) +
    (y j 1 (t j) (C.chart (φ i) (e w)) : ℂ) * Complex.I with hHdef
  have hHre : ∀ w, (H w).re = y j 0 (t j) (C.chart (φ i) (e w)) := fun w => by
    simp [hHdef]
  have hHim : ∀ w, (H w).im = y j 1 (t j) (C.chart (φ i) (e w)) := fun w => by
    simp [hHdef]
  have hcj0 : ‖cj - c0‖ ≤ ρ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |a j - α| ≤ ρ / 2 := by
      rw [← Real.dist_eq]
      exact hai
    have h2 : |b j - β| ≤ ρ / 2 := by
      rw [← Real.dist_eq]
      exact hbi
    simp only [hcj, hc0, Complex.sub_re, Complex.sub_im]
    linarith
  have hsub : Metric.closedBall cj ρ ⊆ Metric.closedBall c0 2 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    calc ‖w - c0‖ = ‖(w - cj) + (cj - c0)‖ := by congr 1; ring
      _ ≤ ‖w - cj‖ + ‖cj - c0‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hmapsK : MapsTo e (Metric.closedBall cj ρ) K := fun w hw =>
    mem_image_of_mem e (hsub hw)
  have hcont : ContinuousOn H (Metric.closedBall cj ρ) := by
    have hc : ContinuousOn (fun w => C.chart (φ i) (e w)) (Metric.closedBall cj ρ) :=
      hch.comp he.continuousOn (hmapsK.mono_right hdi)
    have h0 := (hy 0).comp_continuousOn hc
    have h1 := (hy 1).comp_continuousOn hc
    simp only [hHdef]
    exact (Complex.continuous_ofReal.comp_continuousOn h0).add
      ((Complex.continuous_ofReal.comp_continuousOn h1).mul continuousOn_const)
  have hnear : ∀ w ∈ Metric.closedBall cj ρ, ‖H w - w‖ ≤ ρ := by
    intro w hw
    obtain ⟨h0, h1⟩ := hci (e w) (hmapsK hw)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, hHre, hHim]
    simp only [hedef] at h0 h1
    linarith
  obtain ⟨w, hw, hHw⟩ := DifferentialGeometry.Topology.FixedPoint.exists_eq_center_of_norm_sub_le
    H hρ.le hcont hnear
  refine ⟨e w, ?_, ?_⟩
  · have hw0 : ‖w - c0‖ ≤ 2 * ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      calc ‖w - c0‖ = ‖(w - cj) + (cj - c0)‖ := by congr 1; ring
        _ ≤ ‖w - cj‖ + ‖cj - c0‖ := norm_add_le _ _
        _ ≤ 2 * ρ := by linarith
    have hre : |w.re - α| ≤ ‖w - c0‖ := by
      have := Complex.abs_re_le_norm (w - c0)
      simpa [hc0] using this
    have him : |w.im - β| ≤ ‖w - c0‖ := by
      have := Complex.abs_im_le_norm (w - c0)
      simpa [hc0] using this
    have hp : p = (p.1, p.2.1, α, β) := by
      rw [← hu]
    rw [hp]
    simp only [hedef, Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff]
    exact ⟨hε.le, hε.le, by linarith, by linarith⟩
  · have h1 := congrArg Complex.re hHw
    have h2 := congrArg Complex.im hHw
    rw [hHre] at h1
    rw [hHim] at h2
    exact ⟨by simpa [hcj] using h1, by simpa [hcj] using h2⟩

end RicciFlow.Bamler.Structure
