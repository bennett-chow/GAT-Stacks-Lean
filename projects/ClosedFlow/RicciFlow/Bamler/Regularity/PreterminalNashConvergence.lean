/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.PreterminalHomogeneousBound
import RicciFlow.Bamler.Entropy.NashComparison

/-!
# Original-reference Nash convergence strictly before the terminal face

The actual homogeneous memory estimate is combined with the exact same-kernel
ordered logarithmic comparison. A positive cut gap is fixed before taking the
sequence limit; it is then allowed to be arbitrarily small. The reference rho
and the original canonical kernel never change.

This is a strict-preterminal part of Bamler I Claim 10.7 in the documented
compact connected standard-model scope and dimensions at least two. Both
closed target faces c,d are retained, but d must be strictly below zero.
No terminal-face conclusion or full Claim 10.7/Theorem 10.3 closure is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section Comparison
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original Nash sign follows from an actual intermediate homogeneous
entropy evolution, with every analytic premise produced from Ricci geometry. -/
private theorem original_nash_nonpos
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {ρ t : ℝ} (hρt : ρ < t)
    (hwindow : Icc ρ t ⊆ J) (x : M) : pointedNashEntropy g K ρ t x ≤ 0 := by
  have hh := homogeneousNashEvolution_mem_Icc_on hflow hK
    (show ρ < (ρ+t)/2 by linarith) (show (ρ+t)/2 < t by linarith) hwindow x
  exact neg_nonneg.mp (hh.1.trans hh.2)

/-- The actual original-reference entropy is controlled by the same
homogeneous memory plus the exact ordered logarithmic loss. -/
private theorem abs_nash_le_of_memory
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {ρ η t A β : ℝ}
    (hρ0 : ρ < 0) (hcarrier : Icc ρ 0 ⊆ J)
    (hρη : ρ < η) (hηt : η < t) (ht : t ≤ 0)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (x : M)
    (hmem : ENNReal.ofReal (kernelEvolution g K η
      (fun y => -pointedNashEntropy g K ρ η y) t x) ≤
        ENNReal.ofReal A * ENNReal.ofReal β) :
    |pointedNashEntropy g K ρ t x| ≤ A*β +
      (Module.finrank ℝ E : ℝ)/2 * Real.log ((t-ρ)/(η-ρ)) := by
  have hKfull := hK ρ 0 hρ0 hcarrier
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn
    hflow.metric_local_extension hcarrier
  have hcompare := expectation_pointedNashEntropy_le hKfull le_rfl hg hρη hηt.le ht x
  have hmemory : kernelEvolution g K η
      (fun y => -pointedNashEntropy g K ρ η y) t x ≤ A*β := by
    rw [← ENNReal.ofReal_mul hA] at hmem
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hβ)).mp hmem
  rw [hKfull.kernelEvolution_eq_integral hρη.le hηt.le ht, integral_neg] at hmemory
  have hsign := original_nash_nonpos hflow hK (hρη.trans hηt)
    ((Icc_subset_Icc le_rfl ht).trans hcarrier) x
  rw [abs_of_nonpos hsign]
  linarith only [hcompare, hmemory]

end Comparison

/-- The logarithmic loss has a uniform denominator separated from the
ORIGINAL reference; no inverse terminal distance enters this estimate. -/
private theorem moving_cut_log_loss_le (n : ℕ) {ρ T t r : ℝ}
    (hρ : ρ < -T) (hcut : -T ≤ t - 5 * r ^ 2) :
    (n : ℝ)/2 * Real.log ((t-ρ)/(t-5*r^2-ρ)) ≤
      ((n : ℝ)/2 * 5 / (-T-ρ)) * r^2 := by
  have hgap : 0 < -T-ρ := sub_pos.mpr hρ
  have hden : 0 < t-5*r^2-ρ := by linarith
  have hnum : 0 < t-ρ := by nlinarith [sq_nonneg r]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnum hden)
  have hratio : (t-ρ)/(t-5*r^2-ρ)-1 = 5*r^2/(t-5*r^2-ρ) := by
    field_simp [hden.ne']; ring
  rw [hratio] at hlog
  have hquot : 5*r^2/(t-5*r^2-ρ) ≤ 5*r^2/(-T-ρ) :=
    div_le_div_of_nonneg_left (by positivity) hgap (by linarith)
  calc
    _ ≤ (n : ℝ)/2 * (5*r^2/(-T-ρ)) :=
      mul_le_mul_of_nonneg_left (hlog.trans hquot) (by positivity)
    _ = _ := by ring

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- The SAME actual complete limit and further subsequence work for every
fixed terminal closed ball and closed strictly preterminal time window.
For each accuracy a positive cut gap is fixed before the sequence limit.
No later entropy reference or terminal-face conclusion is used. -/
theorem exists_canonical_preterminal_original_nash_convergence
    (hn : 2 ≤ Module.finrank ℝ E)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {ρ T : ℝ} (hT : 0 < T) (hρ : ρ < -T)
    (hcarrier : Icc ρ 0 ⊆ D.carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric) :
    letI : ∀ j, CompactSpace (X.obj j).M := hcompact
    letI : ∀ j, ConnectedSpace (X.obj j).M := hconn
    let g := fun j s => (S j).base.metric s
    let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) ρ 0
      (X.obj j).basepoint) atTop (𝓝 0) →
    ∃ L : ClosedPointedFlowLimit X g T hT,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ R c d : ℝ, 0 ≤ R → -T < c → c ≤ d → d < 0 →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc c d,
          ∀ x ∈ riemannianClosedBallOf (X.obj (L.subseq (φ j))).metric
            (X.obj (L.subseq (φ j))).basepoint R,
            |pointedNashEntropy (g (L.subseq (φ j))) (K (L.subseq (φ j))) ρ t x| < ε := by
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  dsimp only
  intro hN
  let g := fun j s => (S j).base.metric s
  let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
  have hρ0 : ρ < 0 := hρ.trans (neg_lt_zero.mpr hT)
  have hK (j : ℕ) : IsEvolvingHeatKernelOn (g j) D.carrier (K j) :=
    isEvolvingHeatKernelOn_intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
  obtain ⟨L, φ, hφ, hmemory⟩ := exists_canonical_preterminal_original_memory_bound
    hn X S hcompact hconn hinterval hregular hflow hT hρ hcarrier hterminal hN
  refine ⟨L, φ, hφ, ?_⟩
  intro R c d hR hc hcd hd ε hε
  obtain ⟨r₀, hr₀, hmemory⟩ := hmemory R hR
  have hgap : 0 < -T-ρ := sub_pos.mpr hρ
  let B := (Module.finrank ℝ E : ℝ)/2 * 5 / (-T-ρ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let b := min r₀ (min 1 (min ((c+T)/10) (ε/(4*(B+1)))))
  have hb : 0 < b := by
    dsimp only [b]
    exact lt_min hr₀ (lt_min zero_lt_one
      (lt_min (by linarith) (div_pos hε (by positivity))))
  let r := b/2
  have hr : 0 < r := half_pos hb
  have hrb : r ≤ b := by dsimp only [r]; linarith
  have hrr : r ≤ r₀ := hrb.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hrb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrc : r ≤ (c+T)/10 := hrb.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hre : r ≤ ε/(4*(B+1)) := hrb.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrsq : r^2 ≤ r := by nlinarith
  have hbuffer : -T < c - 5*r^2 := by nlinarith
  have herr : B*r^2 < ε/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 4*(B+1))).mp hre
    have hbnd := mul_le_mul_of_nonneg_left hrsq hB
    nlinarith
  obtain ⟨A, hA, hmem⟩ := hmemory c d r hcd hd hr hrr hbuffer
  have hNsub := hN.comp (L.strictMono.comp hφ).tendsto_atTop
  have hbudget : Tendsto (fun j => A * (-pointedNashEntropy
      (g (L.subseq (φ j))) (K (L.subseq (φ j))) ρ 0
      (X.obj (L.subseq (φ j))).basepoint)) atTop (𝓝 0) := by
    simpa only [neg_zero, mul_zero, Function.comp_def] using hNsub.neg.const_mul A
  filter_upwards [hmem, hbudget.eventually (gt_mem_nhds (half_pos hε))] with j hj hjε
  intro t ht x hx
  let i := L.subseq (φ j)
  let η := t - 5*r^2
  have hηlo : -T < η := by dsimp only [η]; linarith [ht.1]
  have hηt : η < t := by dsimp only [η]; nlinarith [sq_pos_of_pos hr]
  have ht0 : t < 0 := ht.2.trans_lt hd
  have hη : η ∈ Ico (-T) 0 := ⟨hηlo.le, hηt.trans ht0⟩
  have hsign := original_nash_nonpos (hflow i) (hK i) hρ0 hcarrier (X.obj i).basepoint
  have hlocal := abs_nash_le_of_memory (hflow i) (hK i) hρ0 hcarrier
    (hρ.trans hηlo) hηt ht0.le hA.le (neg_nonneg.mpr hsign) x
    (hj t ht x hx η hη le_rfl)
  have hlog := moving_cut_log_loss_le (Module.finrank ℝ E) (t := t) (r := r) hρ hηlo.le
  have hbound : |pointedNashEntropy (g i) (K i) ρ t x| ≤
      A * (-pointedNashEntropy (g i) (K i) ρ 0 (X.obj i).basepoint) + B*r^2 :=
    hlocal.trans (add_le_add le_rfl hlog)
  exact hbound.trans_lt (by dsimp only [i] at *; linarith only [hjε, herr])

/-- Raw original entropy convergence forces whole-sequence uniform original
Nash convergence on each actual terminal closed ball and each CLOSED window
strictly between the original reference and the terminal time zero. The
counterexample subsequence is formed from the full target cylinder predicate;
no supplied good limit or curvature/memory bound is a premise. -/
theorem eventually_original_nash_small_on_preterminal_cylinder
    (hn : 2 ≤ Module.finrank ℝ E)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {ρ : ℝ} (hρ0 : ρ < 0) (hcarrier : Icc ρ 0 ⊆ D.carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric) :
    letI : ∀ j, CompactSpace (X.obj j).M := hcompact
    letI : ∀ j, ConnectedSpace (X.obj j).M := hconn
    let g := fun j s => (S j).base.metric s
    let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) ρ 0
      (X.obj j).basepoint) atTop (𝓝 0) →
    ∀ R c d : ℝ, 0 ≤ R → ρ < c → c ≤ d → d < 0 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc c d,
        ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
          |pointedNashEntropy (g j) (K j) ρ t x| < ε := by
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  dsimp only
  intro hN R c d hR hρc hcd hd ε hε
  let T := -(ρ+c)/2
  have hT : 0 < T := by
    have hc0 := hcd.trans_lt hd
    dsimp only [T]
    linarith only [hρ0, hc0]
  have hρT : ρ < -T := by dsimp only [T]; linarith
  have hTc : -T < c := by dsimp only [T]; linarith
  classical
  by_contra hnot
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨L, φ, hφ, hgood⟩ := exists_canonical_preterminal_original_nash_convergence
    hn (X.subseq ψ) (fun j => S (ψ j)) (fun j => hcompact (ψ j))
    (fun j => hconn (ψ j)) hinterval hregular (fun j => hflow (ψ j))
    hT hρT hcarrier (fun j => hterminal (ψ j))
    (by simpa only [PointedRiemannianSeq.subseq, Function.comp_def] using!
      hN.comp hψ.tendsto_atTop)
  obtain ⟨j, hj⟩ := (hgood R c d hR hTc hcd hd ε hε).exists
  apply hbad (L.subseq (φ j))
  intro t ht x hx
  simpa only [PointedRiemannianSeq.subseq] using! hj t ht x hx

end RicciFlow.Bamler.Regularity
