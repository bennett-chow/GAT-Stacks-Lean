/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import AncientRecordLimit
import BackwardRecordLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport

/-! # Roundness on every time slice of one ancient scalar-record limit

On a compact coordinate neighborhood we pass the squared trace-free Ricci defect
through the time-independent comparison maps. Hamilton’s pinching estimate makes the
limiting defect zero on each slice. Contracted Bianchi identifies the spatial Einstein
coefficient, and the Ricci flow equation fixes the metric for every nonpositive time.
-/

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Filter Set TopologicalSpace Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Topology _root_.Manifold ContDiff

universe u

section Jets
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

-- The singleton two-jet argument is the one used in the fixed-window roundness proof.
private theorem tendsto_ricciNormSq_of_metric_convergence [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (f : ℕ → SmoothRiemannianMetric I M) (g R : SmoothRiemannianMetric I M) (x : M)
    (h₀ : MetricCPConvergenceOn {x} 0 f g R) (h₂ : MetricCPConvergenceOn {x} 2 f g R) :
    Tendsto (fun i => normSq0S (I := I) (f i) x 2 (metricRicci (f i) x)) atTop
      (𝓝 (normSq0S (I := I) g x 2 (metricRicci g x))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, hc, hcBound⟩ := metric_lower_on (isCompact_singleton (x := x)) g R
  have hquad := h₀.eventually_quadratic_bounds isCompact_singleton
    (show 0 < (1 / 2 : ℝ) by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hquad
  obtain ⟨N₂, hN₂⟩ := h₂ 1 zero_lt_one
  let N := max N₀ N₂
  let b := fun q => metricCovDerivNorm q g R x
  let B := max 0 (max (b 0) (max (b 1) (b 2))) + 1
  have hB (q : ℕ) (hq : q ≤ 2) : b q ≤ B - 1 := by
    dsimp only [B]
    interval_cases q <;> grind
  have hjet (ε : ℝ) (hε : 0 < ε) : ∃ n, ∀ i ≥ n, ∀ q ≤ 2,
      metricDerivNorm q (f i) g R x < ε := by
    obtain ⟨n, hn⟩ := h₂ ε hε
    exact ⟨n, fun i hi q hq =>
      (derivNorm_le_sup isCompact_singleton hq (f i) g R (mem_singleton x)).trans_lt (hn i hi)⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  apply Perelman.KappaSolutions.tendsto_metricRicciNormSq_of_jetConvergence R x
    (fun i => f (i + N)) g (c / 2) B (by positivity) (by dsimp [B]; positivity)
  · intro i ξ
    have hi := hN₀ (i + N) ((le_max_left _ _).trans (Nat.le_add_left _ _)) x (mem_singleton x) ξ
    linarith [hcBound x (mem_singleton x) ξ, hi.1]
  · intro ξ
    have hpos := metric_inner_self_nonneg R x ξ
    nlinarith [hcBound x (mem_singleton x) ξ]
  · intro i q hq
    have hsmall := (derivNorm_le_sup isCompact_singleton hq (f (i + N)) g R
      (mem_singleton x)).trans_lt (hN₂ _ ((le_max_right _ _).trans (Nat.le_add_left _ _)))
    have he := covNorm_le_add q (f (i + N)) g R x
    have h := hB q hq
    dsimp only [b] at h
    linarith
  · intro q hq
    have h := hB q hq
    dsimp only [b] at h
    linarith
  · intro ε hε
    obtain ⟨n, hn⟩ := hjet ε hε
    exact ⟨n, fun i hi => hn _ (hi.trans (Nat.le_add_right _ _))⟩

end Jets

variable {N M : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M]

private instance : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩

private def defect (g : SmoothRiemannianMetric I3 M) (x : M) : ℝ :=
  normSq0S g x 2 (metricRicci g x) - metricScalarAt g x ^ 2 / 3

private theorem local_defect (F : PartialDiffeomorph I3 I3 N M ∞)
    (U : Opens N) (hU : (U : Set N) ⊆ F.source) (g : SmoothRiemannianMetric I3 M) (z : U) :
    defect (openPullbackMetric F U hU g) z = defect g (F (z : N)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)
  let f : U → M := fun p => F (p : N)
  have hf : IsLocalDiffeomorph I3 I3 ∞ f := isLocalDiffeomorph_restrict_open U
    (fun p => F.isLocalDiffeomorphAt I3 I3 ∞ (hU p.property))
  have hm : openPullbackMetric F U hU g = localPullMetric g f hf := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [openPullbackMetric_inner, localPullMetric_inner]
    dsimp only [f]
    rw [mfderiv_restrict_open (I := I3) (J := I3) (F : N → M) U x]
    rfl
  rw [hm]
  unfold defect
  rw [metricScalarAt_localPull]
  congr 1
  exact Geometry.Tensor.normSq0S_iterCov_localPullMetric g f hf
    (metricRicci (localPullMetric g f hf)) (metricRicci g)
    (fun y v => Geometry.Tensor.metricRicciAt_localPullMetric g f hf y v) 0 z

private theorem defect_restrict (g : SmoothRiemannianMetric I3 N) (U : Opens N) (z : U) :
    defect (g.restrictOpen U) z = defect g z.val := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)
  let S : SolutionOn (I := I3) (M := N) ancientTimeInterval := { base.metric := fun _ => g }
  have hd := ricciNorm_restrictOpen (I := I3) S U 0 z
  unfold defect
  rw [metricScalarAt_restrictOpen]
  exact congrArg (fun r : ℝ => r - metricScalarAt g z.val ^ 2 / 3) hd

/-- Two spatial metric derivatives suffice to pass the squared trace-free Ricci defect
at an image point to the corresponding point of the smooth limit. -/
private theorem defect_tendsto_of_comparisons
    (G : ℝ → SmoothRiemannianMetric I3 N) (g : ℕ → ℝ → SmoothRiemannianMetric I3 M)
    (F : ℕ → PartialDiffeomorph I3 I3 N M ∞) (s : ℝ) (hs : s ≤ 0)
    (hcomp : ∀ K : Set N, IsCompact K → ∀ A : ℝ, 0 < A → ∀ p : ℕ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, K ⊆ (F i).source ∧
        Nonempty (MetricComparisonOn G (g i) (F i) K (Icc (-A) 0) p ε)) (x : N) :
    Tendsto (fun i => defect (g i s) (F i x)) atTop (𝓝 (defect (G s) x)) := by
  classical
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace ThreeSpace N
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  let U : Opens N := ⟨interior K, isOpen_interior⟩
  let z : U := ⟨x, mem_interior_iff_mem_nhds.mpr hx⟩
  have hUK : (U : Set N) ⊆ K := interior_subset
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)
  let R := (G s).restrictOpen U
  let f (i : ℕ) := if h : (U : Set N) ⊆ (F i).source then openPullbackMetric (F i) U h (g i s)
    else R
  let A := 1 - s
  have hA : 0 < A := by dsimp [A]; linarith
  have htime : s ∈ Icc (-A) 0 := ⟨by dsimp [A]; linarith, hs⟩
  have hj (p : ℕ) : MetricCPConvergenceOn {z} p f R R := by
    intro ε hε
    apply eventually_atTop.mp
    filter_upwards [hcomp K hK A hA p (ε / 2) (half_pos hε)] with i hi
    obtain ⟨hi, ⟨c⟩⟩ := hi
    have hu := hUK.trans hi
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply metricDerivNormSupOn_le_of_forall _ _ _ _ _ _ (half_pos hε).le
    intro a ha y hy
    rw [show f i = openPullbackMetric (F i) U hu (g i s) by simp [f, hu],
      c.openPullback_metricDerivNorm U hu hUK s a y]
    exact c.close a 0 (by omega) s htime (y : N) (hUK y.property)
  have hr := tendsto_ricciNormSq_of_metric_convergence f R R z (hj 0) (hj 2)
  have hS := ((hj 2).tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at
    (mem_singleton z)
  have hd : Tendsto (fun i => defect (f i) z) atTop (𝓝 (defect R z)) :=
    hr.sub ((hS.pow 2).div_const 3)
  rw [show defect R z = defect (G s) x from defect_restrict (G s) U z] at hd
  apply hd.congr'
  filter_upwards [hcomp K hK A hA 0 1 one_pos] with i hi
  have hu := hUK.trans hi.1
  rw [show f i = openPullbackMetric (F i) U hu (g i s) by simp [f, hu]]
  exact local_defect (F i) U hu (g i s) z

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open HamiltonPositiveRicci

section Records

variable {B : Type u} [TopologicalSpace B] [ChartedSpace ThreeSpace B]
  [IsManifold I3 ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

omit [CompactSpace B] [ConnectedSpace B] in
private theorem records_curvature_unbounded {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I3) (M := B) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → B) (t : ℕ → ℝ) (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T)
    (hscale : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) (K : ℝ) :
    ∃ r y, r ∈ Ico (0 : ℝ) T ∧ K < normSq0S (S.base.metric r) y 4 (S.base.rm04 r y) := by
  obtain ⟨i, hi⟩ := (hscale.eventually_gt_atTop (9 * Real.sqrt K)).exists
  refine ⟨t i, x i, htmem i, lt_of_not_ge fun hle => ?_⟩
  have h := scalar_abs_le_rm (I := I3) (S.base.metric (t i)) (x i)
  have hd : Module.finrank ℝ (TangentSpace I3 (x i)) = 3 := by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace]
  rw [hd] at h
  have hroot := Real.sqrt_le_sqrt hle
  change Real.sqrt (normSq0S (S.base.metric (t i)) (x i) 4
    (metricRm04At (S.base.metric (t i)) (x i))) ≤ Real.sqrt K at hroot
  change 9 * Real.sqrt K < metricScalarAt (S.base.metric (t i)) (x i) at hi
  norm_num only [Nat.cast_ofNat, Nat.reducePow] at h
  change |metricScalarAt (S.base.metric (t i)) (x i)| ≤ 9 * Real.sqrt
    (normSq0S (S.base.metric (t i)) (x i) 4 (metricRm04At (S.base.metric (t i)) (x i))) at h
  linarith [le_abs_self (metricScalarAt (S.base.metric (t i)) (x i))]

private theorem records_uniform_defect {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I3) (M := B) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (hRic : positiveRicciMetric (S.base.metric 0))
    (x : ℕ → B) (t : ℕ → ℝ) (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T)
    (htpos : ∀ i, 0 < t i) (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : B, S.scalar s y ≤ S.scalar (t i) (x i))
    (ht : Tendsto t atTop (𝓝 T)) (hscale : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) :
    let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
    ∃ δ C : ℝ, 0 < δ ∧ ∀ s ≤ 0, ∀ᶠ i in atTop, ∀ y : B,
      defect ((X.term i).S.base.metric s) y ≤ C * S.scalar (t i) (x i) ^ (-δ) := by
  let H : HamiltonFiniteTimeFlow (I := I3) (S.base.metric 0) := {
    D := RealTimeInterval.closedOpen 0 T hT, S := S, startsAt := rfl,
    isSmooth := smoothOfSolution S hS,
    curvUnbounded := records_curvature_unbounded hT S x t htmem hscale }
  let Q : HamiltonBlowup B := ⟨x, t⟩
  have htlate : ∀ᶠ i in atTop, T / 2 ≤ t i :=
    (ht.eventually_const_lt (half_lt_self hT)).mono fun _ h => h.le
  have hdeep (A : ℝ) : ∀ᶠ i in atTop, A ≤ S.scalar (t i) (x i) * t i := by
    filter_upwards [hscale.eventually_ge_atTop (A / (T / 2)), htlate] with i hi hti
    exact ((div_le_iff₀ (half_pos hT)).mp hi).trans (mul_le_mul_of_nonneg_left hti (hpos i).le)
  have hsel : hamiltonBlowupPointSelection H Q := by
    refine ⟨hpos, htpos, htmem, fun A => eventually_atTop.mp (hdeep A), ?_, ?_⟩
    · intro i
      change (S.scalar (t i) (x i))⁻¹ * S.scalar (t i + 0 / _) (x i) = 1
      rw [zero_div, add_zero, inv_mul_cancel₀ (hpos i).ne']
    · intro i s y hs h0
      let k := S.scalar (t i) (x i)
      have hk : 0 < k := hpos i
      change -(k * t i) ≤ s at hs
      change k⁻¹ * S.scalar (t i + s / k) y ≤ 1
      have hlow : -(t i) ≤ s / k := (le_div_iff₀ hk).mpr (by nlinarith only [hs])
      have hup := div_nonpos_of_nonpos_of_nonneg h0 hk.le
      rw [mul_comm, ← div_eq_mul_inv, div_le_one hk]
      exact hmax i _ ⟨by linarith, by linarith⟩ y
  have hclosed : isClosedThreeManifold (I := I3) (M := B) :=
    ⟨inferInstance, inferInstance, inferInstance, by simp [ThreeSpace]⟩
  obtain ⟨δ, C, hδ, _, _, hb⟩ :=
    uniform_defect_on_backward_records hT hclosed hRic H rfl Q hsel
  refine ⟨δ, C, hδ, fun s hs => ?_⟩
  filter_upwards [hdeep (-s)] with i hi
  exact fun y => hb i s ⟨by change -(S.scalar (t i) (x i) * t i) ≤ s; linarith, hs⟩ y

/-- Positive initial Ricci curvature fixes every slice of any single ancient record limit
with the indicated smooth comparison maps and terminal marked scalar. -/
theorem ancient_record_limit_is_round {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I3) (M := B) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (hRic : positiveRicciMetric (S.base.metric 0))
    (x : ℕ → B) (t : ℕ → ℝ) (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T)
    (htpos : ∀ i, 0 < t i) (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : B, S.scalar s y ≤ S.scalar (t i) (x i))
    (ht : Tendsto t atTop (𝓝 T)) (hscale : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (G : ℝ → SmoothRiemannianMetric I3 P.limit.M)
    (hsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl))) (hconn : ConnectedSpace P.limit.M)
    (hbase : metricScalarAt (G 0) P.limit.basepoint = 1)
    (hcomp : ∀ K : Set P.limit.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, K ⊆ (P.maps.partialDiffeomorph (ρ i)).source ∧
        Nonempty (MetricComparisonOn G
          (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
            (P.subseq (ρ i))).S.base.metric)
          (P.maps.partialDiffeomorph (ρ i)) K (Icc (-A) 0) order ε)) :
    ∀ s ≤ 0, ∃ hp : 0 < 1 - 2 * s / 3,
      G s = scaleMetric (1 - 2 * s / 3) hp (G 0) ∧
      (∀ y : P.limit.M, metricScalarAt (G s) y = 3 / (3 - 2 * s)) ∧
      ∀ (y : P.limit.M) (v w : TangentSpace I3 y), LinearIndependent ℝ ![v,w] →
        Geometry.Riemannian.sectionalCurvature (G s) y v w = 1 / (6 - 4 * s) := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let j := P.subseq ∘ ρ
  have hj : Tendsto j atTop atTop := P.strictMono.tendsto_atTop.comp hρ.tendsto_atTop
  obtain ⟨δ, C, hδ, hdef⟩ :=
    records_uniform_defect hT S hS hRic x t htmem htpos hpos hmax ht hscale
  have hd : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hEin (s : ℝ) (hs : s ≤ 0) (y : P.limit.M) :
      metricRicci (G s) y - (metricScalarAt (G s) y / 3) • metricTensor0S (G s) y = 0 := by
    have hconv := defect_tendsto_of_comparisons (M := B) G (fun i => (X.term (j i)).S.base.metric)
      (fun i => P.maps.partialDiffeomorph (ρ i)) s hs (fun K hK A hA n ε hε => by
        simpa only [X, j, Function.comp_apply, highCurvatureFlowSequence] using
          hcomp K hK A hA n ε hε) y
    apply traceFreeRicci_eq_zero_of_defect_eq_zero hd
    apply tendsto_nhds_unique hconv
    have hupper : Tendsto (fun i => C * S.scalar (t (j i)) (x (j i)) ^ (-δ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := C)).mul
        ((tendsto_rpow_neg_atTop hδ).comp (hscale.comp hj))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Eventually.of_forall fun i => trace_free_ricci_norm_sq_nonneg (X.term (j i)).S
        (fun _ _ => hd) s (P.maps.partialDiffeomorph (ρ i) y)
    · exact (hj.eventually (hdef s hs)).mono fun i hi => hi (P.maps.partialDiffeomorph (ρ i) y)
  let L : SolutionOn (I := I3) (M := P.limit.M) ancientTimeInterval := { base.metric := G }
  let p := P.limit.basepoint
  have hscalar (r : ℝ) (hr : r ≤ 0) (y : P.limit.M) : metricScalarAt (G r) y =
      metricScalarAt (G r) p := by
    obtain ⟨k, hk⟩ := metricScalar_const_of_dScalar_zero (G r)
      (differential_metricScalar_eq_zero_of_traceFreeRicci_eq_zero hd (G r) (hEin r hr))
    rw [hk y, hk p]
  let k := fun r => metricScalarAt (G r) p / 3
  have hdim : Module.finrank ℝ (TangentSpace I3 p) = 3 := hd
  let : Nontrivial (TangentSpace I3 p) := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I3 p)
  intro s hs
  have hein (r : ℝ) (hr : r ∈ Icc s 0) (y : P.limit.M) (v w : TangentSpace I3 y) :
      L.ricciAt r y (vec2 v w) = k r * (G r).inner y v w := by
    change metricRicciAt (G r) y (vec2 v w) = (metricScalarAt (G r) p / 3) * (G r).inner y v w
    rw [← metricRicci_apply, sub_eq_zero.mp (hEin r hr.2 y), Tensor0SSpace.smul_apply,
      metricTensor0S_apply, hscalar r hr.2 y]
    rfl
  obtain ⟨hp, he⟩ := _root_.RicciFlow.EinsteinSlabs.metric_of_einstein_slices L hsol hs
    (fun _ hr => hr.2) (fun _ hr => hr.2) p u hu k hein s ⟨le_rfl, hs⟩
  have hcoef : 1 - 2 * k 0 * (s - 0) = 1 - 2 * s / 3 := by dsimp only [k, p]; rw [hbase]; ring
  rw [hcoef] at hp
  have heq : G s = scaleMetric (1 - 2 * s / 3) hp (G 0) := by simpa only [hcoef] using he
  have hterminal (y : P.limit.M) : metricScalarAt (G 0) y = 1 := (hscalar 0 le_rfl y).trans hbase
  refine ⟨hp, heq, ?_, ?_⟩
  · intro y
    rw [heq, metricScalarAt_scaleMetric, hterminal]
    rw [show 3 - 2 * s = 3 * (1 - 2 * s / 3) by ring]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  · intro y v w hvw
    rw [heq, Geometry.Riemannian.sectionalCurvature_scaleMetric,
      sectionalCurvature_eq_scalar_div_six_of_traceFreeRicci_zero hd (G 0) y
        (hEin 0 le_rfl y) v w hvw,
      hterminal]
    rw [show 6 - 4 * s = 6 * (1 - 2 * s / 3) by ring]
    simp [div_eq_mul_inv, mul_comm]
-- End of ancient_record_limit_is_round

/-- Every scalar-record sequence of a closed oriented flow with initially positive Ricci
curvature has a single round ancient limit with all the stated mixed comparisons. -/
theorem exists_round_ancient_limit_of_positive_ricci_records {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I3) (M := B) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (hRic : positiveRicciMetric (S.base.metric 0))
    (o : TangentOrientationSection B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (x : ℕ → B) (t : ℕ → ℝ)
      (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
      (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
      (∀ i s, s ∈ Icc 0 (t i) → ∀ y : B, S.scalar s y ≤ S.scalar (t i) (x i)) →
      Tendsto t atTop (𝓝 T) →
      Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop →
      let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
      ∃ (P : MetricCompactLimit (X.atTime 0)) (ρ : ℕ → ℕ), StrictMono ρ ∧
        ∃ (G : ℝ → SmoothRiemannianMetric I3 P.limit.M)
          (hsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
            (RealTimeInterval.infiniteClosed 0 0 le_rfl))),
          let L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval := {
            M := P.limit.M, basepoint := P.limit.basepoint, S := { base.metric := G },
            isSolution := hsol }
          G 0 = P.limit.metric ∧ IsAncientKappaSolution κ L ∧
            PointedFlowScalarAtBase L 1 ∧ PointedFlowScalarBounded L 1 ∧
            (∀ s ≤ 0, ∃ hp : 0 < 1 - 2 * s / 3,
              G s = scaleMetric (1 - 2 * s / 3) hp (G 0) ∧
              (∀ y : P.limit.M, metricScalarAt (G s) y = 3 / (3 - 2 * s)) ∧
              ∀ (y : P.limit.M) (v w : TangentSpace I3 y), LinearIndependent ℝ ![v, w] →
                Geometry.Riemannian.sectionalCurvature (G s) y v w = 1 / (6 - 4 * s)) ∧
            ∀ K : Set P.limit.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
              ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
                K ⊆ (P.maps.partialDiffeomorph (ρ i)).source ∧
                Nonempty (MetricComparisonOn G ((X.term (P.subseq (ρ i))).S.base.metric)
                  (P.maps.partialDiffeomorph (ρ i)) K (Icc (-A) 0) order ε) := by
  obtain ⟨κ, hκ, hlimits⟩ := exists_ancient_kappa_limit_of_scalar_records hT S hS o
  refine ⟨κ, hκ, ?_⟩
  intro x t htmem htpos hpos hmax ht hscale
  obtain ⟨P, ρ, hρ, G, hsol, hG0, hanc, hbase, hbound, hcomp⟩ :=
    hlimits x t htmem htpos hpos hmax ht hscale
  exact ⟨P, ρ, hρ, G, hsol, hG0, hanc, hbase, hbound,
    ancient_record_limit_is_round hT S hS hRic x t htmem htpos hpos hmax ht hscale
      P ρ hρ G hsol hanc.connected hbase hcomp, hcomp⟩
-- End of exists_round_ancient_limit_of_positive_ricci_records

end Records

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
