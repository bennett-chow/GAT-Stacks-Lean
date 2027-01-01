/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartTransferCoreSplit
import DifferentialGeometry.Topology.SigmaCompactOpen
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Child (L) of the chart transfer core, split: the cutoff over the local inverses

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The statement is `WeakBckwdsDevChartLiftStatement`
(`WeakBckwdsDevChartTransferCoreSplit.lean`).

* (L1) `WeakBckwdsDevChartInverseStatement`: for each `ρ`, eventually `ψⱼ(B(0, ρ))` is open and
  the inverse of `ψⱼ` on `B(0, ρ)` is smooth there (inverse function theorem);
* `weakBckwdsDevChartLift_of_inverse` proves (L) over (L1): a compact exhaustion `K_m` of `V`
  (`weakBckwdsDev_exists_compact_exhaustion`), anchoring radii `ρ_m` for `K_{m+1}`, the
  diagonal index `μ(j) = max {m ≤ j : all requirements for m' ≤ m hold at j}`, smooth cutoffs
  `χ_m` (`1` on `K_m`, `0` off `int K_{m+1}`), and `Φⱼ = χ_{μ(j)} · (ψⱼ|_{B(0, ρ_{μ(j)})})⁻¹ ∘ Fⱼ`.
  On a compact `C ⊆ V` the preimage is the anchoring point of `C` by injectivity on `Uⱼ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (L1): local inverses of the almost Euclidean charts.** For every `ρ`, eventually
`ψⱼ(B(0, ρ))` is open and `(ψⱼ|_{B(0, ρ)})⁻¹` is smooth on it.

*Why true.* Eventually `B̄(0, ρ) ⊆ Uⱼ`, where `ψⱼ` is smooth and injective. By the `C⁰` part of
`EuclideanChartsConverge`, eventually `|g_{Tⱼ}(dψⱼ eₐ, dψⱼ e_b) - δ_ab| ≤ 1/(2n)` on `B̄(0, ρ)`,
so `|dψⱼ v|² ≥ |v|²/2` there and `dψⱼ` is injective, hence invertible as `finrank E = n`. The
inverse function theorem (`exists_partialDiffeomorph_of_injOn_of_metric_lower`) on the open
ball makes `ψⱼ` a diffeomorphism onto the open set `ψⱼ(B(0, ρ))`, and its inverse agrees with
`invFunOn` there by injectivity.

*Refute note.* `ρ ≤ 0`: the ball is empty. The dimension hypothesis is needed for
invertibility of `dψⱼ`. -/
def WeakBckwdsDevChartInverseStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n →
  ∀ (Z : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ j, (Z j).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ j, EuclideanSpace ℝ (Fin n) → (Z j).data.M),
  EuclideanChartsConverge Z n T p U ψ → ∀ ρ : ℝ, ∀ᶠ j in atTop,
    IsOpen (ψ j '' Metric.ball 0 ρ) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (Function.invFunOn (ψ j) (Metric.ball 0 ρ)) (ψ j '' Metric.ball 0 ρ)

/-- **A compact exhaustion of an open subset of a σ-compact manifold**: compacts
`K_m ⊆ int K_{m+1}` inside `V` absorbing every compact subset of `V`. -/
theorem weakBckwdsDev_exists_compact_exhaustion {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SigmaCompactSpace M] {V : Set M}
    (hV : IsOpen V) :
    ∃ K : ℕ → Set M, (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ V) ∧
      (∀ m, K m ⊆ interior (K (m + 1))) ∧ ∀ C ⊆ V, IsCompact C → ∃ m, C ⊆ K m := by
  have : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) hV)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let Kx := CompactExhaustion.choice V
  refine ⟨fun m => Subtype.val '' Kx m, fun m => (Kx.isCompact m).image continuous_subtype_val,
    fun m => ?_, fun m => ?_, fun C hCV hC => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · exact (image_mono (Kx.subset_interior_succ m)).trans (interior_maximal
      (image_mono interior_subset) (hV.isOpenMap_subtype_val _ isOpen_interior))
  · have hC' : IsCompact (Subtype.val ⁻¹' C : Set V) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hCV]
      exact hC
    obtain ⟨m, hm⟩ := Kx.exists_superset_of_isCompact hC'
    exact ⟨m, fun x hx => ⟨⟨x, hCV hx⟩, hm hx, rfl⟩⟩

/-- **(L) over (L1).** See the module docstring. -/
theorem weakBckwdsDevChartLift_of_inverse (hI : WeakBckwdsDevChartInverseStatement.{u} E) :
    WeakBckwdsDevChartLiftStatement.{u} E := by
  classical
  intro n hdim Z T p U ψ hch M _ _ _ _ _ V hV F hF hanch
  obtain ⟨K, hKc, hKV, hKint, hKall⟩ := weakBckwdsDev_exists_compact_exhaustion (n := n) hV
  have hKmono : Monotone K :=
    monotone_nat_of_le_succ fun m => (hKint m).trans interior_subset
  choose ρ hρ using fun m => hanch (K (m + 1)) (hKV _) (hKc _)
  -- the requirements at level `m` and index `j`
  let P : ℕ → ℕ → Prop := fun m j =>
    ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (F j) V ∧
    (∀ w ∈ K (m + 1), ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m), ψ j v = F j w) ∧
    (IsOpen (ψ j '' Metric.ball 0 (ρ m)) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (Function.invFunOn (ψ j) (Metric.ball 0 (ρ m))) (ψ j '' Metric.ball 0 (ρ m))) ∧
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ρ m) ⊆ U j
  have hP : ∀ m, ∀ᶠ j in atTop, P m j := fun m =>
    hF.and ((hρ m).and ((hI n hdim Z T p U ψ hch (ρ m)).and
      (hch.2.1 _ (isCompact_closedBall _ _))))
  -- the diagonal level
  let μ : ℕ → ℕ := fun j => Nat.findGreatest (fun m => ∀ m' ≤ m, P m' j) j
  have hμP : ∀ᶠ j in atTop, P (μ j) j := by
    filter_upwards [hP 0] with j hj
    have hs := Nat.findGreatest_spec (P := fun m => ∀ m' ≤ m, P m' j) (Nat.zero_le j)
      (fun m' hm' => by rwa [Nat.le_zero.1 hm'])
    exact hs _ le_rfl
  have hμ : ∀ m0, ∀ᶠ j in atTop, m0 ≤ μ j := by
    intro m0
    have hall : ∀ᶠ j in atTop, ∀ m' ∈ Iic m0, P m' j :=
      (finite_Iic m0).eventually_all.2 fun m' _ => hP m'
    filter_upwards [hall, eventually_ge_atTop m0] with j hj hj0
    exact Nat.le_findGreatest hj0 fun m' hm' => hj m' hm'
  -- the cutoffs
  have hdisj : ∀ m, Disjoint (interior (K (m + 1)))ᶜ (K m) := fun m =>
    disjoint_compl_left_iff_subset.2 (hKint m)
  choose χ hχ0 hχ1 _ using fun m => exists_contMDiffMap_zero_one_of_isClosed (𝓡 n)
    (n := ⊤) isOpen_interior.isClosed_compl (hKc m).isClosed (hdisj m)
  refine ⟨fun j x => χ (μ j) x • Function.invFunOn (ψ j) (Metric.ball 0 (ρ (μ j))) (F j x),
    ?_, fun C hCV hC => ?_⟩
  · filter_upwards [hμP] with j hj x hx
    obtain ⟨hFj, hanc, ⟨hopen, hinv⟩, -⟩ := hj
    by_cases hxK : x ∈ K (μ j + 1)
    · obtain ⟨v, hv, hvx⟩ := hanc x hxK
      have hFx : F j x ∈ ψ j '' Metric.ball 0 (ρ (μ j)) := ⟨v, hv, hvx⟩
      have hG := (hinv.contMDiffAt (hopen.mem_nhds hFx)).comp x
        (hFj.contMDiffAt (hV.mem_nhds hx))
      exact (((χ (μ j)).contMDiff.contMDiffAt).smul hG).contMDiffWithinAt
    · have h0 : (fun x => χ (μ j) x • Function.invFunOn (ψ j) (Metric.ball 0 (ρ (μ j)))
          (F j x)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(hKc (μ j + 1)).isClosed.isOpen_compl.mem_nhds hxK] with y hy
        have hy0 := hχ0 (μ j) (show y ∈ (interior (K (μ j + 1)))ᶜ from
          fun hy' => hy (interior_subset hy'))
        simp only [Pi.zero_apply] at hy0
        rw [hy0, zero_smul]
      exact (contMDiffAt_const.congr_of_eventuallyEq h0).contMDiffWithinAt
  · obtain ⟨ρC, hρC⟩ := hanch C hCV hC
    obtain ⟨m0, hm0⟩ := hKall C hCV hC
    refine ⟨ρC, ?_⟩
    filter_upwards [hμP, hμ m0, hρC,
      hch.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρC)]
      with j hj hjm hjC hjU w hw
    obtain ⟨-, hanc, -, hU⟩ := hj
    have hwK : w ∈ K (μ j) := hKmono hjm (hm0 hw)
    have hχw : χ (μ j) w = 1 := by simpa using hχ1 (μ j) hwK
    obtain ⟨v', hv', hv'w⟩ := hanc w (hKmono (Nat.le_succ _) hwK)
    have hex : ∃ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ (μ j)), ψ j a = F j w :=
      ⟨v', hv', hv'w⟩
    obtain ⟨v, hv, hvw⟩ := hjC w hw
    have heq : Function.invFunOn (ψ j) (Metric.ball 0 (ρ (μ j))) (F j w) = v :=
      (hch.2.2.1 j).2.1 (hU (Metric.ball_subset_closedBall (Function.invFunOn_mem hex)))
        (hjU (Metric.ball_subset_closedBall hv)) ((Function.invFunOn_eq hex).trans hvw.symm)
    simp only [hχw, one_smul, heq]
    exact ⟨mem_ball_zero_iff.1 hv, hvw⟩

end RicciFlow.Bamler.Structure
