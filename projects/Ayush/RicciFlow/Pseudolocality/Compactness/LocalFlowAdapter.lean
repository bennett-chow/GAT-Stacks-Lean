/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalPointedFlowLimit
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence

/-! # Local flow compactness on one closed slab and one subsequence -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Local solutions with the exact local compactness inputs yield compatible
limit flows on an increasing exhaustion and one fixed closed time slab.
One subsequence and one family of time-independent pointed maps serve both
terminal metric convergence and spatial flow convergence through time zero. -/
theorem exists_common_slab_pointed_local_flow_limit
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcompact : ∀ R : ℝ, 0 < R →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a))
    {τ c : ℝ} (hc : 0 < c) (hcτ : c < τ)
    (W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M)
    (h : ∀ k n, ℝ → SmoothRiemannianMetric I (W k n))
    (hball : ∀ k : ℕ, ∀ᶠ n in atTop,
      riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) ⊆ W k n)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := I) (M := W k n)
        (RealTimeInterval.closed (-τ) 0 (neg_nonpos.mpr ((hc).trans (hcτ)).le))))
    (hzero : ∀ k : ℕ, ∀ᶠ n in atTop, h k n 0 = (X.obj n).metric.restrictOpen (W k n))
    (hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-c) 0, ∀ x : W k n,
        (x : (X.obj n).M) ∈
          riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
        curvDerivNorm m (h k n t) x ≤ B)
    (hcompat : ∀ k l : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-c) 0,
      (h k n t).restrictOpenOfSubset (inf_le_left : W k n ⊓ W l n ≤ W k n) =
        (h l n t).restrictOpenOfSubset (inf_le_right : W k n ⊓ W l n ≤ W l n)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, uE, uH} I) (F : PointedRiemannianConvergenceMaps X P f),
        (∃ C : MetricConvergenceData F,
          ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
          riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint R ⊆ F.target n) ∧
        ∃ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
          (∀ k, (V k : Set P.M) =
            riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) ∧
          Monotone V ∧ (∀ x : P.M, ∃ k, x ∈ V k) ∧
          (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) ∧
          ∃ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
            (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)),
            (∀ k j (hj : N k ≤ j) (z : V k), ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) =
              F.map j z) ∧
            ∃ Gloc : ∀ k : ℕ, ℝ → SmoothRiemannianMetric I (V k),
              (∀ k, Gloc k 0 = P.metric.restrictOpen (V k)) ∧
              (∀ k, IsSolutionOn ({ base.metric := Gloc k } : SolutionOn (I := I) (M := V k)
                (RealTimeInterval.closed (-c) 0 (neg_nonpos.mpr (hc).le)))) ∧
              (∀ k l, ∀ t ∈ Icc (-c) 0,
                (Gloc k t).restrictOpenOfSubset (inf_le_left : V k ⊓ V l ≤ V k) =
                  (Gloc l t).restrictOpenOfSubset (inf_le_right : V k ⊓ V l ≤ V l)) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-c) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (h k (f (i)) t) (φ k (i) hi) (hφ k (i) hi))
                      (Gloc k t) (P.metric.restrictOpen (V k)) < η := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f, hf, P, F, ⟨C, hcanonical⟩, hcomplete, hconn, htarget,
    V, N, hV, hsrc, φ, hφ, hmap, G, hG0, hGsol, hGcompat, ψ, hψ, hconv⟩ :=
    exists_pointed_local_flow_limits_of_local_solutions X hcompact hvol
      (fun _ => τ) (fun _ => c) (fun _ => hc) (fun _ => hcτ) W h hball hsol hzero hjets
      (fun k l => (hcompat k l).mono fun n hn t ht _ => hn t ht)
  let F' := F.compSubseq ψ hψ
  have hcanonical' (i : ℕ) : (C.compSubseq ψ hψ).domain i =
      CanonicalMetricCompactness.canonicalSourceData F' i := by
    change MetricSourceData.compSubseq ψ hψ i (C.domain (ψ i)) = _
    rw [hcanonical]
    rfl
  let _ : ConnectedSpace P.M := hconn
  have hmono : Monotone V := by
    intro k l hkl x hx
    change x ∈ (V k : Set P.M) at hx
    change x ∈ (V l : Set P.M)
    rw [hV] at hx ⊢
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by gcongr))
  have hcover (x : P.M) : ∃ k, x ∈ V k := by
    have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (V k : Set P.M)
    rw [hV]
    apply (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr
    push_cast
    linarith
  let φ' : ∀ k i, N k ≤ i → V k → W k ((f ∘ ψ) i) :=
    fun k i hi => φ k (ψ i) (hi.trans (hψ.id_le i))
  have hφ' (k i : ℕ) (hi : N k ≤ i) : IsLocalDiffeomorph I I ∞ (φ' k i hi) :=
    hφ k (ψ i) (hi.trans (hψ.id_le i))
  refine ⟨f ∘ ψ, hf.comp hψ, P, F', ⟨C.compSubseq ψ hψ, hcanonical'⟩,
    hcomplete, hconn, ?_, V, N, hV, hmono, hcover, ?_, φ', hφ', ?_, G, hG0, hGsol, ?_, ?_⟩
  · intro R hR
    exact hψ.tendsto_atTop.eventually (htarget R hR)
  · intro k i hi
    exact hsrc k (ψ i) (hi.trans (hψ.id_le i))
  · intro k i hi z
    exact hmap k (ψ i) (hi.trans (hψ.id_le i)) z
  · intro k l t ht
    exact hGcompat k l t ht ht
  · intro k K hK p η hη
    obtain ⟨i0, hi0⟩ := hconv k K hK p η hη
    refine ⟨max i0 (N k), fun i hi => ?_⟩
    obtain ⟨hNi, hbound⟩ := hi0 i ((le_max_left _ _).trans hi)
    exact ⟨(le_max_right _ _).trans hi, hbound⟩

end RicciFlow.Pseudolocality.Compactness
