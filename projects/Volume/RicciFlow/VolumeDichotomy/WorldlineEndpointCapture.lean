/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineForwardCapture
import RicciFlow.VolumeDichotomy.WorldlineDistanceContinuity

/-! # A bounded actual distance to a complete endpoint slice forces continuation -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- All geometric capture data are constructed from the actual smooth flow boxes
and completeness of the endpoint slice. The only distance hypothesis is a bound
to the actual reference worldline approaching that slice. -/
theorem worldline_continues_of_bounded_distance_to_complete_slice
    {t₀ b : ℝ} (n : ℕ) [NeZero n] (x : SliceManifold F t₀ n)
    (p : SliceManifold F b n) (u : ℕ → ℝ)
    (hu : ∀ j, u j ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (x : F.regularPart))
    (ht : Tendsto u atTop (𝓝 b)) (hb : b ∈ interior I)
    (hcomplete : CompleteWorldlineSlice F hI hIn b n) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ᶠ j in atTop,
      (F.regularPartSpacetime hI hIn hcompat).sliceEDist (u j)
        ((F.regularPartSpacetime hI hIn hcompat).survivalPoint (p : F.regularPart) (u j))
        ((F.regularPartSpacetime hI hIn hcompat).survivalPoint (x : F.regularPart) (u j)) ≤
          ENNReal.ofReal D) :
    ∃ ε > 0, Ioo (b - ε) (b + ε) ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes (x : F.regularPart) := by
  classical
  let S := F.regularPartSpacetime hI hIn hcompat
  let := SliceManifold.sigmaCompactSpace (F := F) (t := b) (n := n) hI hIn
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (NeZero.ne n)⟩
  have hcs : RiemannianMetricComplete (SliceManifold.metric F b n) := hcomplete
  let g₀ := SliceManifold.metric F b n
  let R := 2 * (D + 1) + 2
  let K := riemannianClosedBallOf g₀ p R
  have hcpt : IsCompact K := hcs.closedEBall_isCompact p R
  have hpK : p ∈ K := by
    change riemannianEDistOf g₀ p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact zero_le
  obtain ⟨ε,hε,U,hKU,hwindow,hsurv,hflow⟩ :=
    worldline_exists_open_flowBox_of_compact_slice_set F hI hIn hcompat hb hcpt
  have hpU := hKU hpK
  let G := SliceManifold.flowBoxMetric hI hIn hcompat U
  have hzero : G b = g₀.restrictOpen U :=
    SliceManifold.flowBoxMetric_self hI hIn hcompat U
  have hcompare := worldline_eventually_ambient_metric_comparison g₀ U hflow
    (Subset.refl _) (by linarith : b-ε < b) (by linarith : b < b+ε)
    hzero hcpt hKU (by norm_num : (1:ℝ) < 2)
  have hnear : Icc (b-ε) (b+ε) ∈ 𝓝 b := Icc_mem_nhds (by linarith) (by linarith)
  have hevent : ∀ᶠ j in atTop, u j ∈ Icc (b-ε) (b+ε) ∧
      (∀ z : U, (z : SliceManifold F b n) ∈ K → ∀ v : TangentSpace (𝓡 n) z,
        g₀.inner z v v ≤ 2 ^ 2 * (G (u j)).inner z v v ∧
        (G (u j)).inner z v v ≤ 2 ^ 2 * g₀.inner z v v) ∧
      S.sliceEDist (u j) (S.survivalPoint (p : F.regularPart) (u j))
        (S.survivalPoint (x : F.regularPart) (u j)) ≤ ENNReal.ofReal D := by
    filter_upwards [ht.eventually hnear,ht.eventually hcompare,hbound] with j hj hc hd
    exact ⟨hj,hc,hd⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  let v := fun j => u (j + N)
  have hv (j : ℕ) := hN (j+N) (Nat.le_add_left N j)
  let hru (j : ℕ) := fun y hy => hsurv y hy (hv j).1
  let φ (j : ℕ) := SliceManifold.flowBoxMap hI hIn hcompat U (v j) (hru j)
  have hφ (j : ℕ) := SliceManifold.isLocalDiffeomorph_flowBoxMap
    hI hIn hcompat U (v j) (hru j)
  have hinj (j : ℕ) := SliceManifold.injective_flowBoxMap
    hI hIn hcompat U (v j) (hru j)
  choose Φ hsource _ hvalues using fun j =>
    worldline_exists_partialDiffeomorph_of_open_carrier U ⟨p,hpU⟩ (φ j) (hφ j) (hinj j)
  let q (j : ℕ) : SliceManifold F (v j) n :=
    ⟨S.survivalPoint (x : F.regularPart) (v j),
      SliceManifold.survivalPoint_mem hI hIn hcompat x (hu (j+N))⟩
  have hinner (j : ℕ) (z : U) (w : TangentSpace (𝓡 n) z) :
      (SliceManifold.metric F (v j) n).inner (Φ j z)
        (mfderiv (𝓡 n) (𝓡 n) (Φ j : _ → _) (z : SliceManifold F b n) w)
        (mfderiv (𝓡 n) (𝓡 n) (Φ j : _ → _) (z : SliceManifold F b n) w) =
      (G (v j)).inner z w w := by
    have hi := worldline_partialDiffeomorph_inner_eq_open_pullback U (φ j) (hφ j) (Φ j)
      (by rw [hsource j]) (hvalues j) (SliceManifold.metric F (v j) n) z w w
    have hg := congrArg (fun k : SmoothRiemannianMetric (𝓡 n) U => k.inner z w w)
      (SliceManifold.flowBoxMetric_eq hI hIn hcompat U (v j) (hru j))
    exact hi.trans hg.symm
  apply worldline_continues_of_bounded_distance_and_slice_capture F hI hIn hcompat
    (J := Icc (b-ε) (b+ε))
    (x : F.regularPart) v (fun j => hu (j+N))
    (ht.comp (tendsto_add_atTop_nat N)) hb n p hD (by norm_num : (0:ℝ) ≤ 2)
    hcpt Φ q (fun _ => rfl)
  · intro j
    rw [hsource j]
    exact hKU
  · intro j z hz w
    rw [hinner j ⟨z,hKU hz⟩ w]
    exact ((hv j).2.1 ⟨z,hKU hz⟩ hz w).1
  · intro j z hz
    have he := hvalues j ⟨z,hKU hz⟩
    exact congrArg (fun y : SliceManifold F (v j) n => (y : F.regularPart)) he
  · dsimp [R]
    linarith
  · apply Filter.Eventually.of_forall
    intro j
    have he := hvalues j ⟨p,hpU⟩
    rw [he]
    rw [← SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat]
    exact (hv j).2.2
  · exact isCompact_Icc
  · exact fun z hz => hsurv z (hKU hz)
  · exact Filter.Eventually.of_forall (fun j => (hv j).1)

end RicciFlow.VolumeDichotomy
