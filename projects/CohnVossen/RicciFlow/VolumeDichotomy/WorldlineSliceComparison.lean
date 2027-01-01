/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineAmbientComparison
import RicciFlow.VolumeDichotomy.WorldlinePartialMetric
import RicciFlow.VolumeDichotomy.WorldlineMetricBallComparison
import RicciFlow.VolumeDichotomy.WorldlineSpacetimeDistance

/-! # Two-sided ambient slice-distance comparison near an actual slice -/
noncomputable section
open Bundle Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Compactness of a sufficiently large actual slice ball implies two-sided
near-time ambient distance comparison. Shortcuts outside the transported chart
are excluded by the genuine first-exit theorem. No whole-slice curvature bound
or preexisting ordinary flow is assumed. -/
theorem worldline_eventually_sliceEDist_comparison {t : ℝ} (ht : t ∈ interior I) (n : ℕ)
    (p q : SliceManifold F t n) {R C : ℝ} (hC : 1 < C)
    (hcpt : IsCompact (riemannianClosedBallOf (SliceManifold.metric F t n) p R))
    (hq : q ∈ riemannianBallOf (SliceManifold.metric F t n) p R)
    (hmargin : C ^ 2 * (riemannianEDistOf (SliceManifold.metric F t n) p q).toReal < R) :
    let S := F.regularPartSpacetime hI hIn hcompat
    ∀ᶠ r in 𝓝 t,
      let d := S.sliceEDist r (S.survivalPoint (p : F.regularPart) r)
        (S.survivalPoint (q : F.regularPart) r)
      d ≤ ENNReal.ofReal C * riemannianEDistOf (SliceManifold.metric F t n) p q ∧
      riemannianEDistOf (SliceManifold.metric F t n) p q ≤ ENNReal.ofReal C * d := by
  intro S
  let g₀ := SliceManifold.metric F t n
  let K := riemannianClosedBallOf g₀ p R
  have hR : 0 < R :=
    (mul_nonneg (sq_nonneg C) ENNReal.toReal_nonneg).trans_lt hmargin
  obtain ⟨ε,hε,U,hKU,hwin,hsurv,hflow⟩ :=
    worldline_exists_open_flowBox_of_compact_slice_set F hI hIn hcompat ht hcpt
  have hpK : p ∈ K := by
    change riemannianEDistOf g₀ p p ≤ ENNReal.ofReal R
    simp only [riemannianEDistOf_self]
    exact zero_le
  have hqK : q ∈ K := by
    change riemannianEDistOf g₀ p q ≤ ENNReal.ofReal R
    exact le_of_lt hq
  have hpU := hKU hpK
  have hqU := hKU hqK
  let G := SliceManifold.flowBoxMetric hI hIn hcompat U
  have hzero : G t = g₀.restrictOpen U :=
    SliceManifold.flowBoxMetric_self hI hIn hcompat U
  have he := worldline_eventually_ambient_metric_comparison g₀ U hflow
    (Subset.refl _) (by linarith : t-ε < t) (by linarith : t < t+ε)
    hzero hcpt hKU hC
  have hnear : Icc (t-ε) (t+ε) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [he,hnear] with r hr hrW
  let hru := fun y hy => hsurv y hy hrW
  let φ := SliceManifold.flowBoxMap hI hIn hcompat U r hru
  have hφ := SliceManifold.isLocalDiffeomorph_flowBoxMap hI hIn hcompat U r hru
  have hinj := SliceManifold.injective_flowBoxMap hI hIn hcompat U r hru
  obtain ⟨Φ,hsource,_,hvalues⟩ := worldline_exists_partialDiffeomorph_of_open_carrier
    U ⟨p,hpU⟩ φ hφ hinj
  have hinner (z : U) (v : TangentSpace (𝓡 n) z) :
      (SliceManifold.metric F r n).inner (Φ z)
        (mfderiv (𝓡 n) (𝓡 n) (Φ : _ → _) (z : SliceManifold F t n) v)
        (mfderiv (𝓡 n) (𝓡 n) (Φ : _ → _) (z : SliceManifold F t n) v) =
      (G r).inner z v v := by
    have hi := worldline_partialDiffeomorph_inner_eq_open_pullback U φ hφ Φ
      (by rw [hsource]) hvalues (SliceManifold.metric F r n) z v v
    have hg := congrArg (fun k : SmoothRiemannianMetric (𝓡 n) U => k.inner z v v)
      (SliceManifold.flowBoxMetric_eq hI hIn hcompat U r hru)
    exact hi.trans hg.symm
  have hlow (z : SliceManifold F t n) (hz : z ∈ K) (v : TangentSpace (𝓡 n) z) :=
    (hr ⟨z,hKU hz⟩ hz v).1
  have hupp (z : SliceManifold F t n) (hz : z ∈ K) (v : TangentSpace (𝓡 n) z) :=
    (hr ⟨z,hKU hz⟩ hz v).2
  have hcmp := worldline_distance_comparison_on_compact_ball g₀
    (SliceManifold.metric F r n) Φ p q (zero_lt_one.trans hC) hcpt
    (by rw [hsource]; exact hKU)
    (fun z hz v => by rw [hinner ⟨z,hKU hz⟩ v]; exact hlow z hz v)
    (fun z hz v => by rw [hinner ⟨z,hKU hz⟩ v]; exact hupp z hz v) hq hmargin
  rw [hvalues ⟨p,hpU⟩,hvalues ⟨q,hqU⟩] at hcmp
  have hdist := SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat
    (φ ⟨p,hpU⟩) (φ ⟨q,hqU⟩)
  change S.sliceEDist r (S.survivalPoint (p : F.regularPart) r)
    (S.survivalPoint (q : F.regularPart) r) = _ at hdist
  rwa [hdist]

end RicciFlow.VolumeDichotomy
