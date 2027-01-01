/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SectionalFrameTransport
import RicciFlow.VolumeDichotomy.CenteredFlowChartCurvature
import RicciFlow.VolumeDichotomy.CenteredLimitBounds
import RicciFlow.VolumeDichotomy.LocalSignRecenter

/-! # Recentered horizontal curvature belongs to the original cluster set -/

noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private theorem mem_horizontalLimits_of_eventual_frames (z : ℕ → M)
    (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ) {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hf : Tendsto (fun n => f (z n)) atTop atTop)
    (hQ : Tendsto (fun n => metricScalarAt g (z n) / f (z n)) atTop (𝓝 0))
    (hA : Tendsto A atTop (𝓝 B))
    (hp : ∀ᶠ n in atTop, ∃ p : ScalarSectionalFrame g f, p.center = z n ∧ p.matrix = A n) :
    B ∈ horizontalSectionalLimits g f := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  choose p hz hmat using fun n : ℕ => hN (n + N) (by omega)
  apply mem_sectionalClusterSet_iff.mpr
  refine ⟨p, ?_, ?_, ?_⟩
  · simpa only [hz] using! hf.comp (tendsto_add_atTop_nat N)
  · simpa only [hz] using! hQ.comp (tendsto_add_atTop_nat N)
  · simpa only [hmat] using! hA.comp (tendsto_add_atTop_nat N)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- At a fixed point and time in a positive-scalar regular patch, the limiting
horizontal Hodge matrix divided by the patch scalar is attained by an escaping
sequence on the original shrinker. All maps and scale factors come from the
same spacetime chart. An increasing subsequence allows frame compactness. -/
theorem centeredChart_normalized_hodge_mem_horizontalSectionalLimits
    (hn : normalizedGradientRicciSoliton g f) (x : ℕ → M)
    {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
    (hh : 0 < h) (hsmall : h < m / 4)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n)))
      x (-h) h (by linarith) r R)
    (k : ℕ → ℕ) (hk : StrictMono k) {s : ℝ} (hs : s ∈ Icc (-h) h) (y : c.domain.M)
    (b : ℕ → Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) y)) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hpos : 0 < metricScalarAt (c.flow.base.metric s) y) :
    let Q := fun n => metricScalarAt g (x (c.seq (k n)))
    let f₀ := fun n => f (x (c.seq (k n)))
    let G := fun n => localPullMetric (localSignScaledMetric hn (Q n)
      (hm.trans_le (hfloor _)) s) (c.chartMap (k n)) (c.localDiffeo (k n))
    let U := fun n => localPullPotential (localSignCenteredPotential hn (Q n) (f₀ n) s)
      (c.chartMap (k n)) (c.localDiffeo (k n))
    (∃ C : ℝ, ∀ᶠ n in atTop, |U n y| ≤ C) →
    (∀ᶠ n in atTop, ∀ i j, (G n).inner y (b n i) (b n j) = if i = j then 1 else 0) →
    (∀ᶠ n in atTop, b n 0 = potentialUnitNormal (G n) (U n) y) →
    Tendsto (fun n => pointwiseHorizontalHodgeMatrix (G n) y (fun i => b n i.succ)) atTop (𝓝 B) →
      (metricScalarAt (c.flow.base.metric s) y)⁻¹ • B ∈ horizontalSectionalLimits g f := by
  intro Q f₀ G U hU hON hN hB
  obtain ⟨C, hC⟩ := hU
  let w := fun n => c.chartMap (k n) y
  let ρ := fun n => metricScalarAt (localSignScaledMetric hn (Q n)
    (hm.trans_le (hfloor _)) s) (w n)
  let T := metricScalarAt (c.flow.base.metric s) y
  have ht : Tendsto ρ atTop (𝓝 T) := (c.scalar_tendsto hs y).comp hk.tendsto_atTop
  have hsub := c.seq_strict.tendsto_atTop.comp hk.tendsto_atTop
  have hff : Tendsto f₀ atTop atTop := hf.comp hsub
  have hposf : ∀ᶠ n in atTop, 0 < f₀ n := hff.eventually_gt_atTop 0
  have hratio : Tendsto (fun n => Q n / f₀ n) atTop (𝓝 0) := hq.comp hsub
  have htime : |s| ≤ h := abs_le.mpr hs
  have hforward : s ≤ m / 2 := by linarith [hs.2]
  have hss (n : ℕ) : s < Q n := by
    have := hfloor (c.seq (k n))
    dsimp only [Q]
    linarith [hs.2]
  have hF := centeredLimit_canonical_potential_ratio_one hn Q f₀ (fun _ => s) w hm
    (fun _ => hfloor _) hposf hff hC (Eventually.of_forall fun _ => htime)
  have hupper : ∀ᶠ n in atTop, ρ n ≤ T + 1 :=
    (ht.eventually_lt_const (by linarith)).mono fun _ he => he.le
  obtain ⟨hes, hrat⟩ := localSign_canonical_recenter_sequence hn Q f₀ (fun _ => s) w hm hh.le
    (show 0 ≤ T + 1 by linarith [show 0 < T from hpos]) (fun _ => hfloor _) hposf
    (fun _ => htime) (fun _ => hforward) hff hratio hF hupper
  apply mem_horizontalLimits_of_eventual_frames _ _ hes hrat ((ht.inv₀ hpos.ne').smul hB)
  filter_upwards [hposf, ht.eventually_const_lt hpos, hON, hN] with n hfn hrn hon hnormal
  exact exists_scalarSectionalFrame_of_canonical_chart hn (hm.trans_le (hfloor _)) (hss n)
    hfn (c.chartMap (k n)) (c.localDiffeo (k n)) y hrn (b n) hon hnormal

end RicciFlow.VolumeDichotomy
