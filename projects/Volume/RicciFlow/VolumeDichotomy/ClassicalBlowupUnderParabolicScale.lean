/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSourceParabolicScale
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalGerm

/-! # Normalizing a classical pointed smooth blow-up on its prescribed maps -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- A classical pointed smooth singularity presentation before choosing the shrinker gauge.
The same physical flow and sequence of spatial maps give the full smooth limit on every
compact ancient slab, through time zero. -/
structure ClassicalSmoothFlowBlowup (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : M) where
  source : ClosedBlowupSource (E := E) (N := N)
  map : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N (∞ : WithTop ℕ∞)
  exhaustion : ExhaustsByOpen (fun n => (map n).source)
  base_mem : ∀ n, o ∈ (map n).source
  pointed : ∀ n, map n o = source.point n
  smooth_limit : ∀ A ≤ (0 : ℝ), ∀ p : M, ∃ V : Set E,
    IsOpen V ∧ extChartAt 𝓘(ℝ, E) p p ∈ V ∧ V ⊆ (extChartAt 𝓘(ℝ, E) p).target ∧
    (∀ᶠ n in atTop, ∀ i j z, z ∈ Icc A 0 ×ˢ V →
      ContDiffAt ℝ ∞ (source.comparisonGram map n p i j) z) ∧
    ∀ i j, MapCInfConvergenceOnCompacts (Icc A 0 ×ˢ V)
      (fun n => source.comparisonGram map n p i j)
      (fun w : ℝ × E => chartGramOnE (G w.1) p i j w.2)

namespace ClassicalSmoothFlowBlowup

/-- A positive change of scale yields the frozen canonical presentation for a normalized
family agreeing with the rescaled flow on the open interval before time one. -/
def toNormalized {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {o : M}
    (B : ClassicalSmoothFlowBlowup (N := N) G o) (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (family : ∀ t : ℝ, t < 1 →
      canonicalMetricFamily g f 1 hn.1 hn.2.1 t = scaleMetric c hc (G (t / c))) :
    ClassicalSmoothCanonicalBlowup (N := N) hn o := by
  classical
  refine ⟨B.source.multiplyScales c hc, B.map, B.exhaustion.monotone, ?_,
    B.base_mem, B.pointed, ?_⟩
  · intro x
    obtain ⟨n,hn⟩ := B.exhaustion.subset {x} isCompact_singleton
    exact ⟨n, hn n le_rfl (mem_singleton x)⟩
  · intro A hA p
    obtain ⟨V,hV,hp,inTarget,smooth,limit⟩ := B.smooth_limit (A / c) (div_nonpos_of_nonpos_of_nonneg
      hA hc.le) p
    let Z := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
    let L := Z.symm.prodCongr (ContinuousLinearEquiv.refl ℝ E)
    have time (w : ℝ × E) : L w = (w.1 / c, w.2) := by
      ext <;> simp [L, Z, div_eq_mul_inv]
    have value (x : ℝ) : Z x = c * x := by simp [Z, mul_comm]
    have maps : MapsTo L (Icc A 0 ×ˢ V) (Icc (A / c) 0 ×ˢ V) := by
      intro w hw
      rw [time]
      exact ⟨⟨div_le_div_of_nonneg_right hw.1.1 hc.le,
        div_nonpos_of_nonpos_of_nonneg hw.1.2 hc.le⟩, hw.2⟩
    have row (n : ℕ) (i j : Fin (Module.finrank ℝ E)) :
        (B.source.multiplyScales c hc).comparisonGram B.map n p i j =
          Z ∘ (B.source.comparisonGram B.map n p i j) ∘ L := by
      funext w
      simpa only [Function.comp_apply, time, value] using
        B.source.comparisonGram_multiplyScales c hc B.map n p i j w
    refine ⟨V,hV,hp,inTarget,?_,?_⟩
    · filter_upwards [smooth] with n hs i j w hw
      rw [row]
      exact Z.contDiff.contDiffAt.comp w
        ((hs i j (L w) (maps hw)).comp w L.contDiff.contDiffAt)
    · intro i j
      have cv := mapCInfConvergence_linear_equivs L Z maps (limit i j)
      apply cv.congr_eventually_germ
      · intro K _ _
        exact Eventually.of_forall (fun n w _ => Filter.EventuallyEq.of_eq (row n i j))
      · intro w hw
        have below : w.1 < 1 := hw.1.2.trans_lt zero_lt_one
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds below)]
          with z hz
        simp only [time, value, family _ hz, chartGramOnE, chartGramMatrix_apply,
          scaleMetric_inner]

end ClassicalSmoothFlowBlowup
end RicciFlow.VolumeDichotomy
