/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredPotentialBoundsOnChart
import RicciFlow.VolumeDichotomy.CenteredLimitCoordinates
import RicciFlow.VolumeDichotomy.SectionalEvolutionNativeFrames
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Zeroth-order bounds for the coordinate differential on the centered chart -/

noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- In a fixed coordinate chart, bounded geometric gradient length gives a
uniform coordinate differential bound by the diagonal Gram coefficients. -/
theorem centeredCoordinateDifferential_bound_of_normGradSq
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g₀ gref : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hc : MetricCInfConvergenceOnCompacts g g₀ gref) (p : N)
    (u : ℕ → C^∞⟮𝓘(ℝ, E), N; ℝ⟯) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target)
    (hgrad : ∀ᶠ n in atTop, ∀ z ∈ K, normGradSqFun (g n) (u n)
      ((extChartAt 𝓘(ℝ, E) p).symm z) ≤ 4) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖centeredCoordinateDifferential (scalarOnE (I := 𝓘(ℝ, E)) p (u n)) z‖ ≤ C := by
  let e := extChartAt 𝓘(ℝ, E) p
  have hT := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p
  have hb (i : Fin (Module.finrank ℝ E)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n z, z ∈ K →
      chartGramOnE (g n) p i i z ≤ C := by
    obtain ⟨C, hn, hh⟩ := (chartGram_mapCInf_of_metricConvergence g g₀ gref hc p i i
      ).exists_iteratedFDeriv_bound hT (fun n => chartGramOnE_contDiffOn (g n) p i i)
        (chartGramOnE_contDiffOn g₀ p i i) hK hKt
    exact ⟨C 0, hn 0, fun n z hz => (le_abs_self _).trans (by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hh 0 n z hz)⟩
  choose C hC hgram using hb
  let D := ∑ i, 2 * Real.sqrt (C i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨D, ?_⟩
  filter_upwards [hgrad] with n hn
  intro z hz
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro i
  let y := e.symm z
  let v := chartBasisVecFiber (I := 𝓘(ℝ, E)) p i y
  have ht : z ∈ e.target := hKt hz
  have he : e y = z := e.right_inv ht
  have hsrc : y ∈ (chartAt E p).source := by
    simpa only [← extChartAt_source_eq_chartAt_source (I := 𝓘(ℝ, E))] using e.map_target ht
  have hd := mfderiv_chartBasisVecFiber_of_mdifferentiableAt p
    ((u n).contMDiff.mdifferentiableAt (by simp) (x := y)) hsrc
    (show e y ∈ interior e.target by rw [he, hT.interior_eq]; exact ht) i
  change _ = partialDeriv i (scalarOnE (I := 𝓘(ℝ, E)) p (u n)) (e y) at hd
  rw [he] at hd
  change ‖partialDeriv i (scalarOnE (I := 𝓘(ℝ, E)) p (u n)) z‖ ≤ _
  rw [← hd, ← inner_gradFun, Real.norm_eq_abs]
  apply (Riemannian.abs_inner_le_sqrt_mul_sqrt (g n) y _ v).trans
  have hleft : Real.sqrt (normGradSqFun (g n) (u n) y) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by rw [show (2:ℝ)^2 = 4 by norm_num]; exact hn z hz⟩
  exact (mul_le_mul hleft (Real.sqrt_le_sqrt (hgram i n z hz)) (Real.sqrt_nonneg _)
    (by norm_num)).trans (Finset.single_le_sum (f := fun i => 2 * Real.sqrt (C i))
      (fun _ _ => by positivity) (Finset.mem_univ i))

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A single coordinate neighborhood at the center supplies the zeroth-order
hypotheses of the coordinate bootstrap, including the functions themselves. -/
theorem CenteredSmoothFlowChart.exists_centered_coordinate_bounds
    (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M} {m h r R : ℝ} (hm : 0 < m)
    (hfloor : ∀ n, m ≤ metricScalarAt g (x n)) (hh : 0 < h)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
      (-h) h (by linarith) r R) (hf : Tendsto (fun n => f (x n)) atTop atTop) :
    let p := c.domain.basepoint
    let e := extChartAt 𝓘(ℝ, E) p
    let u := fun n => scalarOnE (I := 𝓘(ℝ, E)) p (c.rowPotential hn n 0)
    ∃ W : Set E, IsOpen W ∧ e p ∈ W ∧ W ⊆ e.target ∧
      (∀ᶠ n in atTop, ∀ z ∈ W, |u n z| ≤ 3) ∧
      ∀ K : Set E, IsCompact K → K ⊆ W → ∃ C : ℝ,
        ∀ᶠ n in atTop, ∀ z ∈ K, ‖centeredCoordinateDifferential (u n) z‖ ≤ C := by
  intro p e u
  obtain ⟨V, hV, hp, hB⟩ := c.exists_open_zero_potential_bounds hn hm hfloor hh hf
  let W := interior (e.target ∩ e.symm ⁻¹' V)
  have hpt : e p ∈ e.target := e.map_source (mem_extChartAt_source (I := 𝓘(ℝ,E)) p)
  have he : e.symm (e p) = p := e.left_inv (mem_extChartAt_source (I := 𝓘(ℝ,E)) p)
  have hV₀ : e.symm (e p) ∈ V := by rw [he]; exact hp
  have hw : e p ∈ W := mem_interior_iff_mem_nhds.mpr (inter_mem
    ((isOpen_extChartAt_target (I := 𝓘(ℝ,E)) p).mem_nhds hpt)
    ((continuousAt_extChartAt_symm (I := 𝓘(ℝ,E)) p).preimage_mem_nhds
      (hV.mem_nhds hV₀)))
  have hdom : W ⊆ e.target ∩ e.symm ⁻¹' V := interior_subset
  refine ⟨W, isOpen_interior, hw, fun z hz => (hdom hz).1, ?_, ?_⟩
  · exact hB.mono fun n hb z hz => (hb _ (hdom hz).2).1
  · intro K hK hKW
    apply centeredCoordinateDifferential_bound_of_normGradSq _ _ _ (c.metricConvergence
      (s := 0) ⟨by linarith,hh.le⟩) p _ hK (fun z hz => (hdom (hKW hz)).1)
    exact hB.mono fun n hb z hz => (hb _ (hdom (hKW hz)).2).2

end RicciFlow.VolumeDichotomy
