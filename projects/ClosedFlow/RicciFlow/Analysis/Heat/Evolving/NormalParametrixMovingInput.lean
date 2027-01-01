/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixDiagonal

/-!
# The actual parametrix at a moving time diagonal

The input, earlier time and nonnegative time gap may all vary. Compactness is
needed only for the image of the actual finite input observations. The result
uses exactly the input's finite order, with no loss of two derivatives and no
operator-norm convergence assumption.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]

/-- The genuine finite-jet output, extended by its input at zero gap, is jointly
continuous at each diagonal point of a compact observation family. Earlier time
and input may vary independently, and exactly finite spatial order m suffices. -/
theorem NormalParametrixAtlas.continuousAt_operatorJetCurveWithDiagonal_movingInput
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {S : Set ℝ} [CompactSpace S] {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSJ : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ J ∧ s + h ∈ J)
    {P : Type*} [TopologicalSpace P]
    (φ : P → M → ℝ) (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (φ p))
    (hc : IsCompact (range (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p))))
    (s₀ : S) (p₀ : P)
    (hp : ContinuousAt (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p)) p₀) :
    ContinuousAt
      (fun z : Icc (0 : ℝ) h₀ × S × P =>
        d.operatorJetCurveWithDiagonal b g Q hJ N m z.2.1.val (φ z.2.2) (hφ z.2.2)
          (z.2.1.val + z.1.val))
      (⟨0, ⟨le_rfl, hh₀.le⟩⟩, s₀, p₀) := by
  classical
  let z₀ : Icc (0 : ℝ) h₀ × S × P := (⟨0, ⟨le_rfl, hh₀.le⟩⟩, s₀, p₀)
  let F (z : Icc (0 : ℝ) h₀ × S × P) :=
    d.operatorJetCurveWithDiagonal b g Q hJ N m z.2.1.val (φ z.2.2) (hφ z.2.2)
      (z.2.1.val + z.1.val)
  let f (p : P) := finiteChartJetObservation d.cores m (φ p) (hφ p)
  have hzero (z : Icc (0 : ℝ) h₀ × S × P) (hz : z.1.val = 0) : F z = f z.2.2 := by
    simp only [F, operatorJetCurveWithDiagonal, hz, add_zero, Function.update_self, f]
  change Tendsto F (𝓝 z₀) (𝓝 (F z₀))
  rw [hzero z₀ rfl]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := d.compact_input_limit b g hg Q hJ hJJ₀ N m hh₀ hSJ φ hφ hc
    (ε / 2) (half_pos hε)
  have hgaps := (continuous_fst.tendsto z₀).eventually
    (eventually_nhdsWithin_iff.mp hsmall)
  have hinput : Tendsto (fun z : Icc (0 : ℝ) h₀ × S × P => f z.2.2)
      (𝓝 z₀) (𝓝 (f p₀)) := hp.tendsto.comp
        (continuous_snd.comp continuous_snd).continuousAt.tendsto
  have hinputs := Metric.tendsto_nhds.mp hinput (ε / 2) (half_pos hε)
  filter_upwards [hgaps, hinputs] with z hz hzin
  have hgap : ‖F z - f z.2.2‖ < ε / 2 := by
    by_cases he : z.1.val = 0
    · rw [hzero z he, sub_self, norm_zero]
      exact half_pos hε
    · have hpos : 0 < z.1.val := lt_of_le_of_ne z.1.property.1 (Ne.symm he)
      obtain ⟨hU, hb⟩ := hz hpos z.2.1 z.2.2
      obtain ⟨hU', hv⟩ := d.operatorJetCurve_of_mem b g Q hJ N m
        z.2.1.val (φ z.2.2) (hφ z.2.2).continuous
        (hSJ z.1.val z.1.property z.2.1.val z.2.1.property).2 (by linarith)
      have hne : z.2.1.val + z.1.val ≠ z.2.1.val := by linarith
      simpa only [F, operatorJetCurveWithDiagonal, Function.update_of_ne hne, hv, f] using hb
  rw [dist_eq_norm] at hzin ⊢
  have ht := norm_sub_le_norm_sub_add_norm_sub (F z) (f z.2.2) (f p₀)
  change ‖F z - f p₀‖ < ε
  linarith

end HeatParametrix
