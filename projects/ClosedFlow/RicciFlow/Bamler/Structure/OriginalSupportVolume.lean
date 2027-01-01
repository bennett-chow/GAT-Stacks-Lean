/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSupportRegularBalls
import RicciFlow.Bamler.Volume.OriginalNoncollapseInterval
import RicciFlow.Bamler.Structure.OriginalParabolicEntropy
/-! # Uniform original support volume from entropy
Original curvature radius and the Nash anchor give a positive sequence-uniform
volume floor for the actual strict-past support regular-spacetime ball at full R.
A smaller auxiliary ball estimates volume without changing the target radius.
Only an admitted past window is used; no future-window containment is imposed.
These are input bridges for corrected Bamler III §15(g), not its limiting theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Bamler.Structure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal
universe u
namespace Bamler.SmoothFlow
open MetricFlow
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {K : KernelFunction M}
attribute [local instance] borelOf
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- Original entropy and curvature give a volume floor for the support ball at full R. -/
theorem sliceVolume_ball_ge_of_entropy_curvatureRadius_supportPast
    {D : RealTimeInterval} (Q : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : D.carrier.OrdConnected) (hregular : interior D.carrier ⊆ D.regular)
    (hl : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn Q.base.metric D.carrier)
    (hK : IsEvolvingHeatKernelOn Q.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hD hf hK).conjugateHeatKernelOfGreatest hT pole)).flow.restrict
        (inter_subset_left : D.carrier ∩ Iio T ⊆ D.carrier)
    let c := ricciFlowHeatKernelSupportPastRegularChart hD hl hf hK hT pole
    ∀ (hIn : (D.carrier ∩ Iio T).Nontrivial)
      (hcompat : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (t : ↥(D.carrier ∩ Iio T)) (x : M) {ρ R τ Y : ℝ},
      0 < ρ → ρ ≤ R → ρ ^ 2 ≤ τ → Icc ((t : ℝ) - τ) t ⊆ D.carrier →
      ENNReal.ofReal ((n : ℝ) * ρ) < curvatureRadius Q x t →
      -Y ≤ pointedNashEntropy Q.base.metric K (t - τ) t x →
      let α := noncollapseVolumeConstant n * Real.exp (-Y) * ρ ^ n
      0 < α ∧ ENNReal.ofReal α ≤
        (F.regularPartSpacetime (hD.inter ordConnected_Iio) hIn hcompat).sliceVolume t
          ((F.regularPartSpacetime (hD.inter ordConnected_Iio) hIn hcompat).sliceBall
            (c.toRegularPartChart (x, ⟨t, t.2, self_mem_nhdsWithin⟩)) R) := by
  intro F c hIn hcompat t x ρ R τ Y hρ hρR hscale hslab hradius hN α
  have hv := volume_ball_ge_of_curvatureRadius_and_entropy_on_interval Q hD hregular hf hK
    hρ hscale hslab (by simpa only [finrank_euclideanSpace_fin] using NeZero.pos n) x
    (by simpa only [finrank_euclideanSpace_fin] using hradius) hN
  let μ := riemannianVolumeMeasure (𝓡 n) M (Q.base.metric t)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hsmall : ENNReal.ofReal α ≤ μ (riemannianBallOf (Q.base.metric t) x ρ) := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    simpa only [finrank_euclideanSpace_fin, sliceVolume, Measure.real] using hv
  refine ⟨mul_pos (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _))
    (pow_pos hρ n), ?_⟩
  have hbig : ENNReal.ofReal α ≤ μ (riemannianBallOf (Q.base.metric t) x R) :=
    hsmall.trans (measure_mono fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal hρR))
  exact hbig.trans_eq (sliceVolume_ball_ricciFlowHeatKernelSupportPast
    hD hl hf hK hT pole hIn hcompat t x R).symm

end Bamler.SmoothFlow
namespace RicciFlow.Bamler.Structure
open _root_.Bamler.MetricFlow _root_.Bamler.SmoothFlow
private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- One explicit positive volume floor works eventually for all actual source support balls. -/
theorem uniform_supportPast_ball_volume_of_original_parabolicNeighborhood
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {a T τ₀ R Y : ℝ} (A Tm δ : ℝ≥0) (hδ : 0 < δ) (hR : 0 < R)
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole x : ∀ k, M k)
    (t : ∀ k, ↥((D k).carrier ∩ Iio T))
    (hslab : ∀ᶠ k in atTop, Icc a T ⊆ (D k).carrier)
    (hwait : a ≤ T - Tm - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a ≤ T - τ₀)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
    (hmem : ∀ᶠ k in atTop, ∃ hb : T - Tm ∈ (D k).carrier,
      (⟨⟨t k, (t k).2.1⟩, x k⟩ : (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
        (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
          ⟨⟨T, (hT k).1⟩, pole k⟩ A Tm 0 hb)
    (hradius : ∀ᶠ k in atTop, ENNReal.ofReal R < curvatureRadius (Q k) (x k) (t k)) :
    let ρ := min (R / (2 * n)) (Real.sqrt δ)
    let B := waitingTransportNashBudget n Y (A / NNReal.sqrt δ) (Tm / δ)
    let α := noncollapseVolumeConstant n * Real.exp (-B) * ρ ^ n
    0 < α ∧ ∀ᶠ k in atTop,
      let F := (_root_.Bamler.MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))).flow.restrict
            (inter_subset_left : (D k).carrier ∩ Iio T ⊆ (D k).carrier)
      let c := ricciFlowHeatKernelSupportPastRegularChart
        (hi k) (hleft k) (hf k) (hK k) (hT k) (pole k)
      ∀ (hIn : ((D k).carrier ∩ Iio T).Nontrivial)
        (hcompat : ∀ b d : F.RegularChart, b.toRegularPartChart.Compatible d.toRegularPartChart),
        ENNReal.ofReal α ≤
          (F.regularPartSpacetime ((hi k).inter ordConnected_Iio) hIn hcompat).sliceVolume (t k)
            ((F.regularPartSpacetime ((hi k).inter ordConnected_Iio) hIn hcompat).sliceBall
              (c.toRegularPartChart (x k, ⟨t k, (t k).2, self_mem_nhdsWithin⟩)) R) := by
  intro ρ B α
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hρ : 0 < ρ := lt_min (div_pos hR (mul_pos two_pos hn)) (Real.sqrt_pos.mpr hd)
  have hnρ : (n : ℝ) * ρ ≤ R / 2 := by
    calc
      _ ≤ (n : ℝ) * (R / (2 * n)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hn.le
      _ = R / 2 := by field_simp
  have hρR : ρ ≤ R := by nlinarith
  have hsmall : ρ ^ 2 ≤ (δ : ℝ) := by
    have h := (sq_le_sq₀ hρ.le (Real.sqrt_nonneg (δ : ℝ))).2 (min_le_right _ _)
    simpa only [Real.sq_sqrt δ.coe_nonneg] using h
  refine ⟨mul_pos (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _))
    (pow_pos hρ n), ?_⟩
  filter_upwards [hslab, hN, hmem, hradius] with k hsk hNk hmk hrk
  intro F c hIn hcompat
  obtain ⟨hb, hmk⟩ := hmk
  have htarget := pointedNashEntropy_ge_of_original_parabolicNeighborhood
    (Q k) (hi k) (hreg k) (hf k) (hK k) ⟨T, (hT k).1⟩ ⟨t k, (t k).2.1⟩
    A Tm δ hδ hsk hwait hτ hpast hρ hsmall (pole k) (x k) hmk hNk
  have hwindow : Icc ((t k : ℝ) - ρ ^ 2) (t k) ⊆ (D k).carrier := by
    intro s hs
    apply hsk
    refine ⟨?_, hs.2.trans (t k).2.2.le⟩
    have htlow : T - Tm ≤ (t k : ℝ) := hmk.1
    linarith only [hwait, htlow, hsmall, hs.1, δ.coe_nonneg]
  have hnr : ENNReal.ofReal ((n : ℝ) * ρ) < curvatureRadius (Q k) (x k) (t k) :=
    (ENNReal.ofReal_le_ofReal (hnρ.trans (half_le_self hR.le))).trans_lt hrk
  exact (sliceVolume_ball_ge_of_entropy_curvatureRadius_supportPast (Q k)
    (hi k) (hreg k) (hleft k) (hf k) (hK k) (hT k) (pole k) hIn hcompat (t k) (x k)
    hρ hρR le_rfl hwindow hnr
    (by simpa only [finrank_euclideanSpace_fin] using htarget)).2

end RicciFlow.Bamler.Structure

