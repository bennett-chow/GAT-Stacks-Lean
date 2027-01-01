/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalNoncollapseChart
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.Structure.OriginalParabolicEntropy

/-! # Positive original curvature-radius liminf supplies a smooth-convergence witness

An actual original P-star neighborhood and Nash anchor give a common entropy
budget. A positive curvature-radius liminf supplies a sufficiently small scale;
actual original charts then give one eventual positive volume floor. This is
an input to IIIv2 Cl_rrm_RRstar_conv(a), not its full original-setup application.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure
open Filter _root_.Bamler _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Volume
open scoped _root_.Topology
universe u v
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    MeasurableSpace (M k) := borel (M k)
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    BorelSpace (M k) := ⟨rfl⟩

private theorem smoothSequenceAtScale
    {n : ℕ} [NeZero n]
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
  [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, CompactSpace (M k)]
  [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {a T τ₀ ρ Y : ℝ} (A Tm δ : ℝ≥0) (hd : 0 < δ)
    (hT : ∀ k, IsGreatest (D k).carrier T)
    (hslab : ∀ᶠ k in atTop, Icc a T ⊆ (D k).carrier)
    (hwait : a ≤ T - Tm - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a ≤ T - τ₀)
    (hρ : 0 < ρ) (hsmall : ρ ^ 2 ≤ δ) (p : ∀ k, M k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (hbelow : ¬ IsGreatest Iinf (xInf.time : ℝ))
    (hlo : a < (xInf.time : ℝ) - ρ ^ 2) (hhi : (xInf.time : ℝ) + ρ ^ 2 < T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (p k))
    ∀ {𝓐 J : Set ℝ},
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) :=
        fun o => match o with | none => Pinf | some k => sources k
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐)
        (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
        (hcompat : RegularPartsCompatible P) (x : ∀ k, (sources k).flow.SpaceTime),
        C.PointConvergesWithin (fun o => (extend (P := P) xInf x o).time)
          (fun o => (extend (P := P) xInf x o).point) J →
        (∀ᶠ k in atTop, ∃ hb : T - Tm ∈ (D k).carrier,
          (⟨(x k).time, (x k).point.val⟩ :
              (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
            (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
              ⟨⟨T, (hT k).1⟩, p k⟩ A Tm 0 hb) →
        (∀ᶠ k in atTop, ENNReal.ofReal ((n : ℝ) * ρ) <
          curvatureRadius (S k) (x k).point.val (x k).time) →
        IsSmoothAt C J hI hIn hcompat xInf := by
  intro sources 𝓐 J domains P C hI hIn hcompat x hx hmem hcurv
  let B := waitingTransportNashBudget n Y (A / NNReal.sqrt δ) (Tm / δ)
  let α := noncollapseVolumeConstant n * Real.exp (-B) * (ρ / 2) ^ n
  have hα : 0 < α := mul_pos
    (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _))
    (pow_pos (half_pos hρ) _)
  have hwindow : ∀ᶠ k in atTop,
      Icc ((x k).time - ρ ^ 2) ((x k).time + ρ ^ 2) ⊆ (D k).carrier ∩ Iio T := by
    have hl : a + ρ ^ 2 < (xInf.time : ℝ) := by linarith only [hlo]
    have hu : (xInf.time : ℝ) < T - ρ ^ 2 := by linarith only [hhi]
    filter_upwards [hslab, hx.1.eventually (eventually_gt_nhds hl),
      hx.1.eventually (eventually_lt_nhds hu)] with k hsk hk₁ hk₂
    dsimp only [SmoothConvergence.extend] at hk₁ hk₂
    intro z hz
    have hzT : z < T := by linarith only [hz.2, hk₂]
    exact ⟨hsk ⟨by linarith only [hz.1, hk₁], hzT.le⟩, hzT⟩
  have hall : ∀ᶠ k in atTop, x k ∈ (P (some k)).flow.regularPart ∧
      RegularUnscathed hI hIn hcompat (some k) (x k) (ρ / 2) ∧
      RegularCurvatureBound hI hIn hcompat (some k) (x k) (ρ / 2) ∧
      ENNReal.ofReal α ≤ regularBallVolume hI hIn hcompat (some k) (x k) (ρ / 2) := by
    filter_upwards [hmem, hcurv, hwindow, hslab, hN] with k hmk hck hwk hsk hNk
    obtain ⟨hb, hmk⟩ := hmk
    let c := ricciFlowHeatKernelSupportRegularChart (hi k) (hleft k) (hf k) (hK k) (hT k) (p k)
    have ht : ((x k).time : ℝ) ∈ (D k).carrier ∩ Iio T :=
      hwk ⟨sub_le_self _ (sq_nonneg ρ), le_add_of_nonneg_right (sq_nonneg ρ)⟩
    have htarget := pointedNashEntropy_ge_of_original_parabolicNeighborhood
      (S k) (hi k) (hreg k) (hf k) (hK k) ⟨T,(hT k).1⟩ (x k).time A Tm δ hd
      hsk hwait hτ hpast hρ hsmall (p k) (x k).point.val hmk hNk
    rw [finrank_euclideanSpace_fin] at htarget
    have hv := regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius
      (S k) (hi k) (hreg k) (hleft k) (hf k) (hK k) (x k).point.val hρ
      (show (ρ / 2) ^ 2 ≤ ρ ^ 2 by nlinarith [sq_nonneg ρ])
      (fun z hz => (hwk ⟨hz.1, hz.2.trans (le_add_of_nonneg_right (sq_nonneg ρ))⟩).1)
      hck (fun z hz => (hwk hz).1) htarget
    have hopen : Icc ((x k).time - ρ ^ 2) ((x k).time + ρ ^ 2) ⊆ c.openTimes := by
      intro z hz
      exact ⟨hwk hz, inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (hwk hz).2))⟩
    have heq : c.toSpaceTime ((x k).point.val, ⟨(x k).time, ht⟩) = x k := by
      rfl
    have hc := regularClauses_of_bounds (P := P) (o := some k) hI hIn hcompat
      c (x k).point.val ht hρ hv.2.1 hopen
    rw [heq] at hc
    exact hc
  exact ⟨{
    scale := ρ / 2
    scale_pos := half_pos hρ
    point := x
    converges := hx
    regular := hall.mono fun _ h => h.1
    unscathed := hall.mono fun _ h => h.2.1
    curvature := hall.mono fun _ h => h.2.2.1
    volume := (ENNReal.ofReal_pos.mpr hα).trans_le
      (le_liminf_of_le (by isBoundedDefault) (hall.mono fun _ h => h.2.2.2))
    terminal := fun h => absurd h hbelow}⟩
private theorem positive_scale_of_liminf {f : ℕ → ℝ≥0∞}
    (hf : 0 < liminf f atTop) {n : ℕ} (hn : 0 < n)
    {a t T δ : ℝ} (hat : a < t) (htT : t < T) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 ≤ δ ∧ a < t - ρ ^ 2 ∧ t + ρ ^ 2 < T ∧
      ∀ᶠ k in atTop, ENNReal.ofReal ((n : ℝ) * ρ) < f k := by
  obtain ⟨c, _, hc, hcf⟩ := ENNReal.lt_iff_exists_real_btwn.mp hf
  have hcpos : 0 < c := ENNReal.ofReal_pos.mp hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let ρ := min (c / (2 * n))
    (min (Real.sqrt δ / 2) (min (Real.sqrt (t - a) / 2) (Real.sqrt (T - t) / 2)))
  have hρ : 0 < ρ := lt_min (div_pos hcpos (by positivity))
    (lt_min (half_pos (Real.sqrt_pos.mpr hδ))
      (lt_min (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr hat)))
        (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr htT)))))
  have hρc : ρ ≤ c / (2 * n) := min_le_left _ _
  have hρδ : ρ ≤ Real.sqrt δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρa : ρ ≤ Real.sqrt (t - a) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρT : ρ ≤ Real.sqrt (T - t) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsδ : ρ ^ 2 < δ := by
    have hh : ρ < Real.sqrt δ := hρδ.trans_lt (half_lt_self (Real.sqrt_pos.mpr hδ))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg δ)).mpr hh
    simpa only [Real.sq_sqrt hδ.le] using h
  have hsa : ρ ^ 2 < t - a := by
    have hh := hρa.trans_lt (half_lt_self (Real.sqrt_pos.mpr (sub_pos.mpr hat)))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg (t - a))).mpr hh
    simpa only [Real.sq_sqrt (sub_nonneg.mpr hat.le)] using h
  have hsT : ρ ^ 2 < T - t := by
    have hh := hρT.trans_lt (half_lt_self (Real.sqrt_pos.mpr (sub_pos.mpr htT)))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg (T - t))).mpr hh
    simpa only [Real.sq_sqrt (sub_nonneg.mpr htT.le)] using h
  refine ⟨ρ, hρ, hsδ.le, by linarith only [hsa], by linarith only [hsT], ?_⟩
  have hnc : (n : ℝ) * ρ < c := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * n by positivity)).mp hρc
    nlinarith only [h, hcpos]
  exact (eventually_lt_of_lt_liminf hcf).mono fun k hk =>
    (ENNReal.ofReal_le_ofReal hnc.le).trans_lt hk

/-- Positive original radius liminf supplies smooth convergence at a nonterminal limit. -/
theorem isSmoothAt_of_original_parabolicNeighborhood_curvatureRadius_liminf_pos
    {n : ℕ} [NeZero n]
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
  [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, CompactSpace (M k)]
  [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {a T τ₀ Y : ℝ} (A Tm δ : ℝ≥0) (hd : 0 < δ)
    (hT : ∀ k, IsGreatest (D k).carrier T)
    (hslab : ∀ᶠ k in atTop, Icc a T ⊆ (D k).carrier)
    (hwait : a ≤ T - Tm - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a ≤ T - τ₀)
    (p : ∀ k, M k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (hbelow : ¬ IsGreatest Iinf (xInf.time : ℝ))
    (hat : a < (xInf.time : ℝ)) (htT : (xInf.time : ℝ) < T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (p k))
    ∀ {𝓐 J : Set ℝ},
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) :=
        fun o => match o with | none => Pinf | some k => sources k
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐)
        (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
        (hcompat : RegularPartsCompatible P) (x : ∀ k, (sources k).flow.SpaceTime),
        C.PointConvergesWithin (fun o => (extend (P := P) xInf x o).time)
          (fun o => (extend (P := P) xInf x o).point) J →
        (∀ᶠ k in atTop, ∃ hb : T - Tm ∈ (D k).carrier,
          (⟨(x k).time, (x k).point.val⟩ :
              (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
            (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
              ⟨⟨T, (hT k).1⟩, p k⟩ A Tm 0 hb) →
        0 < liminf (fun k => curvatureRadius (S k) (x k).point.val (x k).time) atTop →
        IsSmoothAt C J hI hIn hcompat xInf := by
  intro sources 𝓐 J domains P C hI hIn hcompat x hx hmem hcurv
  obtain ⟨ρ, hρ, hsmall, hlo, hhi, hcurv'⟩ := positive_scale_of_liminf hcurv
    (NeZero.pos n) hat htT (show (0 : ℝ) < δ from hd)
  exact smoothSequenceAtScale Pinf xInf S hi hreg hleft hf hK A Tm δ hd hT hslab
    hwait hτ hpast hρ hsmall p hN hbelow hlo hhi C hI hIn hcompat x hx hmem hcurv'
end RicciFlow.Bamler.Structure
