/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineDirectionalHeatLimit
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Commuting the original closed-flow kernel with differentiation

The test and its initial directional derivative are propagated by the
actual kernel of each row. Smooth initial-data attainment identifies the
seed at the first time. No extra forward solution is chosen.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Geometry.Operator RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The true heat semigroup applied to the initial gradient pairing agrees
asymptotically, in the original distinguished measure, with the later
gradient pairing of the true propagated seed. This holds at each pair
of fixed strict-past times for the same sequence of strong coordinates. -/
theorem closedStrongLine_actual_kernel_directional_difference
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {s d : ℝ} (hsd : s ≤ d) (hd : d < h)
    (φ : ℕ → N → ℝ) (hφ : ∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ n)) (C : ℝ) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    let ν (n : ℕ) (t : ℝ) := conjugateKernelMeasure (g n) (K n) h (p n) t
    let D (n : ℕ) (t : ℝ) (w : N → ℝ) (x : N) :=
      (g n t).inner x (gradientFun (g n t) (y n 0 t) x) (gradientFun (g n t) w x)
    let P (n : ℕ) := kernelEvolution (g n) (K n) s
    let diff (n : ℕ) (x : N) := P n (D n s (φ n)) d x - D n d (P n (φ n) d) x
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    (∀ᶠ n in atTop, (∫ x, normGradSqFun (g n s) (φ n) x ∂ν n s) ≤ C) →
      (∀ᶠ n in atTop, Integrable (fun x => |diff n x|) (ν n d)) ∧
        Tendsto (fun n => ∫ x, |diff n x| ∂ν n d) atTop (𝓝 0) := by
  intro K ν D P diff hy hc
  let u (n : ℕ) := P n (φ n)
  let v (n : ℕ) := P n (D n s (φ n))
  let heat (n : ℕ) (w : ℝ → N → ℝ) :=
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ) ∧
      ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun q => w q x) (sliceLaplacian (g n) t (w t) x) t
  let k := closedStrongLineAdmissibleDefect δ
  have hk := closedStrongLineAdmissibleDefect_tendsto hlim
  have hinv : Tendsto (fun n => (k n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hk, Eventually.of_forall (closedStrongLineAdmissibleDefect_pos δ)⟩)
  have good : ∀ᶠ n in atTop, heat n (u n) ∧ heat n (v n) ∧
      Integrable (fun x => |diff n x|) (ν n d) := by
    filter_upwards [hy, hk.eventually (Iio_mem_nhds (sub_pos.mpr hd)),
      hinv.eventually (eventually_gt_atTop (h - s))] with n hn hb hl
    have sub : Icc s d ⊆ Icc (splittingStart h (k n) 1) (splittingEnd h (k n) 1) := by
      change k n < h - d at hb
      change h - s < (k n)⁻¹ at hl
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      exact Icc_subset_Icc (by linarith only [hl]) (by linarith only [hb])
    have hband := sub.trans (closedStrongLineAdmissibleDefect_window hh δ n)
    have ha : -((n : ℝ) + 1) < h := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
      (hg n).locallySmooth _ (left_mem_Icc.mpr ha.le) h (right_mem_Icc.mpr ha.le) ha.le
    have hstart := (hband (left_mem_Icc.mpr hsd)).1
    have hs : s ∈ Ico (-((n : ℝ) + 1)) h := ⟨hstart, hsd.trans_lt hd⟩
    have evolved (w : N → ℝ) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) : heat n (P n w) :=
      ⟨(hK.smoothInitial s hs w hw).mono (prod_mono (Icc_subset_Icc le_rfl hd.le) subset_rfl),
        fun t ht x => (hK.solvesContinuousData s hs w hw.continuous).equation t
          ⟨ht.1, ht.2.trans hd⟩ x⟩
    have slice {w : ℝ → N → ℝ} (hw : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (Function.uncurry w) (Icc s d ×ˢ univ)) (t : ℝ) (ht : t ∈ Icc s d) :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (w t) :=
      contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun x _ => ⟨ht, mem_univ x⟩))
    have hyreg := (hn.smooth 0).mono (prod_mono sub subset_rfl)
    have smoothD (t : ℝ) (ht : t ∈ Icc s d) (w : N → ℝ) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (D n t w) :=
      contMDiff_g_inner_of_smooth_sections (g n t)
        (gradG (g n t) ⟨_, slice hyreg t ht⟩) (gradG (g n t) ⟨w, hw⟩)
    have hu := evolved (φ n) (hφ n)
    have hv := evolved _ (smoothD s (left_mem_Icc.mpr hsd) _ (hφ n))
    have hdt := right_mem_Icc.mpr hsd
    let : IsProbabilityMeasure (ν n d) := hK.isProbabilityMeasure_conjugate
      (hband hdt).1 hd.le le_rfl (p n)
    refine ⟨hu, hv, ?_⟩
    have cont := (slice hv.1 d hdt).continuous.sub (smoothD d hdt _ (slice hu.1 d hdt)).continuous
    exact cont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨good.mono (fun _ hgood => hgood.2.2), ?_⟩
  apply closedStrongLine_directional_heat_difference_tendsto hh g hg p hlim y hsd hd u v C hy
  filter_upwards [good, hc] with n hgood hbound
  have hu0 : u n s = φ n := funext (kernelEvolution_self (g n) (K n) s (φ n))
  refine ⟨hgood.1, hgood.2.1, ?_, ?_⟩
  · intro x
    rw [hu0]
    exact kernelEvolution_self (g n) (K n) s _ x
  · rw [hu0]
    exact hbound

end RicciFlow.VolumeDichotomy
