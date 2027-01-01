/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalTransitionDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ForwardCompactTests
import RicciFlow.Analysis.Heat.Evolving.BoundedDataEvolutionLimit
import RicciFlow.Analysis.Heat.EvolvingHeatPDE

/-! # Bounded forward heat flows in the physical canonical coordinates -/

noncomputable section
open Set Filter Function Manifold DifferentialGeometry Bamler MeasureTheory
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (H : SmoothCylindricalModel g f) {F : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  {dist : Iio (0 : ℝ) → M → M → ℝ≥0∞}
  (he : IsGeometricPresentation e dist (ContMDiff I₄ 𝓘(ℝ) ∞)
    (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
local notation "G" => canonicalMetricFamily g (-f) 0 H.complete H.steady

include he in
/-- Condition (4) of a regular chart for the physical smooth steady model,
including closed intervals ending at the final time of the heat flow. -/
theorem canonical_heat_of_bounded_heatFlow
    (J : Set ℝ) (hJ : J ⊆ Iio 0) (hconv : J.OrdConnected)
    (hleft : ∀ t ∈ J, ∃ s ∈ J, s < t) (u : (F.restrict hJ).HeatFlow)
    (hbound : ∃ B : ℝ, ∀ t y, |u.value t y| ≤ B)
    (v : ℝ → M → ℝ)
    (hv : ∀ t (ht : t ∈ J) x, v t x = u.value ⟨t, ht⟩ (e ⟨t, hJ ht⟩ (Φ t x)))
    (c : ℝ) (hc : c ∈ J) (d : ℝ) (hd : d ∈ J) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily G) v := by
  obtain ⟨s,hs,hsc⟩ := hleft c hc
  have hsd := hsc.trans_le hcd
  have hJsd : Icc s d ⊆ J := hconv.out hs hd
  obtain ⟨B,hB⟩ := hbound
  let w := fun t x => v t x + (B+1)
  let a : Iio (0 : ℝ) := ⟨s,hJ hs⟩
  obtain ⟨K,hK⟩ := H.exists_canonical_twoTime_kernel (show s < d+1 by linarith)
  obtain ⟨φ,hφc,hφb,hφlim⟩ := exists_forward_compact_tests (I := I₄) e hJ u hleft B hB ⟨s,hs⟩
  let ψ := fun n => (φ n : M → ℝ) ∘ Φ s
  have hb0 : 0 ≤ 2 * (B+1) := (hφb 0 ((Φ s).symm (Classical.arbitrary M))).1.trans
    (hφb 0 _).2
  have hlim (t : ℝ) (ht : t ∈ Ioc s d) (x : M) :
      Tendsto (fun n => compactDataEvolution G K s (ψ n) t x) atTop (𝓝 (w t x)) := by
    have htJ := hJsd (Ioc_subset_Icc_self ht)
    let q : Iio (0 : ℝ) := ⟨t,hJ htJ⟩
    have heq (n : ℕ) : kernelEvolutionIn e a (φ n) t (Φ t x) =
        compactDataEvolution G K s (ψ n) t x :=
      kernelEvolutionIn_eq_canonical_compactData g f H.complete H.steady e he hK a q
        ht.1 le_rfl (by dsimp [q]; linarith [ht.2]) (φ n).contMDiff.continuous x
    have hh := hφlim ⟨t,htJ⟩ ht.1.le (Φ t x)
    change Tendsto (fun n => kernelEvolutionIn e a (φ n) t (Φ t x)) atTop
      (𝓝 (u.value ⟨t,htJ⟩ (e q (Φ t x)) + (B+1))) at hh
    rw [← hv t htJ x] at hh
    exact hh.congr heq
  have hh := heat_regular_of_compactData_pointwise hK
    (H.locallySmoothOn_steady_canonical.mono (subset_univ _)) le_rfl (by linarith : d ≤ d+1) ψ
    (fun n => (φ n).contMDiff.continuous.comp (Φ s).continuous)
    (fun n => (hφc n).comp_homeomorph (Φ s).toHomeomorph) hb0
    (fun n x => by
      change |φ n (Φ s x)| ≤ _
      rw [abs_of_nonneg (hφb n _).1]
      exact (hφb n _).2) w hlim
  have hsv : ContMDiffOn (𝓘(ℝ, ℝ).prod I₄) 𝓘(ℝ) ∞ (uncurry v) (Ioc s d ×ˢ univ) :=
    (hh.1.sub (contMDiffOn_const (c := B+1))).congr (fun z _ => (add_sub_cancel_right _ _).symm)
  have hcore : Icc c d ⊆ Ioc s d := fun t ht => ⟨hsc.trans_le ht.1,ht.2⟩
  refine ⟨hsv.mono (prod_mono_left (Ioo_subset_Icc_self.trans hcore)),
    hsv.continuousOn.mono (prod_mono_left hcore),?_,?_⟩
  · intro t ht
    exact hsv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨hcore ht,mem_univ _⟩)
  · intro t ht x
    have ht' : t ∈ Ioo s d := ⟨hsc.trans ht.1,ht.2⟩
    have hsp : ContMDiff I₄ 𝓘(ℝ) ∞ (v t) := hsv.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨⟨ht'.1,ht'.2.le⟩,mem_univ _⟩)
    have heq := (hh.2 t ht' x).sub_const (B+1)
    have hw : w t = fun y => (B+1) + v t y := funext fun y => add_comm _ _
    rw [hw,laplacian_add_const (LeviCivita (G t)) (G t) _
      (Eventually.of_forall fun y => hsp.mdifferentiableAt (x := y) (by simp))
      (gradientFun_mdiffAt (G t) hsp x)] at heq
    simp only [zero_mul,add_zero,laplacianAt_leviCivitaFamily]
    simpa only [w,add_sub_cancel_right,sliceLaplacian] using heq

end BryantBlueprint.SmoothCylindricalModel
