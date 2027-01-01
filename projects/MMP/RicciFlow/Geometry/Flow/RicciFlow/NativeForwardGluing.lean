/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardChartHeat
import DifferentialGeometry.Analysis.Integration.Measure.ContinuousRepresentative

/-! # A unique smooth scalar on the original open cylinder -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- One jointly smooth spacetime function with the actual spatial trace
at each interior time, including the sharp range and the moving volume. -/
def nativeForwardRepresentative {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (f : ℝ → M → ℝ) : Prop :=
  let pt := projIcc 0 T hT.le
  let μ := fun r => riemannianVolumeMeasure I M (S.family.metric r)
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ioo 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ) ∞ (f t) ∧
      f t =ᵐ[μ c] u (pt t) ∧ f t =ᵐ[μ (c - T + t)] u (pt t) ∧
      (∀ z : M → ℝ, Continuous z → z =ᵐ[μ c] u (pt t) → z = f t) ∧
      ∀ B : ℝ, (∀ᵐ x ∂μ c, |u (pt t) x| ≤ B) → ∀ x, |f t x| ≤ B

/-- Gluing uses the original chart witnesses and the same physical trace. -/
def nativeForwardGluingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (c T : ℝ) (hT : 0 < T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))),
    nativeForwardChartSmooth S hT (c := c) u →
    ∃ f, nativeForwardRepresentative S hT (c := c) u f

variable {D : RealTimeInterval}
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open private ae_on_chart_of_ae_inverse from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap in
private lemma spatial_patch
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hu : nativeForwardChartSmooth S hT (c := c) u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (α : M) :
    let μ := riemannianVolumeMeasure I M (S.family.metric c)
    let pt := projIcc 0 T hT.le
    ∃ (A : Set ℝ) (W : Set M) (f : ℝ × M → ℝ),
      IsOpen A ∧ t ∈ A ∧ A ⊆ Ioo 0 T ∧ IsOpen W ∧ α ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ f (A ×ˢ W) ∧
      ∀ r ∈ A, (fun x => f (r, x)) =ᵐ[μ.restrict W] u (pt r) := by
  intro μ pt
  let e := fun x => toEuclidean (extChartAt I α x)
  have hα : e α ∈ Chart.chartTargetEuclid (I := I) α :=
    ⟨_, (extChartAt I α).map_source (mem_extChartAt_source α), rfl⟩
  obtain ⟨O, hO, hαO, hOs, hOc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {e α}) (chartTargetEuclid_isOpen (I := I) α)
    (singleton_subset_iff.mpr hα)
  obtain ⟨O₀, hO₀, hα₀, hO₀O, hc₀⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hO hαO
  have hs₀ := hO₀O.trans (subset_closure.trans hOs)
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  obtain ⟨v, hv, he⟩ := hu α O O₀ hO hOc hOs hO₀ hO₀O a b ha (hat.trans htb) hb
  let W := (extChartAt I α).source ∩ e ⁻¹' O₀
  have hec : ContMDiffOn I 𝓘(ℝ, Eucl) ∞ e (extChartAt I α).source := by
    have hlin : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eucl) ∞ (toEuclidean (E := E)) :=
      (toEuclidean (E := E)).contDiff.contMDiff
    simpa only [extChartAt_source, e, Function.comp_def] using hlin.comp_contMDiffOn
      (contMDiffOn_extChartAt (I := I) (x := α) (n := ∞))
  have hW : IsOpen W := hec.continuousOn.isOpen_inter_preimage
    (by rw [extChartAt_source]; exact (chartAt H α).open_source) hO₀
  refine ⟨Ioo a b, W, fun p => v (p.1, e p.2), isOpen_Ioo, ⟨hat, htb⟩,
    Ioo_subset_Ioo ha.le hb.le, hW,
    ⟨mem_extChartAt_source α, hα₀ (mem_singleton _)⟩, ?_, ?_⟩
  · have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × Eucl) ∞
        (fun p : ℝ × M => (p.1, e p.2)) (Ioo a b ×ˢ W) := by
      have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Eucl)) ∞ (Prod.map id e) (Ioo a b ×ˢ W) :=
        ((contMDiffOn_id : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ id (Ioo a b)).prodMap
          hec).mono (fun _ hp => ⟨hp.1, hp.2.1⟩)
      exact (contMDiffOn_prod_module_iff _).mpr ((contMDiffOn_prod_iff _).mp hh)
    exact hv.contMDiffOn.comp hp (fun _ h => ⟨h.1, h.2.2⟩)
  · intro r hr
    apply ae_on_chart_of_ae_inverse (S.family.metric c) α hO₀.measurableSet hc₀ hs₀
      hW.measurableSet inter_subset_left (fun _ h => h.2)
    filter_upwards [(he r hr).1, ae_restrict_mem hO₀.measurableSet] with z hz hm
    have hzt := toEuclidean_symm_mem_target (I := I) (hs₀ (subset_closure hm))
    dsimp only [e]
    rw [(extChartAt I α).right_inv hzt, ContinuousLinearEquiv.apply_symm_apply]
    exact hz.symm

/-- The chart functions agree on overlaps at every time. The resulting continuous
slice is unique, so all choices agree on the open spacetime cylinder. -/
theorem native_forward_gluing
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardGluingContract S := by
  classical
  intro c T hT u hu
  let pt := projIcc 0 T hT.le
  let μ := riemannianVolumeMeasure I M (S.family.metric c)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (S.family.metric c)
  have hloc (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ z : M → ℝ, Continuous z ∧ z =ᵐ[μ] u (pt t) := by
    have h : ∃ z : M → ℝ, ContinuousOn z univ ∧ z =ᵐ[μ.restrict univ] u (pt t) := by
      apply exists_continuousOn_ae_eq_of_isLindelof μ isLindelof_univ
      intro x _
      obtain ⟨A, W, w, _, htA, _, hW, hxW, hw, he⟩ := spatial_patch S hT u hu ht x
      exact ⟨W, fun y => w (t, y), hW, hxW, subset_univ _,
        hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hy => ⟨htA, hy⟩), he t htA⟩
    simpa only [continuousOn_univ, Measure.restrict_univ] using h
  choose! f hf he using hloc
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ioo 0 T ×ˢ univ) := by
    apply contMDiffOn_of_locally_contMDiffOn
    intro p hp
    obtain ⟨A, W, w, hA, htA, hsub, hW, hxW, hw, hew⟩ :=
      spatial_patch S hT u hu hp.1 p.2
    have hEq : EqOn (fun p : ℝ × M => f p.1 p.2) w (A ×ˢ W) := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hft : f t =ᵐ[μ.restrict W] u (pt t) := ae_restrict_of_ae (he t (hsub ht))
      have hwt : ContinuousOn (fun y => w (t, y)) W :=
        hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hy => ⟨ht, hy⟩)
      exact μ.eqOn_open_of_ae_eq (hft.trans (hew t ht).symm) hW
        (hf t (hsub ht)).continuousOn hwt hx
    exact ⟨A ×ˢ W, hA.prod hW, ⟨htA, hxW⟩, (hw.congr hEq).mono inter_subset_right⟩
  refine ⟨f, hsm, ?_⟩
  intro t ht
  have hft : ContMDiff I 𝓘(ℝ) ∞ (f t) := by
    intro x
    have hp := hsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t, x) ∈ Ioo 0 T ×ˢ (univ : Set M) from ⟨ht, mem_univ x⟩))
    exact hp.comp x ((contMDiffAt_const (c := t)).prodMk contMDiffAt_id)
  have hac : riemannianVolumeMeasure I M (S.family.metric (c - T + t)) ≪ μ := by
    rw [riemannianVolumeMeasure_eq_withDensity (S.family.metric c)
      (S.family.metric (c - T + t))]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hft, he t ht, hac.ae_eq (he t ht), ?_, ?_⟩
  · intro z hz hze
    exact μ.eq_of_ae_eq (hze.trans (he t ht).symm) hz (hf t ht)
  · intro B hB
    have hb : ∀ᵐ x ∂μ, |f t x| ≤ B := by
      filter_upwards [he t ht, hB] with x hx hb
      rw [hx]
      exact hb
    have hmin : (fun x => min |f t x| B) =ᵐ[μ] fun x => |f t x| :=
      hb.mono fun _ h => min_eq_left h
    have heq := μ.eq_of_ae_eq hmin ((hf t ht).abs.inf continuous_const) (hf t ht).abs
    exact fun x => min_eq_left_iff.mp (congrFun heq x)

end DifferentialGeometry.PDE.RicciFlow
end
