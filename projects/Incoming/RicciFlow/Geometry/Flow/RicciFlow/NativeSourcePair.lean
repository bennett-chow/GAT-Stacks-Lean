/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
import RicciFlow.Geometry.Flow.RicciFlow.NativeGradientTrace
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-! # Recovery of the compact differential at the heat source time -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- A good source clock and uncut conservation suffice to recover the initial integral. -/
def nativeSourcePairContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (s b : ℝ) (J : Set ℝ), s < b → IsOpen J → J ⊆ D.regular → Icc s b ⊆ J →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯)
      (Y : ℝ → ∀ x : M, TangentSpace I x), HasCompactSupport h →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ univ) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let P : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) (u t) x (Y t x)
    let Q : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) h x (Y t x)
    (∀ t ∈ Ioo s b, Integrable (P t) (μ t) ∧ Integrable (P b) (μ b) ∧
      (∫ x, P t x ∂μ t) = ∫ x, P b x ∂μ b) →
    (∃ C : ℝ, ∀ d : ℝ, 0 < d → s + 2 * d < b →
      ∃ t ∈ Icc (s + d) (s + 2 * d), (∫ x, P t x - Q t x ∂μ t) ^ 2 ≤ C * d) →
    Integrable (P b) (μ b) ∧ Integrable (Q s) (μ s) ∧
      (∫ x, P b x ∂μ b) = ∫ x, Q s x ∂μ s

open private pair_smooth_at from RicciFlow.Geometry.Flow.RicciFlow.NativeMovingDifferential
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

private lemma clock_pin {s b C z : ℝ} {G : ℝ → ℝ} (hb : s < b) (hg : ContinuousAt G s)
    (h : ∀ d : ℝ, 0 < d → s + 2 * d < b →
      ∃ t ∈ Icc (s + d) (s + 2 * d), (z - G t) ^ 2 ≤ C * d) : z = G s := by
  by_contra hn
  let e := (z - G s) ^ 2 / 2
  have hp : 0 < (z - G s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  have he : 0 < e := half_pos hp
  have ht : ∀ᶠ t in 𝓝 s, e < (z - G t) ^ 2 :=
    ((continuousAt_const.sub hg).pow 2).eventually
      (lt_mem_nhds (show e < (z - G s) ^ 2 from half_lt_self hp))
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp ht
  have hd : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := (hd.const_mul 2).eventually (gt_mem_nhds (show 2 * 0 < δ by simpa))
  have hv := (hd.const_mul C).eventually (gt_mem_nhds (show C * 0 < e by simpa))
  have hw := (hd.const_mul 2).eventually (gt_mem_nhds (show 2 * 0 < b - s by linarith))
  obtain ⟨d, hd', h₁, h₂, h₃⟩ := (eventually_mem_nhdsWithin.and
    (hu.and (hv.and hw))).exists
  change 0 < d at hd'
  obtain ⟨t, ht', hf⟩ := h d hd' (by linarith only [h₃])
  have hdist : dist t s < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith only [hd', ht'.1] : 0 ≤ t - s)]
    linarith only [h₁, ht'.2]
  exact (hh hdist).not_ge (hf.trans h₂.le)

omit [I.Boundaryless] in
private lemma compact_differential {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (h : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport h) (Y : ℝ → ∀ x : M, TangentSpace I x)
    (hy : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ univ)) :
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let Q : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) h x (Y t x)
    (∀ t ∈ J, Integrable (Q t) (μ t)) ∧ ContinuousOn (fun t => ∫ x, Q t x ∂μ t) J := by
  intro g μ Q
  have hq : ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (J ×ˢ (univ : Set M)) := by
    intro p hp
    have h₀ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => h q.2) p :=
      (h.contMDiff.comp contMDiff_snd).contMDiffAt
    exact (pair_smooth_at (Y := Y) h₀ (hy.contMDiffAt
      ((ho.prod isOpen_univ).mem_nhds hp))).continuousAt.continuousWithinAt
  have hz (t : ℝ) (x : M) (hx : x ∉ tsupport h) : Q t x = 0 := by
    have hh : gradFun (g t) h x = 0 :=
      Classical.byContradiction fun hn => hx (support_gradFun_subset (g t) h hn)
    exact (inner_gradFun (g t) h x (Y t x)).symm.trans (by rw [hh, map_zero, zero_apply])
  constructor
  · intro t ht
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g t)
      (slice_cont hq ht)
    exact HasCompactSupport.of_support_subset_isCompact (hs : IsCompact (tsupport h))
      fun x hx => Classical.byContradiction fun hn => hx (hz t x hn)
  · exact continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
      (fun α i j => hS.smoothMetric.chartGramMatrix_continuousOn (G := S.family) hj α i j)
      Q hq (K := tsupport h) hs (fun t _ => hz t)

omit [I.Boundaryless] in
/-- Identify the conserved value via the moving pairing of the fixed compact differential. -/
theorem native_source_pair {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeSourcePairContract S := by
  intro hS s b J hb ho hj hJ h u Y hs hy g μ P Q hi hclock
  obtain ⟨hq, hc⟩ := compact_differential S hS ho hj h hs Y hy
  obtain ⟨C, hC⟩ := hclock
  have h₀ := hJ (left_mem_Icc.mpr hb.le)
  have hm := hi _ (show (s + b) / 2 ∈ Ioo s b from ⟨by linarith, by linarith⟩)
  refine ⟨hm.2.1, hq s h₀, clock_pin (C := C) hb
    (hc.continuousAt (ho.mem_nhds h₀)) ?_⟩
  intro d hd hdb
  obtain ⟨t, ht, he⟩ := hC d hd hdb
  have ht' : t ∈ Ioo s b :=
    ⟨by linarith only [hd, ht.1], ht.2.trans_lt hdb⟩
  obtain ⟨hp, _, heq⟩ := hi t ht'
  rw [integral_sub hp (hq t (hJ (Ioo_subset_Icc_self ht'))), heq] at he
  exact ⟨t, ht, he⟩

end DifferentialGeometry.PDE.RicciFlow
end
