/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1Multiplier
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness

/-! # Actual reciprocal-weight spatial and time regularity -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

omit [I.Boundaryless] [T2Space M] in
theorem contMDiffOn_spatialGradient (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, gradFun g (fun x => f (p.1, x)) p.2⟩ :
        TangentBundle I M)) (J ×ˢ (univ : Set M)) := by
  classical
  intro p hp
  have hat := (hf p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)
  let α := p.2
  let e := trivializationAt E (TangentSpace I : M → Type _) α
  have hx : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hbase : ∀ᶠ q : ℝ × M in 𝓝 p, q.2 ∈ e.baseSet :=
    continuous_snd.continuousAt (e.open_baseSet.mem_nhds hx)
  have hb (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => (⟨x, chartBasisVecFiber (I := I) α i x⟩ : TangentBundle I M)) p.2 :=
    (chartBasisVec_contMDiffOn (I := I) α i p.2 hx).contMDiffAt
      (e.open_baseSet.mem_nhds hx)
  have hd (j : Fin (Module.finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => mvfderiv I (fun x => f (q.1, x)) q.2
          (chartBasisVecFiber (I := I) α j q.2)) p := by
    exact contMDiffAt_partial_mvfderiv_apply le_rfl (by simpa using hat) (hb j)
  have hc (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α q.2 i j *
            mvfderiv I (fun x => f (q.1, x)) q.2
              (chartBasisVecFiber (I := I) α j q.2)) p := by
    apply contMDiffAt_finsetSum
    intro j _
    exact (((chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j p.2 hx).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).comp p contMDiffAt_snd).mul (hd j)
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (⟨q.2, ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I) g α q.2 i j *
          mvfderiv I (fun x => f (q.1, x)) q.2 (chartBasisVecFiber (I := I) α j q.2)) •
          chartBasisVecFiber (I := I) α i q.2⟩ : TangentBundle I M)) p :=
    by
      exact contMDiffAt_snd.sum_bundle Finset.univ
        (fun i _ => (hc i).smul_bundle ((hb i).comp p contMDiffAt_snd))
  apply ContMDiffAt.contMDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [hbase] with q hq
  congr 1
  exact (metricSharp_eq_chartBasis_sum g α
    (mfderiv I 𝓘(ℝ, ℝ) (fun x => f (q.1, x)) q.2).toLinearMap hq)

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
private lemma continuousOn_metricPairing {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M} (hb : Continuous b) {s : Set X}
    {v w : ∀ z, TangentSpace I (b z)}
    (hv : ContinuousOn (fun z => (⟨b z, v z⟩ : TangentBundle I M)) s)
    (hw : ContinuousOn (fun z => (⟨b z, w z⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun z => g.inner (b z) (v z) (w z)) s := by
  have hm := (g.contMDiff.continuous.comp hb).continuousOn (s := s)
  have ht := ContinuousOn.clm_bundle_apply₂
    (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (b := b) hm hv hw
  exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn ht

omit [I.Boundaryless] [T2Space M] in
theorem exists_reciprocalWeightJet_bounds (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {k : ℝ × M → ℝ}
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ k (J ×ˢ (univ : Set M)))
    (hpos : ∀ p ∈ J ×ˢ (univ : Set M), 0 < k p)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    {L : Set M} (hL : IsCompact L) :
    let φ := fun p : ℝ × M => (k p)⁻¹
    let θ := fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ θ (J ×ˢ (univ : Set M)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, gradFun g (fun x => φ (p.1, x)) p.2⟩ :
        TangentBundle I M)) (J ×ˢ (univ : Set M)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, gradFun g (fun x => θ (p.1, x)) p.2⟩ :
        TangentBundle I M)) (J ×ˢ (univ : Set M)) ∧
    (∀ t ∈ J, ∀ x, HasDerivAt (fun r => φ (r, x)) (θ (t, x)) t) ∧
    ∃ A B C D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ p ∈ K ×ˢ L, |φ p| ≤ A ∧ |θ p| ≤ B ∧
        Real.sqrt (g.inner p.2 (gradFun g (fun x => φ (p.1, x)) p.2)
          (gradFun g (fun x => φ (p.1, x)) p.2)) ≤ C ∧
        Real.sqrt (g.inner p.2 (gradFun g (fun x => θ (p.1, x)) p.2)
          (gradFun g (fun x => θ (p.1, x)) p.2)) ≤ D := by
  intro φ θ
  have hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)) :=
    hk.inv₀ (fun p hp => ne_of_gt (hpos p hp))
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ θ (J ×ˢ (univ : Set M)) := by
    intro p hp
    exact (timeDeriv_smoothAt
      ((hφ p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))
      (by simp)).contMDiffWithinAt
  have hgφ := contMDiffOn_spatialGradient g hJ hφ
  have hgθ := contMDiffOn_spatialGradient g hJ hθ
  refine ⟨hφ, hθ, hgφ, hgθ, ?_, ?_⟩
  · intro t ht x
    have hh := ((hφ (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp) |>.hasDerivAt
  · have hsub : K ×ˢ L ⊆ J ×ˢ (univ : Set M) := prod_mono hKJ (subset_univ L)
    have hcφ := (continuousOn_metricPairing g continuous_snd
      hgφ.continuousOn hgφ.continuousOn).sqrt
    have hcθ := (continuousOn_metricPairing g continuous_snd
      hgθ.continuousOn hgθ.continuousOn).sqrt
    obtain ⟨A, hA⟩ := (hK.prod hL).exists_bound_of_continuousOn (hφ.continuousOn.mono hsub)
    obtain ⟨B, hB⟩ := (hK.prod hL).exists_bound_of_continuousOn (hθ.continuousOn.mono hsub)
    obtain ⟨C, hC⟩ := (hK.prod hL).exists_bound_of_continuousOn (hcφ.mono hsub)
    obtain ⟨D, hD⟩ := (hK.prod hL).exists_bound_of_continuousOn (hcθ.mono hsub)
    refine ⟨max A 0, max B 0, max C 0, max D 0,
      le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, ?_⟩
    intro p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hh : |φ p| ≤ A := by simpa only [Real.norm_eq_abs] using hA p hp
      exact hh.trans (le_max_left _ _)
    · have hh : |θ p| ≤ B := by simpa only [Real.norm_eq_abs] using hB p hp
      exact hh.trans (le_max_left _ _)
    · have hh := hC p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
      exact hh.trans (le_max_left _ _)
    · have hh := hD p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
      exact hh.trans (le_max_left _ _)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
