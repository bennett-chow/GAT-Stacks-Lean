/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGeneratorLimit
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGeneratorBounds
import RicciFlow.Topology.Order.PositiveGap
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The actual parametrix curve at its time diagonal

The value at equal times is the observation of the original input. Limits from
positive gaps use the ordinary right-neighborhood filter, and the right
derivative is the observation of the canonical generator of that input.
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

/-- Extend the actual positive-gap curve by the original input at equal times.
No assertion is made about the auxiliary values at earlier later-times. -/
def NormalParametrixAtlas.operatorJetCurveWithDiagonal
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (s : ℝ)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) : ℝ → FiniteChartJetSpace d.cores m := by
  classical
  exact Function.update (d.operatorJetCurve b g Q hJ N m s φ hφ.continuous) s
    (finiteChartJetObservation d.cores m φ hφ)

/-- The actual operator converges in the finite chart-jet norm at every fixed
base time, through the full ordinary right-neighborhood filter. -/
theorem NormalParametrixAtlas.tendsto_operatorJetCurve_right
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (s : ℝ) (hs : s ∈ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    Tendsto (d.operatorJetCurve b g Q hJ N m s φ hφ.continuous) (𝓝[>] s)
      (𝓝 (finiteChartJetObservation d.cores m φ hφ)) := by
  obtain ⟨c, hsc, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (hJ.mem_nhds hs))
  have hh₀ : 0 < c - s := sub_pos.mpr hsc
  have hSJ : ∀ h ∈ Icc (0 : ℝ) (c - s), ∀ r ∈ ({s} : Set ℝ), r ∈ J ∧ r + h ∈ J := by
    intro h hh r hr
    have hr : r = s := mem_singleton_iff.mp hr
    subst r
    exact ⟨hs, hsub ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩
  rw [← map_add_subtype_Icc_nhdsWithin_pos s hh₀, tendsto_map'_iff]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := d.strong_limit b g hg Q hJ hJJ₀ N m hh₀ hSJ φ hφ ε hε
  filter_upwards [hu, self_mem_nhdsWithin] with h hh hp
  obtain ⟨hU, hbound⟩ := hh (⟨s, mem_singleton s⟩ : ({s} : Set ℝ))
  obtain ⟨hU', hv⟩ := d.operatorJetCurve_of_mem b g Q hJ N m s φ hφ.continuous
    (hSJ h h.property s (mem_singleton s)).2 (by linarith)
  change dist (d.operatorJetCurve b g Q hJ N m s φ hφ.continuous (s + h.val)) _ < ε
  rw [hv, dist_eq_norm]
  exact hbound

/-- The actual positive-gap Banach derivative converges to the canonical
initial generator through the full ordinary right-hand filter. -/
theorem NormalParametrixAtlas.tendsto_deriv_operatorJetCurve_right
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ) :
    ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (scalarGenerator (g s) (Q s) φ),
      Tendsto (deriv (d.operatorJetCurve b g Q hJ N m s φ hφ.continuous)) (𝓝[>] s)
        (𝓝 (finiteChartJetObservation d.cores m (scalarGenerator (g s) (Q s) φ) hAs)) := by
  have hQs : ContMDiff I 𝓘(ℝ, ℝ) m (Q s) := by
    apply contMDiffOn_univ.mp
    exact (hQ.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hJJ₀ hs, mem_univ _⟩)).of_le (by simp)
  have hAs := contMDiff_scalarGenerator (g s) m hQs
    (show ContMDiff I 𝓘(ℝ, ℝ) (m + 2) φ by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hφ)
  refine ⟨hAs, ?_⟩
  obtain ⟨c, hsc, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (hJ.mem_nhds hs))
  have hh₀ : 0 < c - s := sub_pos.mpr hsc
  have hST : ∀ h ∈ Icc (0 : ℝ) (c - s), ∀ r ∈ ({s} : Set ℝ),
      r ∈ Icc s c ∧ r + h ∈ Icc s c := by
    intro h hh r hr
    have hr : r = s := mem_singleton_iff.mp hr
    subst r
    exact ⟨⟨le_rfl, hsc.le⟩, ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩
  have hc : IsCompact (range (fun _ : Unit => finiteChartJetObservation d.cores (m + 2) φ hφ)) := by
    simpa only [range_const] using isCompact_singleton
  rw [← map_add_subtype_Icc_nhdsWithin_pos s hh₀, tendsto_map'_iff]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl := d.compact_input_generator_limit b g hJ₀ hg Q hQ hJ hJJ₀
    isCompact_Icc hsub (convex_Icc s c) N m hN hh₀ hST
    (fun _ : Unit => φ) (fun _ => hφ) hc ε hε
  filter_upwards [hl, self_mem_nhdsWithin] with h hh hp
  obtain ⟨hW, hAs', hbound⟩ := hh (⟨s, mem_singleton s⟩ : ({s} : Set ℝ)) ()
  obtain ⟨hAE, hd⟩ := d.hasDerivAt_operatorJetCurve b g Q hJ N m s φ hφ.continuous
    (hsub (hST h h.property s (mem_singleton s)).2) (by linarith)
  change dist (deriv (d.operatorJetCurve b g Q hJ N m s φ hφ.continuous) (s + h.val)) _ < ε
  rw [hd.deriv, dist_eq_norm]
  exact hbound

/-- Extending by the original input at equal times gives the genuine right
Banach derivative A_s φ, with exactly C(m+2) input regularity. -/
theorem NormalParametrixAtlas.hasDerivWithinAt_operatorJetCurveWithDiagonal
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ) :
    ∃ hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ,
    ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (scalarGenerator (g s) (Q s) φ),
      HasDerivWithinAt (d.operatorJetCurveWithDiagonal b g Q hJ N m s φ hφm)
        (finiteChartJetObservation d.cores m (scalarGenerator (g s) (Q s) φ) hAs) (Ici s) s := by
  classical
  have hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ :=
    hφ.of_le (by exact_mod_cast (show m ≤ m + 2 by omega))
  obtain ⟨hAs, hlimD⟩ := d.tendsto_deriv_operatorJetCurve_right b g hJ₀ hg Q hQ hJ hJJ₀
    N m hN s hs φ hφ
  refine ⟨hφm, hAs, ?_⟩
  let f := d.operatorJetCurveWithDiagonal b g Q hJ N m s φ hφm
  let u := d.operatorJetCurve b g Q hJ N m s φ hφ.continuous
  have heq {r : ℝ} (hr : s < r) : f =ᶠ[𝓝 r] u := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with z hz
    exact Function.update_of_ne (ne_of_gt hz) _ _
  have hdiff : DifferentiableOn ℝ f (J ∩ Ioi s) := by
    intro r hr
    obtain ⟨_, hd⟩ := d.hasDerivAt_operatorJetCurve b g Q hJ N m s φ hφ.continuous hr.1 hr.2
    exact (hd.congr_of_eventuallyEq (heq hr.2)).differentiableAt.differentiableWithinAt
  have hlim := d.tendsto_operatorJetCurve_right b g hg Q hJ hJJ₀ N m s hs φ hφm
  have heright : u =ᶠ[𝓝[>] s] f := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (Function.update_of_ne (ne_of_gt hr) _ _).symm
  have hfval : f s = finiteChartJetObservation d.cores m φ hφm := by
    simp only [f, operatorJetCurveWithDiagonal, Function.update_self]
  have hfcont : ContinuousWithinAt f (J ∩ Ioi s) s := by
    rw [ContinuousWithinAt, hfval]
    exact (hlim.congr' heright).mono_left (nhdsWithin_mono _ inter_subset_right)
  have hderiv : deriv u =ᶠ[𝓝[>] s] deriv f := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (heq hr).deriv_eq.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hfcont
    (inter_mem (nhdsWithin_le_nhds (hJ.mem_nhds hs)) self_mem_nhdsWithin)
    (hlimD.congr' hderiv)

end HeatParametrix
