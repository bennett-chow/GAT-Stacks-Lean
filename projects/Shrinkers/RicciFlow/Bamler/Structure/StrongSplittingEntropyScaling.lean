/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingEntropyRigidity
import RicciFlow.Bamler.Structure.StaticNormalizationFromEnergy
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import RicciFlow.Bamler.Structure.SelfsimilarScaling
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScaling
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Original-flow entropy rigidity at every radius

The original literal almost-static predicate is retained. Its Ricci energy first
supplies normalized staticity at a slightly weaker tolerance. Only that proved
condition is rescaled to use the unit-radius entropy theorem. This is the
selfsimilar case of the entropy step in `Prop_eps_regularity_np2`, arXiv v2.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure
universe u v w

/-- One positive tolerance works at every original positive radius. The literal
static, selfsimilar and strong full-dimensional splitting hypotheses imply an
almost maximal original Nash entropy, without caller-supplied scaling data. -/
theorem exists_pos_strongSplitting_nash_lower_bound_all_radii (n : ℕ) (hn : 0 < n)
    (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless], Module.finrank ℝ E = n →
      ∀ (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J)
      (K : KernelFunction M) (a b T δ r : ℝ) (p : M)
      (y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ),
      IsStrongSplittingMap S.base.metric K T δ r p y →
      IsAlmostSelfsimilar S K T δ r p → IsAlmostStatic S K T δ r p →
      IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
      MetricFamilyLocallySmoothOn S.base.metric a b →
      a ≤ splittingStart T δ r → T ≤ b → Ioo a T ⊆ J.regular → δ ≤ σ →
      -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
      -ε ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p  := by
  obtain ⟨d, hd, hh⟩ := exists_pos_strongSplitting_nash_lower_bound.{u,v,w} n hn Y hε
  let ρ := min d (1 / 2)
  have hρ : 0 < ρ := lt_min hd (by norm_num)
  have hρone : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρd : ρ ≤ d := min_le_left _ _
  let σ := min (ρ / 2) (ρ ^ 3 / (2 * ((n : ℝ) + 1)))
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  refine ⟨σ, hσ, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hdim J S K a b T δ r p y hy hss hst hS hK hg ha hTb
    hflow hsmall hanchor
  have hr : 0 < r := hss.radius_pos
  have hhalf : δ ≤ ρ / 2 := hsmall.trans (min_le_left _ _)
  have hδρ : δ ≤ ρ := by linarith only [hhalf, hρ]
  have hbudget : 2 * ((Module.finrank ℝ E : ℝ) + 1) * δ ≤ ρ ^ 3 := by
    rw [hdim]
    have hb := (le_div_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1))).mp
      (hsmall.trans (min_le_right _ _))
    nlinarith only [hb]
  have hstatic := hst.scaleNormalized_of_small_tolerance hS hK hg ha hTb hflow
    ⟨hρ, hρone⟩ hhalf hbudget
  have hssρ := hss.mono hδρ hρone
  have hyρ := hy.mono hss.epsilon_pos hδρ
  have hstart : splittingStart T δ r ≤ splittingStart T ρ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hss.epsilon_pos hδρ)
      (sq_nonneg r)) T
  have haρ := ha.trans hstart
  let c := r⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hr) 2
  let t₀ := J.initial
  have ht₀ : t₀ ∈ J.carrier := J.initial_mem
  let S' := parabolicSolution S t₀ c hc ht₀
  let K' := rescaledKernel (Module.finrank ℝ E) K c t₀
  let y' := rescaledSplittingCoordinates c t₀ y
  have hscale : Real.sqrt c * r = 1 := by
    dsimp only [c]
    rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hcr : c * r ^ 2 = 1 := by dsimp only [c]; field_simp
  have hab : a < b :=
    (haρ.trans_lt ((splitting_time_order hρ hρone hr).1.trans
      (splitting_time_order hρ hρone hr).2)).trans_le hTb
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact hn.ne'⟩
  let : PreconnectedSpace M := hK.preconnectedSpace hab
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  have hK' : IsEvolvingHeatKernel S'.base.metric (c * (a - t₀)) (c * (b - t₀)) K' :=
    hK.rescaled hab hg hc t₀
  have hg' : MetricFamilyLocallySmoothOn S'.base.metric (c * (a - t₀)) (c * (b - t₀)) :=
    hg.rescaled hc t₀
  have hS' : IsSolutionOn S' := parabolicSolution_isSolutionOn S hS t₀ c hc ht₀
  have hy' : IsStrongSplittingMap S'.base.metric K' (c * (T - t₀)) ρ 1 p y' := by
    have h := hyρ.rescaled hc t₀ ⟨hρ, hρone⟩ hr
    rw [hscale] at h
    exact h
  have hss' : IsAlmostSelfsimilar S' K' (c * (T - t₀)) ρ 1 p := by
    have h := hssρ.rescaled hK haρ hTb hc t₀ ht₀
    rw [hscale] at h
    exact h
  have hst' : IsAlmostStatic S' K' (c * (T - t₀)) ρ 1 p := by
    have h := hstatic.rescaled hc t₀ ht₀
    rw [hscale] at h
    exact (isScaleNormalizedAlmostStatic_one_iff S' K' _ ρ p).mp h
  have hflow' : Ioo (c * (a - t₀)) (c * (T - t₀)) ⊆
      (parabolicInterval J t₀ c ht₀).regular := by
    intro t ht
    change t₀ + t / c ∈ J.regular
    apply hflow
    have hl := div_lt_div_of_pos_right ht.1 hc
    have hu := div_lt_div_of_pos_right ht.2 hc
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl hu
    constructor <;> linarith only [hl, hu]
  have ha' : c * (a - t₀) ≤ splittingStart (c * (T - t₀)) ρ 1 := by
    have hs := splittingStart_rescaled hc t₀ T ρ r
    rw [hscale] at hs
    rw [hs]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right haρ t₀) hc.le
  have hTb' : c * (T - t₀) ≤ c * (b - t₀) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hTb t₀) hc.le
  have har : a ≤ T - r ^ 2 := by
    have hi := (one_le_inv₀ hρ).mpr hρone.le
    have hm := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    dsimp only [splittingStart] at haρ
    linarith only [haρ, hm]
  have hN : pointedNashEntropy S'.base.metric K' (c * (T - t₀) - 1)
      (c * (T - t₀)) p = pointedNashEntropy S.base.metric K (T - r ^ 2) T p := by
    have ht : c * (T - t₀) - 1 = c * (T - r ^ 2 - t₀) := by rw [← hcr]; ring
    change pointedNashEntropy (rescaledMetricFamily S.base.metric c hc t₀) K'
      (c * (T - t₀) - 1) (c * (T - t₀)) p = _
    rw [ht, pointedNashEntropy_rescaled hK har (sub_lt_self _ (sq_pos_of_pos hr)) hTb hc t₀]
  have hout := hh E H M I hdim _ S' K' (c * (a - t₀)) (c * (b - t₀))
    (c * (T - t₀)) ρ p y' hy' hss' hst' hS' hK' hg' ha' hTb' hflow' hρd
    (by rw [hN]; exact hanchor)
  rwa [hN] at hout

end RicciFlow.Bamler.Structure
