/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualJointZero
import RicciFlow.Analysis.Heat.Evolving.NormalResidualTwoTerm
import RicciFlow.Analysis.Heat.Parametrix.GaussianTwoTermCausal
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Finite regularity of the actual causal parametrix residual

The residual retains the original atlas, coefficients, cutoff and geometric
operator. Its joint regularity is derived from the actual two-term formula
inside the normal domain and the joint exterior zero germ.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual differential residual, extended by zero at nonpositive gaps.
The arguments are earlier time, later time, earlier pole and later point. -/
def normalCausalResidual (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (z : ℝ × (ℝ × (M × M))) : ℝ :=
  if z.1 < z.2.1 then coefficientHeatOperator g Q (normalParametrix g ψ D ρ N z.1) z.2
  else 0

/-- Finite joint regularity of the actual causal residual in gap coordinates.
Only the later time must lie in the atlas interval. -/
theorem NormalParametrixAtlas.contMDiffOn_causal_residual_gap
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {q N : ℕ}
    (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q
      ({z : (ℝ × (M × M)) × ℝ | 0 < z.2}.indicator
        (fun z => coefficientHeatOperator g Q
          (normalParametrix g d.coefficients d.domain d.radius N z.1.1)
          (z.1.1 + z.2, z.1.2))) {z | z.1.1 + z.2 ∈ J} := by
  let F (z : (ℝ × (M × M)) × ℝ) : ℝ × (M × M) := (z.1.1 + z.2, z.1.2)
  let G (z : (ℝ × (M × M)) × ℝ) : ℝ × (ℝ × (M × M)) := (z.1.1, F z)
  have hF : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ F :=
    (contMDiff_fst.fst.add contMDiff_snd).prodMk contMDiff_fst.snd
  have hG : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) ∞ G :=
    contMDiff_fst.fst.prodMk hF
  let U := F ⁻¹' d.domain ∩ {z : (ℝ × (M × M)) × ℝ | z.1.1 + z.2 ∈ J}
  have hU : IsOpen U := (d.isOpen_domain.preimage hF.continuous).inter
    (hJ.preimage (continuous_fst.fst.add continuous_snd))
  let S (z : (ℝ × (M × M)) × ℝ) :=
    (riemannianEDistOf (g (F z).1) (F z).2.1 (F z).2.2).toReal ^ 2
  let A (z : (ℝ × (M × M)) × ℝ) := normalCutoff g d.domain d.radius (F z) *
    coefficientHeatOperator g Q (d.coefficients N) (F z)
  let B (z : (ℝ × (M × M)) × ℝ) :=
    normalAnnularAmplitude g d.coefficients d.domain d.radius N (G z).1 (G z).2
  have hS : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ℝ) q S U :=
    (d.smooth_phase.comp hF.contMDiffOn (fun _ hz => hz.1)).of_le (by simp)
  have hAi := (contMDiffOn_normalCutoff_interior g d.isOpen_domain d.radius d.smooth_phase).mul
    (contMDiffOn_coefficientHeatOperator g hJ₀ hg Q hQ d.isOpen_domain d.domain_time
      (d.smooth_coefficients N))
  have hA : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ℝ) q A U :=
    (hAi.comp hF.contMDiffOn (fun _ hz => hz.1)).of_le (by simp)
  have hBi := contMDiffOn_normalAnnularAmplitude g hJ₀ hg d.coefficients d.isOpen_domain
    d.domain_time d.base d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j)
    d.cutoff_zero
  have hB : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ℝ) q B U :=
    (hBi.comp hG.contMDiffOn (fun z hz => d.full_base _ hz.2 z.1.2.1)).of_le (by simp)
  intro z hzJ
  by_cases hzD : F z ∈ d.domain
  · have hzU : z ∈ U := ⟨hzD, hzJ⟩
    have hregular := contMDiffOn_causal_gaussian_two_term hU hS hA hB
      (fun w _ _ => sq_nonneg _) (sq_pos_of_pos d.radius_pos)
      (fun w hw hs => by
        have hd : (riemannianEDistOf (g (F w).1) (F w).2.1 (F w).2.2).toReal < d.radius := by
          dsimp only [S] at hs
          nlinarith [d.radius_pos]
        exact (normalAnnularAmplitude_eventually_zero g d.coefficients d.isOpen_domain d.base
          d.radius_pos d.smooth_phase.continuousOn d.cutoff_zero N w.1.1
          (d.full_base _ hw.2 w.1.2.1) (by exact fun h => (not_le_of_gt hd) h.2.1)).eq_of_nhds)
      (Module.finrank ℝ E) hN
    refine ((hregular.contMDiffAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hU.mem_nhds hzU] with w hw
    by_cases ht : 0 < w.2
    · simp only [indicator_of_mem (show w ∈ {z : (ℝ × (M × M)) × ℝ | 0 < z.2} from ht)]
      simpa only [F, S, A, B, G, add_sub_cancel_left] using
        normalParametrix_residual_two_terms g Q d.coefficients d.isOpen_domain d.base d.radius N
          d.smooth_phase (fun j _ => d.smooth_coefficients j) d.eikonal d.transport_zero
          (fun j _ => d.transport_succ j) d.cutoff_zero
          (show w.1.1 < (F w).1 by dsimp [F]; linarith) (d.full_base _ hw.2 w.1.2.1)
    · simp only [indicator_of_notMem (show w ∉ {z : (ℝ × (M × M)) × ℝ | 0 < z.2} from ht)]
  · exact (contMDiffAt_const.congr_of_eventuallyEq
      (d.causal_residual_gap_eventually_zero b g Q N z hzJ hzD)).contMDiffWithinAt

/-- The actual causal residual is jointly Cq in both original time variables and
both spatial variables; no residual regularity is assumed. -/
theorem NormalParametrixAtlas.contMDiffOn_causal_residual
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {q N : ℕ}
    (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) q
      (normalCausalResidual g Q d.coefficients d.domain d.radius N)
      {z | z.2.1 ∈ J} := by
  let F (z : ℝ × (ℝ × (M × M))) : (ℝ × (M × M)) × ℝ :=
    ((z.1, z.2.2), z.2.1 - z.1)
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I)))
      ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ)) q F :=
    (contMDiff_fst.prodMk contMDiff_snd.snd).prodMk (contMDiff_snd.fst.sub contMDiff_fst)
  have hmaps : MapsTo F {z : ℝ × (ℝ × (M × M)) | z.2.1 ∈ J}
      {z : (ℝ × (M × M)) × ℝ | z.1.1 + z.2 ∈ J} := by
    intro z hz
    change z.1 + (z.2.1 - z.1) ∈ J
    have ht : z.1 + (z.2.1 - z.1) = z.2.1 := by ring
    rw [ht]
    exact hz
  have hreg := (d.contMDiffOn_causal_residual_gap b g hJ₀ hJ hg Q hQ hN).comp
    hF.contMDiffOn hmaps
  apply hreg.congr
  intro z hz
  have ht : z.1 + (z.2.1 - z.1) = z.2.1 := by ring
  simp only [normalCausalResidual, Function.comp_apply, F, indicator_apply,
    mem_ofPred_eq, sub_pos, ht]

omit [FiniteDimensional ℝ E] in
private theorem uniqueDiffOn_reversed_time :
    UniqueDiffOn ℝ {z : ℝ × (ℝ × (E × E)) | z.2.1 ≤ z.1} := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    change a * x.2.1 + b * y.2.1 ≤ a * x.1 + b * y.1
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  · refine ⟨(1, (0, (0, 0))), ?_⟩
    apply interior_maximal
      (show {z : ℝ × (ℝ × (E × E)) | z.2.1 < z.1} ⊆ {z | z.2.1 ≤ z.1} from
        fun z h => (show z.2.1 < z.1 from h).le) (isOpen_lt continuous_snd.fst continuous_fst)
    norm_num

/-- Every actual coordinate derivative through the selected order vanishes at
and before equal times, in every preferred product chart containing the point. -/
theorem NormalParametrixAtlas.iteratedFDeriv_causal_residual_eq_zero
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {q N : ℕ}
    (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (c : ℝ × (ℝ × (M × M))) {v : ℝ × (ℝ × (E × E))}
    (hv : v ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) c).target)
    (hvJ : v.2.1 ∈ J) (hvt : v.2.1 ≤ v.1) {k : ℕ} (hk : k ≤ q) :
    iteratedFDeriv ℝ k
      (normalCausalResidual g Q d.coefficients d.domain d.radius N ∘
        (extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) c).symm) v = 0 := by
  let κ := extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) c
  let V := κ.target ∩ κ.symm ⁻¹' {z | z.2.1 ∈ J}
  have htimes (w : ℝ × (ℝ × (E × E))) :
      (κ.symm w).1 = w.1 ∧ (κ.symm w).2.1 = w.2.1 := by
    dsimp only [κ]
    rw [extChartAt_prod, extChartAt_prod]
    exact ⟨rfl, rfl⟩
  have hV : IsOpen V := (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target c) (hJ.preimage continuous_snd.fst)
  have hvV : v ∈ V := ⟨hv, by simpa only [mem_preimage, mem_ofPred_eq, (htimes v).2] using hvJ⟩
  have hc := (contMDiffOn_extChartAt_symm
    (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) (n := q) c).mono
    (show V ⊆ κ.target from inter_subset_left)
  have hreg := ((d.contMDiffOn_causal_residual b g hJ₀ hJ hg Q hQ hN).comp
    hc (fun _ hw => hw.2)).contDiffOn
  let W := {w : ℝ × (ℝ × (E × E)) | w.2.1 ≤ w.1} ∩ V
  have hW : UniqueDiffOn ℝ W := uniqueDiffOn_reversed_time.inter hV
  have hvW : v ∈ W := ⟨hvt, hvV⟩
  have hzero : EqOn
      (normalCausalResidual g Q d.coefficients d.domain d.radius N ∘ κ.symm)
      (0 : (ℝ × (ℝ × (E × E))) → ℝ) W := by
    intro w hw
    simp only [Function.comp_apply, normalCausalResidual, (htimes w).1, (htimes w).2,
      ite_eq_right (not_lt.mpr (show w.2.1 ≤ w.1 from hw.1)), Pi.zero_apply]
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hW
    ((hreg.contDiffAt (hV.mem_nhds hvV)).of_le (by exact_mod_cast hk)) hvW,
    iteratedFDerivWithin_congr hzero hvW k]
  simp

end HeatParametrix
