/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.VanishingJets
import RicciFlow.Analysis.Heat.Evolving.NormalResidualJointZero
import RicciFlow.Analysis.Heat.Evolving.NormalResidualTwoTerm
import RicciFlow.Analysis.Heat.Parametrix.GaussianTwoTermCausal
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Joint finite regularity of the actual causal normal residual

The retained atlas and its actual geometric coefficient family determine the
residual. The two Gaussian terms give regularity inside the normal domain;
the actual cutoff zero germs supply the exterior. The sufficient finite order
is q < N - n/2; no sharper anisotropic estimate is asserted.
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

/-- The actual causal residual is jointly Cq in the earlier time, pole, target,
and gap. The same retained atlas is used at every finite order. -/
theorem NormalParametrixAtlas.contMDiffOn_causal_residual_gap
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) (q N : ℕ)
    (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q
      ({w : (ℝ × (M × M)) × ℝ | 0 < w.2}.indicator
        (fun w => coefficientHeatOperator g Q
          (normalParametrix g d.coefficients d.domain d.radius N w.1.1)
            (w.1.1 + w.2, w.1.2)))
      {w : (ℝ × (M × M)) × ℝ | w.1.1 + w.2 ∈ J} := by
  let f (w : (ℝ × (M × M)) × ℝ) : ℝ × (M × M) := (w.1.1 + w.2, w.1.2)
  let e (w : (ℝ × (M × M)) × ℝ) : ℝ × (ℝ × (M × M)) := (w.1.1, f w)
  have hf : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ f :=
    (contMDiff_fst.fst.add contMDiff_snd).prodMk contMDiff_fst.snd
  have he : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) ∞ e :=
    contMDiff_fst.fst.prodMk hf
  let V := f ⁻¹' d.domain ∩ {w : (ℝ × (M × M)) × ℝ | w.1.1 + w.2 ∈ J}
  have hV : IsOpen V := (d.isOpen_domain.preimage hf.continuous).inter
    (hJ.preimage (by fun_prop))
  have hS := d.smooth_phase.comp hf.contMDiffOn (show V ⊆ f ⁻¹' d.domain from inter_subset_left)
  have hA := (contMDiffOn_normalCutoff_heatAmplitude g hJ₀ hg d.isOpen_domain
    d.domain_time d.base d.radius d.smooth_phase d.cutoff_zero Q hQ
    (d.smooth_coefficients N)).comp hf.contMDiffOn
      (show V ⊆ f ⁻¹' {z | (z.1, z.2.1) ∈ d.base} from
        fun w hw => d.full_base _ hw.2 w.1.2.1)
  have hB := (contMDiffOn_normalAnnularAmplitude g hJ₀ hg d.coefficients
    d.isOpen_domain d.domain_time d.base d.radius N d.smooth_phase
    (fun j _ => d.smooth_coefficients j) d.cutoff_zero).comp he.contMDiffOn
      (show V ⊆ e ⁻¹' {z | (z.2.1, z.2.2.1) ∈ d.base} from
        fun w hw => d.full_base _ hw.2 w.1.2.1)
  have hz : ∀ w ∈ V,
      (riemannianEDistOf (g (f w).1) (f w).2.1 (f w).2.2).toReal ^ 2 < d.radius ^ 2 →
      normalAnnularAmplitude g d.coefficients d.domain d.radius N w.1.1 (f w) = 0 := by
    intro w hw hs
    have hdist : (riemannianEDistOf (g (f w).1) (f w).2.1 (f w).2.2).toReal < d.radius := by
      nlinarith [ENNReal.toReal_nonneg (a := riemannianEDistOf (g (f w).1) (f w).2.1 (f w).2.2),
        d.radius_pos]
    exact (normalAnnularAmplitude_eventually_zero g d.coefficients d.isOpen_domain
      d.base d.radius_pos d.smooth_phase.continuousOn d.cutoff_zero N w.1.1
      (d.full_base _ hw.2 w.1.2.1) (fun h => (not_le.mpr hdist) h.2.1)).eq_of_nhds
  have hc := contMDiffOn_causal_gaussian_two_term hV
    (hS.of_le (by simp)) (hA.of_le (by simp)) (hB.of_le (by simp))
    (fun w _ _ => sq_nonneg _) (sq_pos_of_pos d.radius_pos) hz
    (Module.finrank ℝ E) hN
  have heq : ∀ w ∈ V,
      ({w : (ℝ × (M × M)) × ℝ | 0 < w.2}.indicator
        (fun w => coefficientHeatOperator g Q
          (normalParametrix g d.coefficients d.domain d.radius N w.1.1) (f w))) w =
      ({w : (ℝ × (M × M)) × ℝ | 0 < w.2}.indicator
        (fun w => gaussianPhase (Module.finrank ℝ E) w.2
          ((riemannianEDistOf (g (f w).1) (f w).2.1 (f w).2.2).toReal ^ 2) *
            (w.2 ^ N * (normalCutoff g d.domain d.radius (f w) *
              coefficientHeatOperator g Q (d.coefficients N) (f w)) +
            w.2⁻¹ * normalAnnularAmplitude g d.coefficients d.domain d.radius N
              w.1.1 (f w)))) w := by
    intro w hw
    by_cases ht : 0 < w.2
    · simp only [indicator_of_mem (show w ∈ {w : (ℝ × (M × M)) × ℝ | 0 < w.2} from ht)]
      have hr := normalParametrix_residual_two_terms g Q d.coefficients d.isOpen_domain
        d.base d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j)
        d.eikonal d.transport_zero (fun j _ z hz => d.transport_succ j z hz)
        d.cutoff_zero (s := w.1.1) (q := f w) (by dsimp [f]; linarith)
        (d.full_base _ hw.2 w.1.2.1)
      simpa only [f, add_sub_cancel_left] using hr
    · simp only [indicator_of_notMem (show w ∉ {w : (ℝ × (M × M)) × ℝ | 0 < w.2} from ht)]
  have hin := hc.congr heq
  intro w hw
  by_cases hwD : f w ∈ d.domain
  · exact (hin.contMDiffAt (hV.mem_nhds ⟨hwD, hw⟩)).contMDiffWithinAt
  · exact (contMDiffAt_const.congr_of_eventuallyEq
      (d.causal_residual_gap_eventually_zero b g Q N w hw hwD)).contMDiffWithinAt

/-- The actual normal residual with zero values at equal and reversed times.
The first time is the earlier time and the second is the later time. -/
def normalCausalResidual
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (w : ℝ × (ℝ × (M × M))) : ℝ :=
  if w.1 < w.2.1 then
    coefficientHeatOperator g Q (normalParametrix g ψ D ρ N w.1) w.2 else 0

/-- Joint Cq regularity of the actual causal residual in both endpoint times
and spatial points, on the open two-endpoint domain. -/
theorem NormalParametrixAtlas.contMDiffOn_normalCausalResidual
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) (q N : ℕ)
    (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) q
      (normalCausalResidual g Q d.coefficients d.domain d.radius N)
      {w : ℝ × (ℝ × (M × M)) | w.1 ∈ J ∧ w.2.1 ∈ J} := by
  let f (w : ℝ × (ℝ × (M × M))) : (ℝ × (M × M)) × ℝ :=
    ((w.1, w.2.2), w.2.1 - w.1)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I)))
      ((𝓘(ℝ, ℝ).prod (I.prod I)).prod 𝓘(ℝ, ℝ)) q f :=
    (contMDiff_fst.prodMk contMDiff_snd.snd).prodMk
      (contMDiff_snd.fst.sub contMDiff_fst)
  have hc := (d.contMDiffOn_causal_residual_gap b g Q hJ₀ hJ hg hQ q N hN).comp
    hf.contMDiffOn (show {w : ℝ × (ℝ × (M × M)) | w.1 ∈ J ∧ w.2.1 ∈ J} ⊆
      f ⁻¹' {w | w.1.1 + w.2 ∈ J} from by
        intro w hw
        simpa only [f, mem_preimage, mem_ofPred_eq, add_sub_cancel] using hw.2)
  apply hc.congr
  intro w _
  simp only [Function.comp_apply, f, indicator_apply, mem_ofPred_eq,
    normalCausalResidual, sub_pos, add_sub_cancel]

/-- All actual coordinate derivatives through order q of the causal residual
vanish at equal or reversed times. These are derivatives on an open chart,
not derivatives restricted to the equal-time hypersurface. -/
theorem NormalParametrixAtlas.iteratedFDeriv_normalCausalResidual_eq_zero
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) (q N : ℕ)
    (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (z : ℝ × (ℝ × (M × M))) (hz : z.1 ∈ J ∧ z.2.1 ∈ J)
    (ht : z.2.1 ≤ z.1) (k : ℕ) (hk : k ≤ q) :
    let κ := extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) z
    iteratedFDeriv ℝ k
      (normalCausalResidual g Q d.coefficients d.domain d.radius N ∘ κ.symm) (κ z) = 0 := by
  let κ := extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) z
  let U := {w : ℝ × (ℝ × (M × M)) | w.1 ∈ J ∧ w.2.1 ∈ J}
  let V := κ.target ∩ κ.symm ⁻¹' U
  have hU : IsOpen U := (hJ.preimage continuous_fst).inter
    (hJ.preimage (continuous_fst.comp continuous_snd))
  have hV : IsOpen V := (continuousOn_extChartAt_symm z).isOpen_inter_preimage
    (isOpen_extChartAt_target z) hU
  have hzV : κ z ∈ V := ⟨mem_extChartAt_target z, by
    simpa only [mem_preimage, κ, extChartAt_to_inv, U, mem_ofPred_eq] using hz⟩
  have hc := (contMDiffOn_extChartAt_symm
    (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) (n := q) z).mono
      (show V ⊆ κ.target from inter_subset_left)
  have hreg := ((d.contMDiffOn_normalCausalResidual b g Q hJ₀ hJ hg hQ q N hN).comp
    hc (fun w hw => hw.2)).contDiffOn.contDiffAt (hV.mem_nhds hzV)
  let W := {v : ℝ × (ℝ × (E × E)) | v.2.1 < v.1}
  have hW : IsOpen W := isOpen_lt (by fun_prop) (by fun_prop)
  have htκ : (κ z).2.1 ≤ (κ z).1 := by
    simp only [κ, extChartAt_prod]
    exact ht
  have hzW : κ z ∈ closure W := by
    have hlim : Tendsto (fun t : ℝ => ((κ z).1, (t, (κ z).2.2)))
        (𝓝[<] (κ z).2.1) (𝓝 (κ z)) := by
      simpa only [id_eq, Prod.eta] using
        ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
          (x := (κ z).2.1)).tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact lt_of_lt_of_le ht' htκ
  apply hreg.iteratedFDeriv_eq_zero_of_mem_closure (hV.inter hW)
    (hV.inter_closure ⟨hzV, hzW⟩) _ (by exact_mod_cast hk)
  intro v hv
  have hs : (κ.symm v).1 = v.1 := by simp only [κ, extChartAt_prod]; rfl
  have ht' : (κ.symm v).2.1 = v.2.1 := by simp only [κ, extChartAt_prod]; rfl
  change normalCausalResidual g Q d.coefficients d.domain d.radius N (κ.symm v) = 0
  simp only [normalCausalResidual, hs, ht']
  split_ifs with h
  · exact (not_lt.mpr (le_of_lt (show v.2.1 < v.1 from hv.2)) h).elim
  · rfl

end HeatParametrix

/-! Additional KernelFoundations interfaces, received from commit 6286df88. -/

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
  have hreg := (d.contMDiffOn_causal_residual_gap b g Q hJ₀ hJ hg hQ q N hN).comp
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
