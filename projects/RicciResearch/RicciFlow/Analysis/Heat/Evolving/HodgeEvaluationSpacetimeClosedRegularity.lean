/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeEvolutionL2Evaluation

/-! Joint spacetime smoothness through the terminal endpoint in operator norm of actual heat
evaluation on the original geometric L² space. Positive-time smoothing
removes the initial Sobolev restriction. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s b : ℝ} (hsb : s < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s b))
  (hflow : ∀ r ∈ Icc s b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s b) r)

include hsb in
/-- Directional evaluation of the actual Hodge evolution is jointly
smooth in the terminal time and point, in operator norm on initial L² data.
The conclusion includes dimension zero and the original terminal endpoint. -/
theorem oneFormHeatEvolutionEvaluationL2_contMDiffOn_Ioc
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, TensorL2 0 1 (g s) →L[ℝ] ℝ) ∞
      (oneFormHeatEvolutionEvaluationL2 g hg hflow X) (Ioc s b ×ˢ univ) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have he (z : ℝ × M) : oneFormHeatEvolutionEvaluationL2 g hg hflow X z = 0 := by
      by_cases hz : z.1 ∈ Ioc s b
      · apply ContinuousLinearMap.ext
        intro u
        refine SmoothCcTensor.denseRange_toL2.induction_on u
          (isClosed_eq (oneFormHeatEvolutionEvaluationL2 g hg hflow X z).continuous
            (0 : TensorL2 0 1 (g s) →L[ℝ] ℝ).continuous) ?_
        intro S
        rw [oneFormHeatEvolutionEvaluationL2_toL2 g hsb hg hflow X S hz z.2,
          RicciFlow.Geometry.Manifold.covector_eq_zero_of_finrank_eq_zero hdim
            (oneFormHeatEvolution g hsb hg hflow (compactTensorToCovariant (g s) S) z.1 z.2)]
        rfl
      · simp only [oneFormHeatEvolutionEvaluationL2, dite_eq_right hz]
    have hefun : oneFormHeatEvolutionEvaluationL2 g hg hflow X = fun _ => 0 := funext he
    rw [hefun]
    exact contMDiffOn_const
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  rw [contMDiffOn_infty]
  intro k z hz
  let c := (s + z.1) / 2
  have hc : s < c := by dsimp only [c]; linarith [hz.1.1]
  have hcz : c < z.1 := by dsimp only [c]; linarith [hz.1.1]
  have hcb : c < b := hcz.trans_le hz.1.2
  have hsub : Icc s c ⊆ Icc s b := Icc_subset_Icc le_rfl hcb.le
  have hgl := hg.mono (prod_mono Subset.rfl hsub)
  have hfl := fun a ha x v w => (hflow a (hsub ha) x v w).mono hsub
  let G := fun a => g (c + a)
  have hdt : 0 < b - c := sub_pos.mpr hcb
  have hmap : MapsTo (fun a => c + a) (Icc 0 (b - c)) (Icc s b) := by
    intro a ha
    constructor <;> linarith [ha.1, ha.2]
  have hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, (G p.2).inner p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 (b - c)) :=
    hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
      (fun _ hp => ⟨hp.1, hmap hp.2⟩)
  have hfG : ∀ r ∈ Icc 0 (b - c), ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (G a).inner x v w)
        (-2 * ricciTensor (G r) x v w) (Icc 0 (b - c)) r := by
    intro r hr x v w
    have hd := (hflow (c + r) (hmap hr) x v w).comp r
      ((hasDerivWithinAt_id r (Icc 0 (b - c))).const_add c) hmap
    simpa only [Function.comp_def, id_eq, mul_one] using! hd
  let N := Module.finrank ℝ E / 2 + 1 + k + 1 + 2 * k
  obtain ⟨B, hB, _⟩ := exists_unique_oneFormHeatL2_sobolev_extension g hc hgl hfl (g s) N
  let Ψ := fun p : ℝ × M =>
    (oneFormHeatEvaluationHs G hdt hG hfG (g s) k X (p.1 - c, p.2)).comp B
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, TensorL2 0 1 (g s) →L[ℝ] ℝ) k
      Ψ (Ioc c b ×ˢ univ) := by
    apply ((oneFormHeatEvaluationHs_contMDiffOn_Icc G hdt hG hfG (g s) k X).comp
      ((contMDiffOn_fst.sub contMDiffOn_const).prodMk contMDiffOn_snd) ?_).clm_comp
        contMDiffOn_const
    intro p hp
    exact ⟨⟨(sub_pos.mpr hp.1.1).le, sub_le_sub_right hp.1.2 c⟩, hp.2⟩
  have he (p : ℝ × M) (hp : p ∈ Ioc c b ×ˢ univ) :
      oneFormHeatEvolutionEvaluationL2 g hg hflow X p = Ψ p := by
    apply ContinuousLinearMap.ext
    intro u
    refine SmoothCcTensor.denseRange_toL2.induction_on u
      (isClosed_eq (oneFormHeatEvolutionEvaluationL2 g hg hflow X p).continuous
        (Ψ p).continuous) ?_
    intro S
    let η := compactTensorToCovariant (g s) S
    have hpc : p.1 - c ∈ Icc 0 (b - c) :=
      ⟨(sub_pos.mpr hp.1.1).le, sub_le_sub_right hp.1.2 c⟩
    have heleft := oneFormHeatEvolution_unique g hc hgl hfl η
      ((oneFormHeatEvolution_isSolution g hsb hg hflow η).restrict le_rfl hcb.le)
      (oneFormHeatEvolution_initial g hsb hg hflow η)
    have hinit : oneFormHeatEvolution g hsb hg hflow η (c + 0) =
        oneFormHeatMap g hc hgl hfl η := by
      rw [add_zero]
      exact heleft ⟨hc.le, le_rfl⟩
    have heright := oneFormHeatEvolution_unique G hdt hG hfG
      (oneFormHeatMap g hc hgl hfl η)
      ((oneFormHeatEvolution_isSolution g hsb hg hflow η).slice hc.le le_rfl) hinit
    have hv := heright hpc
    change oneFormHeatEvolution g hsb hg hflow η (c + (p.1 - c)) = _ at hv
    rw [show c + (p.1 - c) = p.1 by ring] at hv
    rw [oneFormHeatEvolutionEvaluationL2_toL2 g hsb hg hflow X S
      ⟨hc.trans hp.1.1, hp.1.2⟩ p.2]
    change _ = oneFormHeatEvaluationHs G hdt hG hfG (g s) k X (p.1 - c, p.2)
      (B (SmoothCcTensor.toL2 S))
    rw [hB S, oneFormHeatEvaluationHs_ccTensorToHs G hdt hG hfG (g s) k X _ hpc]
    exact congrArg (fun α : Tensor0SField (I := I) (M := M) ∞ 1 =>
      α p.2 (fun _ => X p.2)) hv
  have hzU : z ∈ Ioc c b ×ˢ (univ : Set M) := ⟨⟨hcz, hz.1.2⟩, mem_univ _⟩
  have hnear : (Ioc c b ×ˢ (univ : Set M)) ∈ 𝓝[Ioc s b ×ˢ (univ : Set M)] z := by
    have hlo : ∀ᶠ p : ℝ × M in 𝓝 z, c < p.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hcz
    filter_upwards [(self_mem_nhdsWithin :
      (Ioc s b ×ˢ (univ : Set M)) ∈ 𝓝[Ioc s b ×ˢ (univ : Set M)] z),
      nhdsWithin_le_nhds hlo] with p hp hc'
    exact ⟨⟨hc', hp.1.2⟩, hp.2⟩
  refine ((hΨ z hzU).mono_of_mem_nhdsWithin hnear).congr_of_eventuallyEq ?_ (he z hzU)
  filter_upwards [hnear] with p hp
  exact he p hp

end RicciFlow.Analysis.Heat.Evolving
