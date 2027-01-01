/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracSupportedGraph
public import Smoothability.Topology.TangentDiracInverseDensityLp
public import Smoothability.Topology.TangentDiracChartUnweight
public import Smoothability.Topology.TangentDiracChartSupport

/-! # Supported graph approximation for the original unweighted chart Dirac operator -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance originalGraphBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance originalGraphVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance originalGraphMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Actual compact cutoff coordinates of every original native Dirac annihilator
have supported smooth graph approximants for P itself. Density is removed using
one genuine compact support bound, and the actual unweighted forcing is retained. -/
theorem exists_spinorL2_coordinateLocalization_annihilator_original_graph
    (a b : M) (β : Basis (Fin 4) ℝ F) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let ν := (Module.finBasis ℝ F).addHaar
    let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    let C := fun j y => (s.spinorDiracChartPrincipalCoefficient a b β j y).restrictScalars ℝ
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 (ν.restrict Ω),
      (∀ ζ : s.SmoothSpinorL2, A (s.spinorL2Embedding ζ) =ᵐ[ν.restrict Ω]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ζ x)) ∘ (extChartAt I a).symm) ∧
      ∀ v : s.SpinorL2,
        (∀ ψ : s.SmoothSpinorH1, inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = 0) →
        ∀ χ : F → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
        let u := fun y => χ y • A v y
        let f := fun y => (δ y)⁻¹ •
          ∑ j : Fin 4, fderiv ℝ χ y (β j) • C j y (δ y • A v y)
        MemLp u 2 ν ∧ MemLp f 2 ν ∧
          (∀ y, y ∉ tsupport χ → u y = 0 ∧ f y = 0) ∧
          ∃ Ψ : ℝ → F → S,
            (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set F, IsCompact L ∧ L ⊆ Ω ∧
              tsupport χ ⊆ L ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
                ContDiff ℝ ∞ (Ψ ε) ∧ tsupport (Ψ ε) ⊆ L ∧
                  tsupport (s.spinorDiracChartOperator a b (Ψ ε)) ⊆ L ∧
                  MemLp (Ψ ε) 2 ν ∧ MemLp (s.spinorDiracChartOperator a b (Ψ ε)) 2 ν) ∧
            Tendsto (fun ε => eLpNorm (Ψ ε - u) 2 ν) (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun ε => eLpNorm (s.spinorDiracChartOperator a b (Ψ ε) - f) 2 ν)
              (𝓝[>] 0) (𝓝 0) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let ν := (Module.finBasis ℝ F).addHaar
  let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
  obtain ⟨A, hA, hgraph⟩ :=
    s.exists_spinorL2_coordinateLocalization_annihilator_graph a b β K hK ha hb Ω hΩK hΩ
  refine ⟨A, hA, fun v hv χ hχ hc hs => ?_⟩
  obtain ⟨hu, hf, hsupport, Φ, ⟨ε₀, hε₀, L, hL, hLΩ, hΦ⟩, ht, hQt⟩ :=
    hgraph v hv χ hχ hc hs
  let w := fun y => χ y • (δ y • A v y)
  let g := fun y => ∑ j : Fin 4, fderiv ℝ χ y (β j) •
    (s.spinorDiracChartPrincipalCoefficient a b β j y).restrictScalars ℝ (δ y • A v y)
  let L' := L ∪ tsupport χ
  have hL' : IsCompact L' := hL.union hc.isCompact
  have hL'Ω : L' ⊆ Ω := union_subset hLΩ hs
  have hw0 (y : F) (hy : y ∉ L') : w y = 0 := (hsupport y (fun h => hy (Or.inr h))).1
  have hg0 (y : F) (hy : y ∉ L') : g y = 0 := (hsupport y (fun h => hy (Or.inr h))).2
  obtain ⟨_, _, hbound⟩ :=
    s.exists_originalDiracChartDensity_inv_L2_bound a L' hL' (hL'Ω.trans hΩ)
  have hew : (fun y => (δ y)⁻¹ • w y) = (fun y => χ y • A v y) := by
    funext y
    by_cases hy : y ∈ tsupport χ
    · have hn : δ y ≠ 0 := by
        apply ne_of_gt (chartVolumeDensity_pos (I := I) a _)
        simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          (extChartAt I a).map_target (interior_subset (hΩ (hs hy)))
      simp only [w, smul_smul]
      congr 1
      calc
        (δ y)⁻¹ * (χ y * δ y) = χ y * ((δ y)⁻¹ * δ y) := by ring
        _ = χ y := by rw [inv_mul_cancel₀ hn, mul_one]
    · simp only [w, image_eq_zero_of_notMem_tsupport hy, zero_smul, smul_zero]
  let Ψ := fun ε y => (δ y)⁻¹ • Φ ε y
  have hΨ (ε : ℝ) (he : 0 < ε) (he' : ε < ε₀) :
      ContDiff ℝ ∞ (Ψ ε) ∧ HasCompactSupport (Ψ ε) ∧ tsupport (Ψ ε) ⊆ L := by
    obtain ⟨hd, htΦ, _, _, _⟩ := hΦ ε he he'
    have hcΦ : HasCompactSupport (Φ ε) :=
      hL.of_isClosed_subset (isClosed_tsupport _) htΦ
    obtain ⟨hdΨ, hcΨ, hsΨ, _⟩ := s.contDiff_originalDiracChartDensity_inv_smul
      a Ω Ω.isOpen hΩ (Φ ε) hd hcΦ (htΦ.trans hLΩ)
    exact ⟨hdΨ, hcΨ, hsΨ.trans htΦ⟩
  have heP (ε : ℝ) (he : 0 < ε) (he' : ε < ε₀) :
      s.spinorDiracChartOperator a b (Ψ ε) =
        fun y => (δ y)⁻¹ • s.spinorDiracChartFormalTranspose a b β (Φ ε) y := by
    obtain ⟨hd, htΦ, hQtΦ, _, _⟩ := hΦ ε he he'
    have hcΦ : HasCompactSupport (Φ ε) :=
      hL.of_isClosed_subset (isClosed_tsupport _) htΦ
    have heq := s.spinorDiracChartOperator_unweight a b β K hK ha hb Ω hΩK hΩ
      (Φ ε) hd hcΦ (htΦ.trans hLΩ)
    funext y
    by_cases hy : y ∈ Ω
    · exact heq hy
    · have hn : y ∉ L := fun hyL => hy (hLΩ hyL)
      have hnΨ : y ∉ tsupport (Ψ ε) := fun hyΨ => hn ((hΨ ε he he').2.2 hyΨ)
      rw [s.spinorDiracChartOperator_eq_zero_of_notMem_tsupport a b (Ψ ε) hnΨ,
        image_eq_zero_of_notMem_tsupport (fun h => hn (hQtΦ h)), smul_zero]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < ε₀ := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε he he'
    exact ⟨he, he'⟩
  have hinput := (hbound w hu hw0).1
  rw [hew] at hinput
  refine ⟨hinput, (hbound g hf hg0).1, ?_, Ψ, ?_, ?_, ?_⟩
  · intro y hy
    have hz : w y = 0 ∧ g y = 0 := hsupport y hy
    exact ⟨by simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul],
      by change (δ y)⁻¹ • g y = 0; rw [hz.2, smul_zero]⟩
  · refine ⟨ε₀, hε₀, L', hL', hL'Ω, subset_union_right, fun ε he he' => ?_⟩
    have hp := hΨ ε he he'
    have hm := hΦ ε he he'
    refine ⟨hp.1, hp.2.2.trans subset_union_left,
      (s.tsupport_spinorDiracChartOperator_subset a b _).trans
        (hp.2.2.trans subset_union_left), ?_, ?_⟩
    · exact (hbound (Φ ε) hm.2.2.2.1 (fun y hy =>
        image_eq_zero_of_notMem_tsupport (fun ht => hy (Or.inl (hm.2.1 ht))))).1
    · rw [heP ε he he']
      exact (hbound _ hm.2.2.2.2 (fun y hy =>
        image_eq_zero_of_notMem_tsupport (fun ht => hy (Or.inl (hm.2.2.1 ht))))).1
  · have hi := s.tendsto_originalDiracChartDensity_inv_smul a L' hL' (hL'Ω.trans hΩ)
      (𝓝[>] 0) Φ w hu hw0 (by
        filter_upwards [hev] with ε he
        have hm := hΦ ε he.1 he.2
        exact ⟨hm.2.2.2.1, fun y hy =>
          image_eq_zero_of_notMem_tsupport (fun ht => hy (Or.inl (hm.2.1 ht)))⟩) ht
    change Tendsto (fun ε => eLpNorm (Ψ ε - fun y => (δ y)⁻¹ • w y) 2 ν)
      (𝓝[>] 0) (𝓝 0) at hi
    rw [hew] at hi
    exact hi
  · have hi := s.tendsto_originalDiracChartDensity_inv_smul a L' hL' (hL'Ω.trans hΩ)
      (𝓝[>] 0) (fun ε => s.spinorDiracChartFormalTranspose a b β (Φ ε)) g hf hg0 (by
        filter_upwards [hev] with ε he
        have hm := hΦ ε he.1 he.2
        exact ⟨hm.2.2.2.2, fun y hy =>
          image_eq_zero_of_notMem_tsupport (fun ht => hy (Or.inl (hm.2.2.1 ht)))⟩) hQt
    apply hi.congr'
    filter_upwards [hev] with ε he
    rw [heP ε he.1 he.2]
    rfl

end Smoothability.TangentSpinLift
