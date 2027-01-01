/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartDensityTransport

/-! # Unweighting genuine compact smooth tests by the original positive metric density -/
public section
noncomputable section
open Bundle TauCeti Module Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- The literal inverse original density times a compact smooth test remains
globally smooth. Inverse-density smoothness is used only on the genuine
chart interior; outside the test support the function has an actual zero germ. -/
theorem contDiff_originalDiracChartDensity_inv_smul (a : M)
    (Ω : Set F) (ho : IsOpen Ω) (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (θ : F → S) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ Ω) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    let ψ := fun y => (δ y)⁻¹ • θ y
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport θ ∧
      (fun y => δ y • ψ y) = θ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
  let ψ := fun y => (δ y)⁻¹ • θ y
  have hd : ContDiffOn ℝ ∞ δ Ω := s.contDiffOn_originalDiracChartDensity a Ω hΩ
  have hn (y : F) (hy : y ∈ Ω) : δ y ≠ 0 := by
    apply ne_of_gt (chartVolumeDensity_pos (I := I) a _)
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I a).map_target (interior_subset (hΩ hy))
  have hψOn : ContDiffOn ℝ ∞ ψ Ω := (hd.inv hn).smul hθ.contDiffOn
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport θ
    · exact hψOn.contDiffAt (ho.mem_nhds (hs hy))
    · apply (contDiffAt_const :
        ContDiffAt ℝ ∞ (fun _ : F => (0 : S)) y).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hy] with z hz
      simp only [ψ, image_eq_zero_of_notMem_tsupport hz, smul_zero]
  have hsupport : tsupport ψ ⊆ tsupport θ := tsupport_smul_subset_right _ θ
  have hcompact : HasCompactSupport ψ :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport ψ) hsupport
  refine ⟨hψ, hcompact, hsupport, ?_⟩
  funext y
  by_cases hy : y ∈ Ω
  · change δ y • ((δ y)⁻¹ • θ y) = θ y
    rw [smul_smul, mul_inv_cancel₀ (hn y hy), one_smul]
  · have hθ0 : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hs ht))
    simp only [hθ0, smul_zero]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M]

/-- The ORIGINAL P applied to the actual unweighted compact test is the inverse
original density times Q of the given test, derived from the proved density square. -/
theorem spinorDiracChartOperator_unweight (a b : M) (β : Basis (Fin 4) ℝ F)
    (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target)
    (θ : F → S) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ Ω) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    Set.EqOn (s.spinorDiracChartOperator a b (fun y => (δ y)⁻¹ • θ y))
      (fun y => (δ y)⁻¹ • s.spinorDiracChartFormalTranspose a b β θ y) Ω := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
  let ψ := fun y => (δ y)⁻¹ • θ y
  obtain ⟨hψ, hcψ, hsψ, he⟩ :=
    s.contDiff_originalDiracChartDensity_inv_smul a Ω Ω.isOpen hΩ θ hθ hc hs
  have ht := s.spinorDiracChartFormalTranspose_density a b β K hK ha hb Ω hΩK hΩ
    ψ hψ hcψ (hsψ.trans hs)
  change Set.EqOn (s.spinorDiracChartFormalTranspose a b β (fun y => δ y • ψ y))
    (fun y => δ y • s.spinorDiracChartOperator a b ψ y) Ω at ht
  rw [he] at ht
  change Set.EqOn (s.spinorDiracChartOperator a b ψ)
    (fun y => (δ y)⁻¹ • s.spinorDiracChartFormalTranspose a b β θ y) Ω
  intro y hy
  have hn : δ y ≠ 0 := by
    apply ne_of_gt (chartVolumeDensity_pos (I := I) a _)
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I a).map_target (interior_subset (hΩ hy))
  change s.spinorDiracChartOperator a b ψ y =
    (δ y)⁻¹ • s.spinorDiracChartFormalTranspose a b β θ y
  rw [ht hy, smul_smul, inv_mul_cancel₀ hn, one_smul]

end Smoothability.TangentSpinLift
