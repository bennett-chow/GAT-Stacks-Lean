/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormedNormalResidualRegularity

/-! # Vanishing of all prescribed intrinsic causal residual jets at equal times -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

omit [FiniteDimensional ℝ E] in
private theorem uniqueDiffOn_nonpositive_pair_gap :
    UniqueDiffOn ℝ {z : (ℝ × E) × (ℝ × E) | z.1.1 ≤ z.2.1} := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    change a * x.1.1 + b * y.1.1 ≤ a * x.2.1 + b * y.2.1
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  · refine ⟨((0, 0), (1, 0)), ?_⟩
    apply interior_maximal
      (show {z : (ℝ × E) × (ℝ × E) | z.1.1 < z.2.1} ⊆ {z | z.1.1 ≤ z.2.1} from
        fun z h => (show z.1.1 < z.2.1 from h).le)
      (isOpen_lt continuous_fst.fst continuous_snd.fst)
    norm_num

/-- Every actual original-model coordinate derivative through the prescribed
order vanishes at and before equal times, in every preferred product chart.
The derivatives are those of the genuine zero-extended differential residual. -/
theorem intrinsicNormalResidual_iteratedFDeriv_eq_zero
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ} (hO₀ : IsOpen O₀) (hO : IsOpen O)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    {q N : ℕ} (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (c : (ℝ × M) × (ℝ × M)) {v : (ℝ × E) × (ℝ × E)}
    (hv : v ∈ (extChartAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) c).target)
    (hv₁ : v.1.1 ∈ O) (hv₂ : v.2.1 ∈ O) (hvt : v.1.1 ≤ v.2.1) {k : ℕ} (hk : k ≤ q) :
    iteratedFDeriv ℝ k
      (Function.uncurry (intrinsicNormalResidual g Q d.coefficients d.domain d.radius N) ∘
        (extChartAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) c).symm) v = 0 := by
  let κ := extChartAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) c
  let V := κ.target ∩ {w | w.1.1 ∈ O ∧ w.2.1 ∈ O}
  have htimes (w : (ℝ × E) × (ℝ × E)) :
      (κ.symm w).1.1 = w.1.1 ∧ (κ.symm w).2.1 = w.2.1 := by
    dsimp only [κ]
    simp only [extChartAt_prod]
    exact ⟨rfl, rfl⟩
  have hV : IsOpen V := (isOpen_extChartAt_target c).inter
    ((hO.preimage continuous_fst.fst).inter (hO.preimage continuous_snd.fst))
  have hvV : v ∈ V := ⟨hv, hv₁, hv₂⟩
  have hc := (contMDiffOn_extChartAt_symm
    (I := (𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) (n := q) c).mono
    (show V ⊆ κ.target from inter_subset_left)
  have hreg := ((intrinsicNormalResidual_contMDiffOn_of_modelAtlas e b g hO₀ hO hg
    Q hQ d hN).comp hc (by
      intro w hw
      exact ⟨⟨(htimes w).1.symm ▸ hw.2.1, mem_univ _⟩,
        ⟨(htimes w).2.symm ▸ hw.2.2, mem_univ _⟩⟩)).contDiffOn
  let W := {w : (ℝ × E) × (ℝ × E) | w.1.1 ≤ w.2.1} ∩ V
  have hW : UniqueDiffOn ℝ W := uniqueDiffOn_nonpositive_pair_gap.inter hV
  have hvW : v ∈ W := ⟨hvt, hvV⟩
  have hzero : EqOn
      (Function.uncurry (intrinsicNormalResidual g Q d.coefficients d.domain d.radius N) ∘ κ.symm)
      (0 : ((ℝ × E) × (ℝ × E)) → ℝ) W := by
    intro w hw
    apply intrinsicNormalResidual_causal
    rw [(htimes w).1, (htimes w).2]
    exact hw.1
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hW
    ((hreg.contDiffAt (hV.mem_nhds hvV)).of_le (by exact_mod_cast hk)) hvW,
    iteratedFDerivWithin_congr hzero hvW k]
  simp

end HeatParametrix
