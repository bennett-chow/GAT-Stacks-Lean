/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorReductionGenFloorChains

/-! # The triangle inequality for the path distance of a subset

`subsetPathEDist g S` is the infimum of the `g`-lengths of `C¹` curves `γ : ℝ → M` with
`γ([0, 1]) ⊆ S`. Two such curves are reparametrized by a smooth monotone map that is locally
constant near the endpoints (`Real.smoothTransition`, as in Mathlib's
`exists_lt_locally_constant_of_riemannianEDist_lt`); the reparametrized curves take all their
values in `S`, glue to a `C¹` curve on `[0, 2]` (`ContMDiff.piecewise_Iic`), and the glued
curve, rescaled to `[0, 1]`, bounds the distance by the sum of the lengths.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- A `C¹` curve with `γ([0, 1]) ⊆ S` is reparametrized on `[a, b]` by a curve with all its
values in `S`, the same endpoints and length, and locally constant near `a` and `b`. -/
private theorem exists_flat_reparam (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : Set M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) (hS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S)
    {a b : ℝ} (hab : a < b) :
    ∃ c : ℝ → M, c a = γ 0 ∧ c b = γ 1 ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c ∧
      (∀ s, c s ∈ S) ∧ riemannianPathELength g c a b = riemannianPathELength g γ 0 1 ∧
      c =ᶠ[𝓝 a] (fun _ => γ 0) ∧ c =ᶠ[𝓝 b] (fun _ => γ 1) := by
  let : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨a', haa', ha'b⟩ := exists_between hab
  obtain ⟨b', ha'b', hb'b⟩ := exists_between ha'b
  let η : ℝ → ℝ := fun t => Real.smoothTransition ((b' - a')⁻¹ * (t - a'))
  have hηI : ∀ t, η t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have A : ∀ t, t < a' → η t = 0 := by
    intro t ht
    simp only [η, Real.smoothTransition.zero_iff_nonpos]
    apply mul_nonpos_of_nonneg_of_nonpos
    · simpa using ha'b'.le
    · linarith
  have B : ∀ t, b' < t → η t = 1 := by
    intro t ht
    simp only [η, Real.smoothTransition.eq_one_iff_one_le, inv_mul_eq_div]
    rw [one_le_div₀] <;> linarith
  have hηs : ContDiff ℝ 1 η := by
    simp only [η]
    fun_prop
  refine ⟨γ ∘ η, by simp [A a haa'], by simp [B b hb'b], ?_, fun s => hS _ (hηI s), ?_, ?_, ?_⟩
  · exact hγ.comp (contMDiff_iff_contDiff.mpr hηs)
  · simp only [riemannianPathELength_eq_pathELength]
    rw [← A a haa', ← B b hb'b]
    apply pathELength_comp_of_monotoneOn hab.le
    · apply Monotone.monotoneOn
      apply Real.smoothTransition.monotone.comp
      intro t u htu
      dsimp only
      gcongr
    · exact (hηs.contDiffOn).differentiableOn one_ne_zero
    · exact (hγ.mdifferentiable one_ne_zero).mdifferentiableOn
  · filter_upwards [Iio_mem_nhds haa'] with t ht
    simp [A t ht]
  · filter_upwards [Ioi_mem_nhds hb'b] with t ht
    simp [B t ht]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Triangle inequality for `subsetPathEDist`.** -/
theorem subsetPathEDist_triangle (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : Set M)
    (x y z : M) :
    subsetPathEDist g S x z ≤ subsetPathEDist g S x y + subsetPathEDist g S y z := by
  let : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨u, hu, v, hv, huv⟩ := ENNReal.exists_add_lt_of_add_lt hr
  unfold subsetPathEDist at hu hv
  simp only [iInf_lt_iff] at hu hv
  obtain ⟨γ₁, hγ₁, h10, h11, hS1, hl1⟩ := hu
  obtain ⟨γ₂, hγ₂, h20, h21, hS2, hl2⟩ := hv
  obtain ⟨c₁, hc10, hc11, hc1, hcS1, hcl1, -, hcf1⟩ :=
    exists_flat_reparam g S γ₁ hγ₁ hS1 (zero_lt_one' ℝ)
  obtain ⟨c₂, hc21, hc22, hc2, hcS2, hcl2, hcf2, -⟩ :=
    exists_flat_reparam g S γ₂ hγ₂ hS2 one_lt_two
  let c := piecewise (Iic (1 : ℝ)) c₁ c₂
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c := by
    refine ContMDiff.piecewise_Iic hc1 hc2 ?_
    rw [h11] at hcf1
    rw [h20] at hcf2
    exact hcf1.trans hcf2.symm
  have hcS : ∀ s, c s ∈ S := by
    intro s
    by_cases hs : s ∈ Iic (1 : ℝ)
    · simp only [c, piecewise_eq_of_mem _ _ _ hs]
      exact hcS1 s
    · simp only [c, piecewise_eq_of_notMem _ _ _ hs]
      exact hcS2 s
  have hc0 : c 0 = x := by
    simp only [c, piecewise_eq_of_mem _ _ _ (show (0 : ℝ) ∈ Iic 1 by simp)]
    rw [hc10, h10]
  have hc2' : c 2 = z := by
    simp only [c, piecewise_eq_of_notMem _ _ _ (show (2 : ℝ) ∉ Iic 1 by norm_num)]
    rw [hc22, h21]
  have hle := subsetPathEDist_le_of_curve g S (fun u => c (0 + u * (2 - 0)))
    (hc.comp (contMDiff_iff_contDiff.mpr (by fun_prop)))
    (fun u _ => hcS _) (s := 0) (s' := 1) (by simp) (by simp)
  simp only [zero_add, zero_mul, one_mul, sub_zero, min_eq_left zero_le_one,
    max_eq_right zero_le_one] at hle
  have hlen : riemannianPathELength g (fun u => c (u * 2)) 0 1 =
      riemannianPathELength g c 0 2 := by
    have h := riemannianPathELength_affine_of_le g c hc (s := 0) (s' := 2) zero_le_two
    simpa using h
  rw [hc0, hc2', hlen,
    ← riemannianPathELength_add g c zero_le_one one_le_two] at hle
  have e1 : riemannianPathELength g c 0 1 = riemannianPathELength g γ₁ 0 1 := by
    rw [← hcl1]
    simp only [riemannianPathELength_eq_pathELength]
    refine pathELength_congr fun t ht => ?_
    have : t ≤ 1 := ht.2
    simp [c, this]
  have e2 : riemannianPathELength g c 1 2 = riemannianPathELength g γ₂ 0 1 := by
    rw [← hcl2]
    simp only [riemannianPathELength_eq_pathELength]
    refine pathELength_congr_Ioo fun t ht => ?_
    have : ¬ t ≤ 1 := not_le.mpr ht.1
    simp [c, this]
  rw [e1, e2] at hle
  exact hle.trans_lt (lt_of_le_of_lt (add_le_add hl1.le hl2.le) huv)

end RicciFlow.Bamler.Structure
