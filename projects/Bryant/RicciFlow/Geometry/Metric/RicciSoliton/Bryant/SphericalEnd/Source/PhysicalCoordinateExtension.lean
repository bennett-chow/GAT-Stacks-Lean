/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Approximation
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth Lipschitz extension relative to physical chart cores -/
noncomputable section
open Bundle Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry Manifold
open scoped ContDiff Manifold NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem abs_sub_le_of_edist_bound (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {L : ℝ≥0} {x y : M}
    (h : edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    |f x - f y| ≤ L * (riemannianEDistOf g x y).toReal := by
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (riemannianEDistOf_ne_top g x y)) h
  simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.coe_toReal] using he

/-- Smooth a real Riemannian 1-Lipschitz function while fixing a neighborhood
of a prescribed closed set on which it was already smooth. The resulting
Lipschitz constant is independent of the cutoff and the manifold. -/
theorem exists_relative_smooth_lipschitz_approx (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hLip : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y)
    {C U : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hreg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C^∞⟮I,M; ℝ⟯, (∀ᶠ p in 𝓝ˢ C, G p = f p) ∧
      (∀ p, |G p - f p| ≤ ε) ∧
      ∀ p q, edist (G p) (G q) ≤ 4 * riemannianEDistOf g p q := by
  obtain ⟨χ,hzero,hone,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    hU.isClosed_compl hC (disjoint_compl_left_iff_subset.mpr hCU)
  obtain ⟨B,hB,hχL⟩ := exists_riemannian_lipschitz_of_contMDiff g (χ.contMDiff.of_le (by simp))
  let δ := min ε (1 / ((B : ℝ) + 1))
  have hden : 0 < (B : ℝ) + 1 := by positivity
  have hδ : 0 < δ := lt_min hε (one_div_pos.mpr hden)
  have hδB : δ * (B : ℝ) ≤ 1 := by
    have ht := (le_div_iff₀ hden).mp (min_le_right ε (1 / ((B : ℝ) + 1)))
    dsimp [δ]
    nlinarith only [ht,hδ.le]
  obtain ⟨F,hF,hFd⟩ := Metric.exists_contMDiff_approx_of_riemannian_lipschitz g hLip hδ
  have hFL (x y : M) : edist (F x) (F y) ≤ ((3 : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y := by
    apply edist_map_le_of_metric_mfderiv_bound g (by norm_num : (0:ℝ≥0) < 3)
      (F.contMDiff.of_le (by simp)) _ x y
    intro z v
    change |mvfderiv I F z v| ≤ 3 * Real.sqrt (g.inner z v v)
    exact hFd z v
  let G (x : M) := χ x * f x + (1 - χ x) * F x
  have hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G := by
    intro x
    by_cases hx : x ∈ U
    · exact ((χ.contMDiff.contMDiffAt.mul ((hreg x hx).contMDiffAt (hU.mem_nhds hx))).add
        ((contMDiffAt_const.sub χ.contMDiff.contMDiffAt).mul F.contMDiff.contMDiffAt))
    · apply F.contMDiff.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [nhds_le_nhdsSet (show x ∈ Uᶜ from hx) hzero] with y hy
      simp [G,hy]
  refine ⟨⟨G,hG⟩, ?_, ?_, ?_⟩
  · filter_upwards [hone] with y hy
    simp [G,hy]
  · intro p
    change |G p - f p| ≤ ε
    rw [show G p - f p = (1 - χ p) * (F p - f p) by dsimp [G]; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ p).2)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (hχ p).1) (abs_nonneg _)).trans
      (by simpa using (hF p).trans (min_le_left _ _))
  · intro x y
    let d := (riemannianEDistOf g x y).toReal
    have hfxy : |f x - f y| ≤ d := by
      simpa using abs_sub_le_of_edist_bound g (L := 1) (by simpa using hLip x y)
    have hFxy : |F x - F y| ≤ 3 * d := by
      simpa using abs_sub_le_of_edist_bound g (hFL x y)
    have hcxy : |χ x - χ y| ≤ B * d := abs_sub_le_of_edist_bound g (hχL x y)
    have h1x := sub_nonneg.mpr (hχ x).2
    have hdecomp : G x - G y = χ x * (f x - f y) + (1-χ x) * (F x - F y) +
        (χ x-χ y) * (f y - F y) := by dsimp [G]; ring
    have hreal : |G x - G y| ≤ 4 * d := calc
      |G x - G y| ≤ |χ x * (f x - f y)| + |(1 - χ x) * (F x - F y)| +
          |(χ x - χ y) * (f y - F y)| := by
            rw [hdecomp]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ χ x * d + (1-χ x) * (3*d) + ((B:ℝ)*d)*δ := by
        simp only [abs_mul, abs_of_nonneg (hχ x).1, abs_of_nonneg h1x]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfxy (hχ x).1)
          (mul_le_mul_of_nonneg_left hFxy h1x))
          (mul_le_mul hcxy (by rw [abs_sub_comm]; exact hF y) (abs_nonneg _) (by positivity))
      _ ≤ 4 * d := by
        have hd : 0 ≤ d := ENNReal.toReal_nonneg
        nlinarith only [mul_nonneg (hχ x).1 hd, mul_le_mul_of_nonneg_right hδB hd]
    change edist (G x) (G y) ≤ _
    rw [edist_dist, Real.dist_eq]
    simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y), d] using
      ENNReal.ofReal_le_ofReal hreal

omit [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_lipschitz_extension_for_riemannian_distance
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0} {U : Set M}
    (hLip : ∀ x ∈ U, ∀ y ∈ U, edist (f x) (f y) ≤ L * riemannianEDistOf g x y) :
    ∃ F : M → ℝ, (∀ x y, edist (F x) (F y) ≤ L * riemannianEDistOf g x y) ∧ EqOn f F U := by
  let : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun x y => riemannianEDistOf_ne_top g x y)
  have h : LipschitzOnWith L f U := hLip
  exact h.extend_real

/-- Physical smooth coordinates prescribed on an open neighborhood extend
smoothly from a closed core, with a Lipschitz constant at most four times the
given one. All distances in the hypothesis are ambient Riemannian distances. -/
theorem exists_smooth_coordinate_extension (g : SmoothRiemannianMetric I M) {L : ℝ≥0}
    (hL : 0 < L) {f : M → ℝ} {C U : Set M} (hC : IsClosed C) (hU : IsOpen U)
    (hCU : C ⊆ U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, edist (f x) (f y) ≤ L * riemannianEDistOf g x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C^∞⟮I, M; ℝ⟯, (∀ᶠ p in 𝓝ˢ C, G p = f p) ∧
      (∀ p ∈ U, |G p - f p| ≤ ε) ∧
      ∀ p q, edist (G p) (G q) ≤ (4 * (L : ℝ≥0∞)) * riemannianEDistOf g p q := by
  obtain ⟨F,hF,heq⟩ := exists_lipschitz_extension_for_riemannian_distance g hLip
  have hpos : 0 < (L : ℝ) := hL
  let f₁ (p : M) := F p / (L : ℝ)
  have hf₁ (x y : M) : edist (f₁ x) (f₁ y) ≤ riemannianEDistOf g x y := by
    rw [edist_dist, Real.dist_eq, show f₁ x - f₁ y = (F x - F y) / (L : ℝ) from
      (sub_div _ _ _).symm, abs_div, abs_of_pos hpos, ←
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)]
    exact ENNReal.ofReal_le_ofReal <| (div_le_iff₀ hpos).mpr <|
      (abs_sub_le_of_edist_bound g (hF x y)).trans_eq (mul_comm _ _)
  have hreg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f₁ U :=
    by
      change ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => F x / (L:ℝ)) U
      simp only [div_eq_mul_inv]
      exact (hf.congr heq.symm).mul (contMDiffOn_const (c := (L:ℝ)⁻¹))
  obtain ⟨G,hG,hap,hGL⟩ := exists_relative_smooth_lipschitz_approx g hf₁ hC hU hCU hreg
    (div_pos hε hpos)
  let Q : C^∞⟮I, M; ℝ⟯ := ⟨fun x => (L:ℝ) * G x, contMDiff_const.mul G.contMDiff⟩
  have hdiff (x : M) : Q x - F x = (L:ℝ) * (G x - f₁ x) := by dsimp [Q,f₁]; field_simp
  refine ⟨Q,?_,?_,?_⟩
  · filter_upwards [hG, hU.mem_nhdsSet.mpr hCU] with x hx hxU
    rw [heq hxU, ← sub_eq_zero, hdiff,hx,sub_self,mul_zero]
  · intro x hx
    rw [heq hx, hdiff, abs_mul, abs_of_pos hpos, mul_comm]
    exact (le_div_iff₀ hpos).mp (hap x)
  · intro x y
    have hd : |G x - G y| ≤ 4 * (riemannianEDistOf g x y).toReal :=
      abs_sub_le_of_edist_bound g (L := 4) (by simpa using hGL x y)
    rw [edist_dist,Real.dist_eq,show Q x - Q y = (L:ℝ)*(G x - G y) from (mul_sub ..).symm,
      abs_mul,abs_of_pos hpos,ENNReal.ofReal_mul hpos.le,ENNReal.ofReal_coe_nnreal]
    have hd' := ENNReal.ofReal_le_ofReal hd
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)] at hd'
    exact (mul_le_mul_right hd' _).trans_eq (by ring)

end BryantBlueprint.SphericalEnd
