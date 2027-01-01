/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpInitial
import RicciFlow.Geometry.Flow.RicciFlow.NativeSelectedRowQuotientAction

/-! # Constant-one weighted contraction for forward sharp solutions -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}


/-- The actual moving k-weighted energy cannot increase in forward physical time. -/
def nativeForwardSharpContractionContract (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT) : Prop :=
  let q := (S.family.metric c).restrictOpen U
  let g := fun t => (S.family.metric (c - t)).restrictOpen U
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
    ⟨fun x : U => k (c - t) (x : M),
      (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
  let J := vectorL2FamilyMass q g hb
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |κ t x| ≤ A,
    let W := fun t : Icc (0 : ℝ) T => vectorL2Mul q (κ t) (κ t).contMDiff A hA (ha t)
    ∀ {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T),
      let t : Icc (0 : ℝ) T := ⟨b, hb0.le, hbT⟩
      let z : Icc (0 : ℝ) b := ⟨0, le_rfl, hb0.le⟩
      let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
      ∀ u, nativeForwardSharpTrace (solutionOnRestrictOpen S U) hT F hb0 hbT u →
        ⟪W t₀ (u z), u z⟫_ℝ ≤ J t (W t (u e)) (u e)

omit [I.Boundaryless] in
private lemma reciprocal (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x) (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (k x)⁻¹))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |(k x)⁻¹| ≤ B) (x : TensorL2 1 0 q) :
    vectorL2Mul q _ hs B hB hb (vectorL2Mul q k k.contMDiff A hA ha x) = x := by
  have hprod (y : M) : |(k y)⁻¹ * k y| ≤ B * A := by
    rw [abs_mul]
    exact mul_le_mul (hb y) (ha y) (abs_nonneg _) hB
  have h := vectorL2Mul_mul q _ k hs k.contMDiff B A hB hA hb ha hprod
  have he : (fun y => (k y)⁻¹ * k y) = fun _ => (1 : ℝ) :=
    funext fun y => inv_mul_cancel₀ (hp y).ne'
  have hconst (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (h : ∀ y, |f y| ≤ B * A) (he : f = fun _ => 1) :
      vectorL2Mul q f hf (B * A) (mul_nonneg hB hA) h x = x := by
    subst f
    rw [vectorL2Mul_const, one_smul, ContinuousLinearMap.id_apply]
  rw [← ContinuousLinearMap.comp_apply, ← h]
  exact hconst _ _ _ he

omit [I.Boundaryless] in
private lemma weighted_square (g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x) (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (k x)⁻¹))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |(k x)⁻¹| ≤ B) (x y : TensorL2 1 0 g) :
    2 * ⟪x, y⟫_ℝ ≤ ⟪vectorL2Mul g _ hs B hB hb x, x⟫_ℝ +
      ⟪vectorL2Mul g k k.contMDiff A hA ha y, y⟫_ℝ := by
  let W := vectorL2Mul g k k.contMDiff A hA ha
  let L := vectorL2Mul g _ hs B hB hb
  have hi (u) : L (W u) = u := reciprocal g k hp hs hA hB ha hb u
  have hxy : ⟪L x, W y⟫_ℝ = ⟪x, y⟫_ℝ :=
    (vectorL2Mul_pairing_symm g _ hs B hB hb x (W y)).trans (congrArg _ (hi y))
  have h : 0 ≤ ⟪L (x - W y), x - W y⟫_ℝ :=
    vectorL2Mul_pairing_nonneg g _ hs B hB hb (fun z => (inv_pos.mpr (hp z)).le) _
  rw [map_sub, hi, inner_sub_left, inner_sub_right, inner_sub_right, hxy,
    real_inner_comm x y, real_inner_comm (W y) y] at h
  change 2 * ⟪x, y⟫_ℝ ≤ ⟪L x, x⟫_ℝ + ⟪W y, y⟫_ℝ
  linarith only [h]

open private l2_weight_transport from
  RicciFlow.Geometry.Flow.RicciFlow.NativeOpenQuotientAction

omit [I.Boundaryless] in
private lemma moving_square (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hm : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C) (t : K)
    (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x) (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (k x)⁻¹))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |(k x)⁻¹| ≤ B) (x y : TensorL2 1 0 q) :
    let J := vectorL2FamilyMass q g hm t
    2 * J x y ≤ J (vectorL2Mul q _ hs B hB hb x) x +
      J (vectorL2Mul q k k.contMDiff A hA ha y) y := by
  intro J
  let G := vectorL2MetricEquiv q (g t) (hm t t.property)
  have ht := l2_weight_transport q (g t) (hm t t.property)
  change 2 * ⟪G x, G y⟫_ℝ ≤ ⟪G (vectorL2Mul q _ hs B hB hb x), G x⟫_ℝ +
    ⟪G (vectorL2Mul q k k.contMDiff A hA ha y), G y⟫_ℝ
  dsimp only [G]
  rw [ht, ht]
  exact weighted_square (g t) k hp hs hA hB ha hb _ _

open private initial_mass from RicciFlow.Geometry.Flow.RicciFlow.NativeDominatedQuotientFamily
open private selected_initial_value from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSelectedRowQuotientAction

omit [SigmaCompactSpace M] in
private lemma inverse_estimate
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hU : IsCompact (closure (U : Set M)))
    (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT) :
  let q := (S.family.metric c).restrictOpen U
  let g := fun t => (S.family.metric (c - t)).restrictOpen U
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
    ⟨fun x : U => k (c - t) (x : M),
      (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
  let J := vectorL2FamilyMass q g hb
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  ∃ A : ℝ, 0 ≤ A ∧ (∀ t : Icc (0 : ℝ) T, ∀ x, |κ t x| ≤ A) ∧
  ∃ B : ℝ, ∃ hB : 0 ≤ B,
  ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (κ t x)⁻¹),
  ∃ hb' : ∀ t : Icc (0 : ℝ) T, ∀ x, |(κ t x)⁻¹| ≤ B,
    let L := fun t : Icc (0 : ℝ) T => vectorL2Mul q _ (hs t) B hB (hb' t)
    ∀ (a : TensorL2 1 0 q) (t : Icc (0 : ℝ) T),
      J t (L t (F.vectorL2 a t)) (F.vectorL2 a t) ≤ ⟪L t₀ a, a⟫_ℝ := by
  intro q g hb κ J t₀
  have rev (t) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ Icc (c - T) c :=
    ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let hA := fun t (ht : t ∈ Icc (0 : ℝ) T) => F.connectionBound (c - t) (rev t ht)
  have hR0 : 0 ≤ F.curvatureConstant := zero_le_one.trans F.curvatureConstant_ge_one
  obtain ⟨Ak, hAk, hak, A, B, C₁, D₁, hBndA, hBndB, hC₁, hD₁,
      hs, hd, ha, hgrad, hc, hdg, hw⟩ :=
    native_open_prescribed_quotient_action S hS k hk hpos hheat hU U subset_closure
      hT hR0 hR0 hreg hb hA
      (fun t ht => F.ricciBound (c - t) (rev t ht))
      (fun t ht => F.scalarBound (c - t) (rev t ht))
  refine ⟨Ak, hAk, hak, A, hBndA, hs, ha, ?_⟩
  intro L a t
  let v := F.vectorL2 a
  let Y := F.vectorH1 a
  obtain ⟨p₀, hm, hd₀, _, hva, hvp⟩ := F.vectorWeak a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hD, _, _, hbal⟩ := hw v Y p₀ hm hd₀ hva hvp
  have he := (hbal t t.property).1
  have hI := intervalIntegral.integral_nonneg_of_forall (μ := volume) t.property.1 hD
  have h0 : v t₀ = a := selected_initial_value (solutionOnRestrictOpen S U) hT F a
  have he' := (le_add_of_nonneg_right (mul_nonneg zero_le_two hI)).trans_eq he
  change J (projIcc 0 T hT.le t) (L (projIcc 0 T hT.le t) (v (projIcc 0 T hT.le t)))
    (v (projIcc 0 T hT.le t)) ≤ J t₀ (L t₀ (v t₀)) (v t₀) at he'
  rw [projIcc_of_mem hT.le t.property, h0] at he'
  exact he'.trans_eq (initial_mass (fun r => (S.family.metric r).restrictOpen U) hT hb _ _)

omit [SigmaCompactSpace M] in
/-- Test reverse evolution against the weighted terminal value of the forward path. -/
theorem native_forward_sharp_contraction
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hU : IsCompact (closure (U : Set M)))
    (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT) :
    nativeForwardSharpContractionContract S k hT U F := by
  unfold nativeForwardSharpContractionContract
  intro q g hb κ J t₀
  obtain ⟨A, hA, ha, B, hB, hs, hb', hi⟩ :=
    inverse_estimate S hS k hk hpos hheat hT hreg U hU F
  have hp (t : Icc (0 : ℝ) T) (x : U) : 0 < κ t x :=
    hpos _ (hreg t t.property) x
  refine ⟨A, hA, ha, ?_⟩
  intro W b hb0 hbT t z e u hu
  let a := W t₀ (u z)
  let L := fun r : Icc (0 : ℝ) T => vectorL2Mul q _ (hs r) B hB (hb' r)
  let v : TensorL2 1 0 q := F.vectorL2 a t
  have hi₀ : L t₀ a = u z := reciprocal q (κ t₀) (hp t₀) (hs t₀) hA hB (ha t₀) (hb' t₀) _
  have hrev : J t (L t v) v ≤ ⟪a, u z⟫_ℝ := by
    have h : J t (L t v) v ≤ ⟪L t₀ a, a⟫_ℝ := hi a t
    rw [hi₀] at h
    exact h.trans_eq (real_inner_comm a (u z))
  have hpair : J t v (u e) = ⟪a, u z⟫_ℝ :=
    (native_forward_sharp_duality (solutionOnRestrictOpen S U)
      (isSolutionOn_restrictOpen S hS U) hT hreg F ℝ hb0 hbT u hu).1 a e
  have hsq : 2 * J t v (u e) ≤ J t (L t v) v + J t (W t (u e)) (u e) :=
    moving_square q g hb t (κ t) (hp t) (hs t) hA hB (ha t) (hb' t) v (u e)
  change ⟪a, u z⟫_ℝ ≤ J t (W t (u e)) (u e)
  linarith only [hrev, hpair, hsq]

end DifferentialGeometry.PDE.RicciFlow
end
