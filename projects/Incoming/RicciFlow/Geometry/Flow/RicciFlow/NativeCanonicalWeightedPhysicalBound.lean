/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2

/-! # Global physical domination of the canonical weighted field -/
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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The fixed global weighted canonical field has the original pointwise unit quotient bound. -/
def nativeCanonicalWeightedPhysicalBoundContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalWeightedL2Contract S k hT ht) : Prop :=
  let q := S.family.metric c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ (Z : Test) (t : Icc (0 : ℝ) T),
    let g := S.family.metric (c - t)
    let W := (hw Z t).choose
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      N W x ≤ Real.sqrt (k (c - t) x) ∧ N W x / Real.sqrt (k (c - t) x) ≤ 1


private lemma native_bound_of_restrictions (g : SmoothRiemannianMetric I M)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (hcover : (⋃ n, (U n : Set M)) = univ) (a : TensorL2 1 0 g) (b : M → ℝ)
    (hl : ∀ n,
      let R := (exists_unique_native_vector_open_L2_restriction g (U n)).choose
      let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm
        (g.restrictOpen (U n))).choose
      ∀ᵐ x ∂riemannianVolumeMeasure I (U n) (g.restrictOpen (U n)), N (R a) x ≤ b x) :
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, N a x ≤ b x := by
  intro N
  have hn (n : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ U n → N a x ≤ b x := by
    let R := (exists_unique_native_vector_open_L2_restriction g (U n)).choose
    let L := (exists_unique_scalar_open_L2_restriction g (U n)).choose
    let NU := (VectorPhysicalNorm.exists_unique_physical_vector_norm
      (g.restrictOpen (U n))).choose
    have he : NU (R a) = L (N a) :=
      (exists_unique_native_vector_open_L2_restriction g (U n)).choose_spec.1.2.2.2.2.1 a
    have hs := (exists_unique_scalar_open_L2_restriction g (U n)).choose_spec.1.1 (N a)
    have hloc : ∀ᵐ (x : U n) ∂riemannianVolumeMeasure I (U n) (g.restrictOpen (U n)),
        N a (x : M) ≤ b (x : M) := by
      filter_upwards [hs, hl n] with x hx hy
      have hv := congrArg (fun z : Lp ℝ 2
        (riemannianVolumeMeasure I (U n) (g.restrictOpen (U n))) => z x) he
      exact hx.symm.trans_le (hv.symm.trans_le hy)
    have hm : ∀ᵐ x ∂Measure.map (Subtype.val : U n → M)
        (riemannianVolumeMeasure I (U n) (g.restrictOpen (U n))), N a x ≤ b x :=
      (U n).isOpenEmbedding'.measurableEmbedding.ae_map_iff.mpr hloc
    rw [map_riemannianVolumeMeasure_restrictOpen g (U n)] at hm
    exact (ae_restrict_iff' (U n).isOpen.measurableSet).mp hm
  filter_upwards [ae_all_iff.mpr hn] with x hx
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hcover x
  exact hx n hn

private lemma inverse_sqrt_mul (a : ℝ) (ha : 0 < a) :
    (Real.sqrt a)⁻¹ * a = Real.sqrt a := by
  calc
    _ = (Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a) := by
      rw [Real.mul_self_sqrt ha.le]
    _ = _ := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr ha).ne' _

set_option maxHeartbeats 1200000 in
-- Identify the fixed global weighted witness with the original local canonical density.
/-- Local canonical domination gives the original global physical unit quotient bound. -/
theorem native_canonical_weighted_physical_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalWeightedL2Contract S k hT ht) :
    nativeCanonicalWeightedPhysicalBoundContract S k hT ht hw := by
  classical
  obtain ⟨F, _b, _hb, _hcmp⟩ :=
    exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  unfold nativeCanonicalWeightedPhysicalBoundContract
  intro q Test Z t g W N
  have hp : ∀ x, 0 < k (c - t) x := hpos (c - t)
    (hKD ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  have hlocal (V : O) :
      let R := (exists_unique_native_vector_open_L2_restriction g V.val).choose
      let NV := (VectorPhysicalNorm.exists_unique_physical_vector_norm
        (g.restrictOpen V.val)).choose
      ∀ᵐ x ∂riemannianVolumeMeasure I V.val (g.restrictOpen V.val),
        NV (R W) x ≤ Real.sqrt (k (c - t) (x : M)) := by
    intro R NV
    obtain ⟨A, hA, hs, ha, he⟩ := (hw Z t).choose_spec.1.2 V
    let ψ := fun x : V.val => (Real.sqrt (k (c - t) (x : M)))⁻¹
    let Ft := vectorL2MetricEquiv (q.restrictOpen V.val) (g.restrictOpen V.val)
      ((F V).metricBound (c - t)
        ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
    let u := Ft (hc.choose V Z t)
    have hNV :=
      (VectorPhysicalNorm.exists_unique_physical_vector_norm (g.restrictOpen V.val)).choose_spec.1
    have hmul := VectorPhysicalNorm.physical_vector_norm_mul
      (g.restrictOpen V.val) NV hNV.1 hNV.2.1
      ψ hs A hA ha u
    have heq : R W = vectorL2Mul (g.restrictOpen V.val) ψ hs A hA ha u := he (F V)
    rw [← heq] at hmul
    have hdom : ∀ᵐ x ∂riemannianVolumeMeasure I V.val (g.restrictOpen V.val),
        NV u x ≤ k (c - t) (x : M) := ht.choose.choose_spec V Z (F V) t
    filter_upwards [hmul, hdom] with x hx hy
    rw [hx, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
      (inverse_sqrt_mul _ (hp x))
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  let U : ℕ → TopologicalSpace.Opens M := fun n => ⟨interior (K n), isOpen_interior⟩
  have hU (n : ℕ) : IsCompact (closure (U n : Set M)) :=
    (K.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact n).isClosed)
  have hcover : (⋃ n, (U n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n + 1, K.subset_interior_succ n hn⟩
  let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
  have hglobal := native_bound_of_restrictions g U hcover W
    (fun x => Real.sqrt (k (c - t) x)) (fun n => hlocal ⟨U n, hU n⟩)
  filter_upwards [hglobal] with x hx
  exact ⟨hx, (div_le_one (Real.sqrt_pos.mpr (hp x))).mpr hx⟩

end DifferentialGeometry.PDE.RicciFlow
end
