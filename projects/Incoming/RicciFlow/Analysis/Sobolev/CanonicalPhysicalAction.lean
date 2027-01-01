/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CanonicalSmoothGradientAction
import RicciFlow.Geometry.Flow.RicciFlow.CanonicalAmbientAdjoint
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalGlobalGradientAction

/-! # Physical mass and forward-time action of the smooth weighted field -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Every local restriction has the length of the density divided by the square root
of the row. Recover the exact physical integral of the full quotient. -/
def ambientPhysicalMassContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (ρ : M → ℝ), (∀ x, 0 < ρ x) → ∀ (W : ∀ x : M, TangentSpace I x)
    (a : TensorL2 1 0 g),
    (∀ V : AdjointCarrier M,
      let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      let R := (exists_unique_native_vector_open_L2_restriction g V.val).choose
      let gV := g.restrictOpen V.val
      let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm gV).choose
      ∀ᵐ x ∂riemannianVolumeMeasure I V.val gV,
        N (R a) x = (Real.sqrt (ρ x))⁻¹ * Real.sqrt (g.inner x (W x) (W x))) →
    let X := fun x => (ρ x)⁻¹ • W x
    let m := fun x => ρ x * g.inner x (X x) (X x)
    Integrable m (riemannianVolumeMeasure I M g) ∧
    (∫ x, m x ∂riemannianVolumeMeasure I M g) = ‖a‖ ^ 2

/-- Return from reverse time to the original forward window without changing the mass. -/
def physicalActionWindowContract (c T : ℝ) : Prop :=
  ∀ (en : ℝ → ℝ) (mass : Icc (0 : ℝ) T → ℝ) (source : ℝ),
    Integrable en (timeMeasure T) → source ≤ 1 →
    (∀ t : Icc (0 : ℝ) T, mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), en r) ≤ source) →
    ∀ s ∈ Ioo (c - T) c, ∀ h : c - s ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun r => en (c - r)) volume s c ∧
      mass ⟨c - s, h⟩ + 2 * (∫ r in s..c, en (c - r)) ≤ source ∧ source ≤ 1

private lemma length_of_restrictions (g : SmoothRiemannianMetric I M)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (hcover : (⋃ n, (U n : Set M)) = univ) (a : TensorL2 1 0 g) (b : M → ℝ)
    (hl : ∀ n,
      let R := (exists_unique_native_vector_open_L2_restriction g (U n)).choose
      let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm
        (g.restrictOpen (U n))).choose
      ∀ᵐ x ∂riemannianVolumeMeasure I (U n) (g.restrictOpen (U n)), N (R a) x = b x) :
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, N a x = b x := by
  intro N
  have hn (n : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ U n → N a x = b x := by
    let R := (exists_unique_native_vector_open_L2_restriction g (U n)).choose
    let L := (exists_unique_scalar_open_L2_restriction g (U n)).choose
    let NU := (VectorPhysicalNorm.exists_unique_physical_vector_norm
      (g.restrictOpen (U n))).choose
    have he : NU (R a) = L (N a) :=
      (exists_unique_native_vector_open_L2_restriction g (U n)).choose_spec.1.2.2.2.2.1 a
    have hs := (exists_unique_scalar_open_L2_restriction g (U n)).choose_spec.1.1 (N a)
    have hloc : ∀ᵐ (x : U n) ∂riemannianVolumeMeasure I (U n) (g.restrictOpen (U n)),
        N a (x : M) = b (x : M) := by
      filter_upwards [hs, hl n] with x hx hy
      have hv := congrArg (fun z : Lp ℝ 2
        (riemannianVolumeMeasure I (U n) (g.restrictOpen (U n))) => z x) he
      exact hx.symm.trans (hv.symm.trans hy)
    have hm : ∀ᵐ x ∂Measure.map (Subtype.val : U n → M)
        (riemannianVolumeMeasure I (U n) (g.restrictOpen (U n))), N a x = b x :=
      (U n).isOpenEmbedding'.measurableEmbedding.ae_map_iff.mpr hloc
    rw [map_riemannianVolumeMeasure_restrictOpen g (U n)] at hm
    exact (ae_restrict_iff' (U n).isOpen.measurableSet).mp hm
  filter_upwards [ae_all_iff.mpr hn] with x hx
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hcover x
  exact hx n hn

private lemma quotient_mass_scalar (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ((Real.sqrt a)⁻¹ * Real.sqrt b) ^ 2 = a * (a⁻¹ * (a⁻¹ * b)) := by
  rw [mul_pow, inv_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb, mul_inv_cancel_left₀ ha.ne']

/-- The completed vector norm squared is exactly the moving physical mass. -/
theorem ambient_physical_mass (g : SmoothRiemannianMetric I M) :
    ambientPhysicalMassContract g := by
  intro ρ hp W a hlocal X m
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
  let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
  have hglobal := length_of_restrictions g U hcover a
    (fun x => (Real.sqrt (ρ x))⁻¹ * Real.sqrt (g.inner x (W x) (W x)))
    (fun n => hlocal ⟨U n, hU n⟩)
  have hm : (fun x => ⟪N a x, N a x⟫_ℝ) =ᵐ[riemannianVolumeMeasure I M g] m := by
    filter_upwards [hglobal] with x hx
    change ⟪N a x, N a x⟫_ℝ = ρ x * g.inner x ((ρ x)⁻¹ • W x) ((ρ x)⁻¹ • W x)
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact quotient_mass_scalar _ _ (hp x) (metric_inner_self_nonneg g x (W x))
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (N a) (N a)).congr hm, ?_⟩
  have hn : ‖N a‖ = ‖a‖ :=
    ((VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose_spec.1.2.2.1 a).1
  rw [← hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae hm.symm

/-- Express the same budget on the forward interval with no change of constants. -/
theorem physical_action_window (c T : ℝ) : physicalActionWindowContract c T := by
  intro en mass source hi hu h s _ hs
  have hI : IntegrableOn en (Icc 0 T) volume := hi
  have hr : IntervalIntegrable en volume 0 (c - s) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hI.mono_set (Icc_subset_Icc le_rfl hs.2))
  refine ⟨?_, ?_, hu⟩
  · simpa only [sub_zero, sub_sub_cancel] using (hr.comp_sub_left c).symm
  · rw [intervalIntegral.integral_comp_sub_left, sub_self]
    exact h ⟨c - s, hs⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
