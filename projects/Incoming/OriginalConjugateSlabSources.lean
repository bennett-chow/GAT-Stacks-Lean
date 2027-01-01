/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateSlab
import OriginalConjugateOrderSources

/-! # Uniform approximation throughout the closed proper slab -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Keep the same solution before selecting the capped row or the time of observation.
The reference class is integrated in the actual moving physical measure. -/
def nativeConjugateSlabContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a c b K H : ℝ) (ha : a < c), c < b → Ico a b ⊆ D.regular →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → 0 ≤ H → (∀ t ∈ Ico a b, ∀ x, -K ≤ metricScalarAt (g t) x) →
    slabLogLaplacian S a (c - a) → IsFiniteMeasure (μ a) →
    ∀ ε : ℝ, 0 < ε → ∃ C : Set M, IsCompact C ∧
      ∀ W : TopologicalSpace.Opens M, IsCompact (closure (W : Set M)) → C ⊆ (W : Set M) →
        let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
        let SW := solutionOnRestrictOpen S W
        let R := (exists_unique_scalar_open_L2_restriction (g c) W).choose
        let hT := sub_pos.mpr ha
        Nonempty (NativeSlabEvolution (c := c) SW hT) ∧
        ∀ (F : NativeSlabEvolution (c := c) SW hT) (k : ∀ s, Lp ℝ 2 (μ s)),
          (∀ s ∈ Icc a c, ∀ᵐ x ∂μ s, 0 ≤ k s x ∧ k s x ≤ H) → ‖k c‖ ^ 2 ≤ H →
          (∀ s ∈ Ico a c, ∀ f : M →ᵇ ℝ, ‖f‖ ≤ 1 →
            ∃ V, nativeContinuousHeat S s b V ∧ V s = f ∧
              (∀ t ∈ Icc s c, ∀ x, |V t x| ≤ 1) ∧
              (∫ x, k s x * f x ∂μ s) = ∫ x, V c x * k c x ∂μ c) →
          let h := R (k c)
          nativeMovingSquare (SW.family.metric c) (fun t => SW.family.metric (c - t)) hT
            (fun r hr => F.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩)
            (F.scalarH1 h) (F.scalarL2 h) K ∧
          ∀ (s : ℝ) (hs : s ∈ Icc a c),
            let τ : Icc (0 : ℝ) (c - a) :=
              ⟨c - s, sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 c⟩
            let l := scalarOpenL2Isometry (g c) W (F.scalarL2 h τ)
            (∀ᵐ x ∂μ s, 0 ≤ l x ∧ l x ≤ k s x) ∧
            (∫ x, |k s x - l x| ∂μ s) ≤ ε ∧ (∫ x, (k s x - l x) ^ 2 ∂μ s) ≤ H * ε


open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

/-- Combine the terminal restriction and the earlier transposed estimate.
The energy path is the one used for both comparisons. -/
theorem native_conjugate_slab {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeConjugateSlabContract S := by
  intro hS a c b K H ha hc hr g μ hk hH hK hl hμ ε hε
  have hK' : ∀ t ∈ Ioo a b, ∀ x, -K ≤ metricScalarAt (g t) x :=
    fun t ht => hK t (Ioo_subset_Ico_self ht)
  let Ω := ENNReal.ofReal (Real.exp (K * (b - a))) • μ a
  have hΩ : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hcf : IsFiniteMeasure (μ c) :=
    isFiniteMeasure_of_le Ω (regular_volume_bound S hS hk hr hK' ⟨ha, hc⟩)
  obtain ⟨C, hC, htail⟩ := native_restriction_tail (g c) hcf H ε hH hε
  let δ := ε / (Real.sqrt H + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L, hL, he⟩ := native_conjugate_transpose S hS a c b K ha hc hr hk hK' hl hμ δ hδ
  refine ⟨C ∪ L, hC.union hL, ?_⟩
  intro W hW hsub _σ SW R hT
  have hreg := (show Icc a c ⊆ Ico a b from fun _ p => ⟨p.1, p.2.trans_lt hc⟩).trans hr
  obtain ⟨G, _⟩ := native_domain_conjugate S hS a c ha hreg W hW
  refine ⟨⟨G⟩, ?_⟩
  intro F k hcap hnorm hrow h
  have hr' : Icc (c - (c - a)) c ⊆ D.regular := by rwa [sub_sub_cancel]
  have hS' := isSolutionOn_restrictOpen S hS W
  have hKW : ∀ t ∈ Icc (c - (c - a)) c, ∀ x, -K ≤ metricScalarAt (SW.family.metric t) x := by
    rw [sub_sub_cancel]
    intro t ht x
    exact (hK t ⟨ht.1, ht.2.trans_lt hc⟩ x).trans_eq
      (metricScalarAt_restrictOpen (g t) W x).symm
  obtain ⟨hinit, hsq⟩ := native_reverse_square SW hS' c _ hT hr' F K hk hKW h
  refine ⟨hsq, ?_⟩
  intro s hs τ l
  have hfin := hcap c (right_mem_Icc.mpr ha.le)
  rcases hs.2.eq_or_lt with hsc | hsc
  · subst s
    have hz : τ = ⟨0, le_rfl, hT.le⟩ := Subtype.ext (sub_self c)
    have ht' : F.scalarL2 h τ = h := (congrArg (fun r => F.scalarL2 h r) hz).trans hinit
    unfold l
    rw [ht']
    exact htail W (subset_union_left.trans hsub) (k c) hfin
  have ht : s ∈ Ico a c := ⟨hs.1, hsc⟩
  have hu := (he W hW (subset_union_right.trans hsub) F (k c) s ht (k s) (hrow s ht)).2
  have ho := native_conjugate_order S hS a c b K ha hc hr hk hK' hl hμ W hW F (k c) s ht
    (k s) (hfin.mono fun _ hx => hx.1) (hrow s ht)
  have hn : ‖k c‖ ≤ Real.sqrt H := (Real.le_sqrt (norm_nonneg _) hH).mpr hnorm
  have hm : (∫ x, |k s x - l x| ∂μ s) ≤ ε :=
    hu.trans ((mul_le_mul_of_nonneg_left (hn.trans (le_add_of_nonneg_right zero_le_one))
      hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity : Real.sqrt H + 1 ≠ 0)))
  exact ⟨ho.1, hm, (ho.2 H ((hcap s hs).mono fun _ hx => hx.2)).trans
    (mul_le_mul_of_nonneg_left hm hH)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_conjugate_slab))

end DifferentialGeometry.PDE.RicciFlow
end
