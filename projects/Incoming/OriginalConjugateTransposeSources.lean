/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateTranspose
import OriginalDirichletEndpointSources

/-! # Physical approximation of coherent rows -/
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

/-- Every choice of finite-domain evolution gives the same bound.
The data at c are restricted from the given row, with the actual terminal volume.
No regularity or pointwise bounds on that row are used. -/
def nativeConjugateTransposeContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a c b K : ℝ) (ha : a < c), c < b → Ico a b ⊆ D.regular →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → (∀ t ∈ Ioo a b, ∀ x, -K ≤ metricScalarAt (g t) x) →
    slabLogLaplacian S a (c - a) → IsFiniteMeasure (μ a) →
    ∀ δ : ℝ, 0 < δ → ∃ C : Set M, IsCompact C ∧
      ∀ W : TopologicalSpace.Opens M, IsCompact (closure (W : Set M)) → C ⊆ (W : Set M) →
        let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
        let SW := solutionOnRestrictOpen S W
        let R := (exists_unique_scalar_open_L2_restriction (g c) W).choose
        let hT := sub_pos.mpr ha
        ∀ (F : NativeSlabEvolution (c := c) SW hT) (h : Lp ℝ 2 (μ c))
          (s : ℝ) (hs : s ∈ Ico a c) (k : Lp ℝ 2 (μ s)),
          (∀ f : M →ᵇ ℝ, ‖f‖ ≤ 1 → ∃ V, nativeContinuousHeat S s b V ∧ V s = f ∧
            (∀ t ∈ Icc s c, ∀ x, |V t x| ≤ 1) ∧
            (∫ x, k x * f x ∂μ s) = ∫ x, V c x * h x ∂μ c) →
          let τ : Icc (0 : ℝ) (c - a) :=
            ⟨c - s, sub_nonneg.mpr hs.2.le, sub_le_sub_left hs.1 c⟩
          let l := scalarOpenL2Isometry (g c) W (F.scalarL2 (R h) τ)
          MemLp (l : M → ℝ) 2 (μ s) ∧
            (∫ x, |k x - l x| ∂μ s) ≤ δ * ‖h‖


open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator
open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
open private rawExtension_not_mem from
  RicciFlow.Analysis.Integration.L2.ScalarOpenExtension

private lemma domain_pair (q : SmoothRiemannianMetric II M)
    (W : TopologicalSpace.Opens M) [SigmaCompactSpace W]
    (h : Lp ℝ 2 (riemannianVolumeMeasure II M q))
    (z : Lp ℝ 2 (riemannianVolumeMeasure II W (q.restrictOpen W))) :
    let R := (exists_unique_scalar_open_L2_restriction q W).choose
    (∫ x, scalarOpenL2Isometry q W z x * h x ∂riemannianVolumeMeasure II M q) =
      ∫ x, z x * R h x ∂riemannianVolumeMeasure II W (q.restrictOpen W) := by
  intro R
  have hr : R = (scalarOpenL2Isometry q W).toContinuousLinearMap.adjoint :=
    (exists_unique_scalar_open_L2_restriction q W).choose_spec.1.2.2.1
  rw [← real_l2_pair, ← real_l2_pair, hr, ContinuousLinearMap.adjoint_inner_right]
  rfl

private lemma domain_volume (q g : SmoothRiemannianMetric II M)
    (W : TopologicalSpace.Opens M) [SigmaCompactSpace W]
    {A : ℝ} (he : MetricUniformEquivalentOn (univ : Set W) (q.restrictOpen W)
      (g.restrictOpen W) A)
    (v : Lp ℝ 2 (riemannianVolumeMeasure II W (q.restrictOpen W))) :
    let l := scalarOpenL2Isometry q W v
    let μ := riemannianVolumeMeasure II M g
    MemLp (l : M → ℝ) 2 μ ∧ ∀ f : M → ℝ, (∫ x, l x * f x ∂μ) =
      ∫ x, f x * v x ∂riemannianVolumeMeasure II W (g.restrictOpen W) := by
  intro l μ
  let ν := riemannianVolumeMeasure II W (g.restrictOpen W)
  have hv : MemLp (v : W → ℝ) 2 ν := (Lp.memLp v).of_measure_le_smul ENNReal.ofReal_ne_top
    (volumeMeasure_le _ _ (zero_lt_one.trans_le he.1) (fun x y => (he.2 x (mem_univ x) y).2))
  have hd : μ ≪ riemannianVolumeMeasure II M q := by
    unfold μ
    rw [riemannianVolumeMeasure_eq_withDensity q g]
    exact withDensity_absolutelyContinuous _ _
  let w := (Subtype.val : W → M).extend (v : W → ℝ) 0
  have hw : (l : M → ℝ) =ᵐ[μ] w := hd.ae_eq (scalarOpenL2Isometry_coe q W v)
  constructor
  · have hi := Lp.memLp (scalarOpenL2Isometry g W (hv.toLp v))
    exact hi.ae_eq ((scalarOpenL2Isometry_coe_of_ae g W _ _ hv.coeFn_toLp).trans hw.symm)
  intro f
  have hzero (x : M) (hx : x ∉ (W : Set M)) : w x * f x = 0 :=
    mul_eq_zero_of_left (rawExtension_not_mem W v hx) _
  trans ∫ x, w x * f x ∂μ
  · exact integral_congr_ae (hw.mono fun x hx => congrArg (· * f x) hx)
  unfold μ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← map_riemannianVolumeMeasure_restrictOpen g W,
    W.isOpenEmbedding'.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change w x * f x = f x * v x
  rw [show w x = v x from Subtype.val_injective.extend_apply _ _ x, mul_comm]

/-- Transfer the uniform comparison to every finite-domain reverse path.
Only the final L² norm of the given density enters the loss. -/
theorem native_conjugate_transpose {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeConjugateTransposeContract S := by
  intro hS a c b K ha hc hr g μ hk hK hl hμ δ hδ
  obtain ⟨C, hC, he⟩ := native_dirichlet_endpoint S hS a c b K 1 ha hc hr hk
    zero_le_one hK hl hμ (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨C, hC, ?_⟩
  intro W hW hsub _σ SW R hT F h s hs k hrow τ l
  have hreg := (show Icc a c ⊆ Ico a b from fun _ p => ⟨p.1, p.2.trans_lt hc⟩).trans hr
  have hr' : Icc (c - (c - a)) c ⊆ D.regular := by rwa [sub_sub_cancel]
  have hmet := F.metricBound s (by rw [sub_sub_cancel]; exact Ico_subset_Icc_self hs)
  have hv := domain_volume (g c) (g s) W hmet (F.scalarL2 (R h) τ)
  have hi : MemLp (l : M → ℝ) 2 (μ s) := hv.1
  refine ⟨hi, ?_⟩
  let Ω := ENNReal.ofReal (Real.exp (K * (b - a))) • μ a
  have hΩ : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hf (r : ℝ) (h' : r ∈ Ioo a b) : IsFiniteMeasure (μ r) :=
    isFiniteMeasure_of_le Ω (regular_volume_bound S hS hk hr hK h')
  have : IsFiniteMeasure (μ c) := hf c ⟨ha, hc⟩
  have : IsFiniteMeasure (μ s) := by
    rcases hs.1.eq_or_lt with hz | hz
    · exact Eq.mp (congrArg (fun t => IsFiniteMeasure (μ t)) hz) hμ
    exact hf s ⟨hz, hs.2.trans hc⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace II M
  obtain ⟨G, _, hpair⟩ := native_domain_conjugate S hS a c ha hreg W hW
  have hid : G.scalarL2 (R h) τ = F.scalarL2 (R h) τ :=
    ((native_scalar_prefix SW (isSolutionOn_restrictOpen S hS W) c _ hT hr'
      F _ hT le_rfl).2 G (R h)).1 τ
  trans ∫ x, |k x - hi.toLp l x| ∂μ s
  · exact le_of_eq (integral_congr_ae (hi.coeFn_toLp.symm.mono fun x hx =>
      congrArg (fun y => |k x - y|) hx))
  refine native_transpose_error (μ s) (μ c) δ h k _ hδ.le ?_
  intro f hfn
  obtain ⟨V, hV, h0, hB, hvc⟩ := hrow f hfn
  obtain ⟨U, z, hU, hu, huB, _, ht, hp⟩ := hpair s hs (fun x : W => f x) 1
    (f.continuous.comp continuous_subtype_val) zero_le_one
    (fun x => (f.norm_coe_le_norm x).trans hfn)
  have h0' (x : W) : U s x = V s x := by rw [hu, h0]
  have hsq := he W hsub s hs U V z hU hV h0' huB hB ht
  have hmc : MemLp (V c) 2 (μ c) := by
    have hcont : Continuous (V c) := continuousOn_univ.mp
      (hV.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨⟨hs.2.le, hc⟩, mem_univ _⟩))
    exact MemLp.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ (hB c (right_mem_Icc.mpr hs.2.le)))
  refine ⟨hmc.toLp (V c), scalarOpenL2Isometry (g c) W z, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) hsq.le
    filter_upwards [hmc.coeFn_toLp] with x hx
    rw [hx, sub_sq_comm]
  · exact hvc.trans (integral_congr_ae (hmc.coeFn_toLp.symm.mono fun x hx =>
      congrArg (· * h x) hx))
  refine Eq.trans ?_ (domain_pair (g c) W h z).symm
  have hp' := (hp (R h)).2.2
  rw [hid] at hp'
  refine Eq.trans ?_ (hp'.symm)
  exact (integral_congr_ae (hi.coeFn_toLp.mono fun x hx => congrArg (· * f x) hx)).trans
    (hv.2 f)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_conjugate_transpose))

end DifferentialGeometry.PDE.RicciFlow
end
