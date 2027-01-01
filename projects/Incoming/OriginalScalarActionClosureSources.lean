/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarActionClosure
import OriginalReverseActionSources

/-! # Minimal Sobolev slices for the completed density -/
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

/-- One full set of reverse times for the original density and its physical gradient.
The majorant and exceptional times may depend on the pole and the interval. -/
def nativeCompletedGradientContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) : Prop :=
  IsSolutionOn S → ∀ (α a c T K K₀ m : ℝ), a < c →
    α < a → c < T → nativeVarianceGeometry S α T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → 0 < K₀ → 0 ≤ m → (∀ t ∈ Ico a T, ∀ x, -K ≤ metricScalarAt (g t) x) →
    IsFiniteMeasure (μ a) →
    ∀ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (J : ℝ → G → (M →ᵇ ℝ) → ℝ)
      (k : ∀ t, X → Lp ℝ 2 (μ t)),
      (∀ s ∈ Ico a T, nativeHeatRowFamily (μ s) (Subtype.val : G → X)
        (K₀ / (T - s) ^ m) (T - s) (J s) (k s)) →
      (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
      ∀ z : X, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P →
      let τ := timeMeasure (c - a)
      ∃ L : ℝ → ℝ, Integrable L τ ∧ (∀ r, 0 ≤ L r) ∧
        2 * (∫ r, L r ∂τ) ≤ (K₀ / (T - c) ^ m) * Real.exp (K * (c - a)) ∧
        ∀ᵐ r ∂τ, let s := c - r
          ∃ v : TensorH1Compl (g s) 0 0, scalarH1ToL2 (g s) v = k s z ∧
            let Z := scalarGlobalGradient (g s) v
            Integrable (fun x => (g s).inner x (Z x) (Z x)) (μ s) ∧
              (∫ x, (g s).inner x (Z x) (Z x) ∂μ s) ≤ L r

open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator

private lemma physical_extension (q g : SmoothRiemannianMetric II M)
    (W : TopologicalSpace.Opens M) [SigmaCompactSpace W]
    (k : Lp ℝ 2 (riemannianVolumeMeasure II M g))
    (u : Lp ℝ 2 (riemannianVolumeMeasure II W (q.restrictOpen W)))
    (v : TensorH1Compl (g.restrictOpen W) 0 0)
    (he : scalarH1ToL2 (g.restrictOpen W) v =ᵐ[riemannianVolumeMeasure II W (g.restrictOpen W)] u) :
    ‖scalarH1ToL2 g (scalarOpenH1Isometry g W v) - k‖ ^ 2 =
      ∫ x, (k x - scalarOpenL2Isometry q W u x) ^ 2 ∂riemannianVolumeMeasure II M g := by
  have hd : riemannianVolumeMeasure II M g ≪ riemannianVolumeMeasure II M q := by
    rw [riemannianVolumeMeasure_eq_withDensity q g]
    exact withDensity_absolutelyContinuous _ _
  let w := scalarH1ToL2 g (scalarOpenH1Isometry g W v)
  have h : w = scalarOpenL2Isometry g W (scalarH1ToL2 (g.restrictOpen W) v) :=
    scalarOpenH1Isometry_scalar g W v
  have h' : (w : M → ℝ) =ᵐ[riemannianVolumeMeasure II M g] scalarOpenL2Isometry q W u := by
    rw [h]
    exact (scalarOpenL2Isometry_coe_of_ae g W _ u he).trans
      (hd.ae_le (scalarOpenL2Isometry_coe q W u).symm)
  rw [← real_inner_self_eq_norm_sq, real_l2_pair]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub w k, h'] with x hx hy
  change (w - k) x * (w - k) x = _
  rw [hx, Pi.sub_apply, hy, sub_sq_comm, sq]

/-- Close the physical action directly on each time slice.
A single full set of times works before any spatial test is chosen. -/
theorem native_completed_gradient {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedGradientContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ
  let H := K₀ / (T - c) ^ m
  let A := H * Real.exp (K * (c - a))
  have hH : 0 < H := div_pos h₀ (Real.rpow_pos_of_pos (sub_pos.mpr hc) _)
  have hp := native_completed_exhaustion S hS α a c T K K₀ m ha hα hc hg hk h₀ hm hK hμ
  let j := fun r => g (c - r)
  have base := native_scalar_action_closure j τ A (fun r => k (c - r) z)
  suffices hw : ∃ L : ℝ → ℝ, Integrable L τ ∧ (∀ r, 0 ≤ L r) ∧ 2 * (∫ r, L r ∂τ) ≤ A ∧
      ∀ᵐ r ∂τ, ∃ v : TensorH1Compl (j r) 0 0,
        scalarH1ToL2 (j r) v = k (c - r) z ∧ scalarMinimalEnergy (j r) v v ≤ L r by
    obtain ⟨L, hi, hn, hb, hh⟩ := hw
    refine ⟨L, hi, hn, hb, ?_⟩
    filter_upwards [hh] with r hr
    obtain ⟨v, hv, he⟩ := hr
    obtain ⟨hi', hZ⟩ := scalarMinimalEnergy_eq_integral_globalGradient (j r) v v
    exact ⟨v, hv, hi', hZ.symm.trans_le he⟩
  apply base
  intro ε hε
  obtain ⟨C, hC, hu⟩ := hp (ε / H) (div_pos hε hH)
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  obtain ⟨O, ho, hu', _, hco⟩ :=
    exists_open_between_and_isCompact_closure hC isOpen_univ (subset_univ _)
  let W : TopologicalSpace.Opens M := ⟨O, ho⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  obtain ⟨F, hF⟩ := hu W hco hu'
  obtain ⟨⟨B, hi, hn, hb, hgrad⟩, _, he⟩ := hF G P J k hrow ht z hν
  refine ⟨B, hi, hn, hb, ?_⟩
  have hmem : ∀ᵐ r ∂τ, r ∈ Icc (0 : ℝ) (c - a) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem, hgrad] with r hr hgr
  let s := c - r
  have hs : s ∈ Icc a c :=
    ⟨le_sub_comm.mpr hr.2, sub_le_self _ hr.1⟩
  let h := (exists_unique_scalar_open_L2_restriction (g c) W).choose (k c z)
  let t : Icc (0 : ℝ) (c - a) := ⟨r, hr⟩
  have hτ : (⟨c - s, sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 c⟩ :
      Icc (0 : ℝ) (c - a)) = t := Subtype.ext (sub_sub_cancel c r)
  have herr : (∫ x, (k s z x - scalarOpenL2Isometry (g c) W (F.scalarL2 h t) x) ^ 2 ∂μ s) ≤ ε := by
    have hest := (he s hs).2.2
    rw [hτ] at hest
    exact hest.trans_eq (mul_div_cancel₀ ε hH.ne')
  let SW := solutionOnRestrictOpen S W
  let e := F.metricBound s ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  let v := scalarH1MetricEquiv (SW.family.metric c) (SW.family.metric s) e (F.scalarH1 h r)
  have ht' : projIcc 0 (c - a) (sub_pos.mpr ha).le r = t := projIcc_of_mem _ hr
  let Q (y : Icc (0 : ℝ) (c - a)) : Prop :=
    let g' := SW.family.metric (c - y)
    let μ' := riemannianVolumeMeasure II W g'
    let e' := F.metricBound (c - y)
      ⟨sub_le_sub_left y.property.2 c, sub_le_self c y.property.1⟩
    let w := scalarH1MetricEquiv (SW.family.metric c) g' e' (F.scalarH1 h r)
    let Z := scalarGlobalGradient g' w
    (scalarH1ToL2 g' w =ᵐ[μ'] F.scalarL2 h y) ∧
      Integrable (fun x => g'.inner x (Z x) (Z x)) μ' ∧ B r = ∫ x, g'.inner x (Z x) (Z x) ∂μ'
  have hg' : Q t := Eq.mp (congrArg Q ht') hgr
  refine ⟨scalarOpenH1Isometry (g s) W v, ?_, ?_⟩
  · exact (physical_extension (g c) (g s) W (k s z) (F.scalarL2 h t) v hg'.1).trans_le herr
  exact ((scalarOpenH1Isometry_energy (g s) W v v).trans
    ((scalarMinimalEnergy_eq_integral_globalGradient ((g s).restrictOpen W) v v).2.trans
      hg'.2.2.symm)).le

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_gradient))

end DifferentialGeometry.PDE.RicciFlow
end
